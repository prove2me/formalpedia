-- Prove2me | solution 2 for HlawkaSchatten.LpThreshold.critical_budget_thin_weight_interior_strip_ray95_group_8
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:14:05.164784+00:00
-- url     : https://prove2.me/submissions/11572758-188e-4e7c-aaf8-d3b5c09d5473

import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators NNReal Topology
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 45000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false


section
namespace HlawkaSchatten.Threshold

open Set
set_option autoImplicit false

noncomputable def moment (q x : ℝ) : ℝ := |x| ^ q

theorem moment_convex {q : ℝ} (hq : 1 ≤ q) : ConvexOn ℝ univ (moment q) := by
  refine ⟨convex_univ, ?_⟩
  intro a _ b _ s t hs ht hst
  simp only [smul_eq_mul,moment]
  have h : |s*a+t*b| ≤ s*|a|+t*|b| := by
    simpa only [abs_mul, abs_of_nonneg hs, abs_of_nonneg ht] using abs_add_le (s*a) (t*b)
  have hj := (convexOn_rpow hq).2
    (show |a| ∈ Ici 0 from abs_nonneg a) (show |b| ∈ Ici 0 from abs_nonneg b) hs ht hst
  exact (Real.rpow_le_rpow (abs_nonneg _) h (zero_le_one.trans hq)).trans hj

theorem moment_even (q x : ℝ) : moment q (-x) = moment q x := by
  simp [moment]

private theorem paired_mean_of_order {q a b m : ℝ} (hq : 1 ≤ q) (ham : a ≤ m) (hmb : m ≤ b) :
    moment q m + moment q (a+b-m) ≤ moment q a+moment q b := by
  by_cases he : a=b
  · subst b
    have hm : m=a := le_antisymm hmb ham
    rw [hm,show a+a-a=a by ring]
  have hab : 0 < b-a := sub_pos.mpr (lt_of_le_of_ne (ham.trans hmb) he)
  let t := (m-a)/(b-a)
  have h0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr ham) hab.le
  have h1 : t ≤ 1 := (div_le_iff₀ hab).mpr (by linarith only [hmb])
  have hh : t*(b-a)=m-a := by dsimp [t]; field_simp
  have ha : (1-t)*a+t*b=m := by linarith only [hh]
  have hb : t*a+(1-t)*b=a+b-m := by linarith only [hh]
  have hC := (moment_convex hq).2 (mem_univ a) (mem_univ b)
    (sub_nonneg.mpr h1) h0 (show 1-t+t=1 by ring)
  have hD := (moment_convex hq).2 (mem_univ a) (mem_univ b)
    h0 (sub_nonneg.mpr h1) (show t+(1-t)=1 by ring)
  simp only [smul_eq_mul, ha] at hC
  simp only [smul_eq_mul, hb] at hD
  linarith only [hC,hD]

private theorem paired_mean {q a b m : ℝ} (hq : 1 ≤ q) (hmin : min a b ≤ m) (hmax : m ≤ max a b) :
    moment q m+moment q (a+b-m) ≤ moment q a+moment q b := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab] at hmin
    rw [max_eq_right hab] at hmax
    exact paired_mean_of_order hq hmin hmax
  · rw [min_eq_right hba] at hmin
    rw [max_eq_left hba] at hmax
    have hh := paired_mean_of_order hq hmin hmax
    rw [add_comm b a,add_comm (moment q b) (moment q a)] at hh
    exact hh

theorem median_exists (a b c : ℝ) :
    ∃ m : ℝ, (min a b ≤ m ∧ m ≤ max a b) ∧
      (min a c ≤ m ∧ m ≤ max a c) ∧ (min b c ≤ m ∧ m ≤ max b c) := by
  rcases le_total a b with hab | hba
  · rcases le_total b c with hbc | hcb
    · exact ⟨b,⟨(min_le_right ..),le_max_right ..⟩,
        ⟨(min_le_left ..).trans hab,hbc.trans (le_max_right ..)⟩,
        ⟨min_le_left ..,le_max_left ..⟩⟩
    · rcases le_total a c with hac | hca
      · exact ⟨c,⟨(min_le_left ..).trans hac,hcb.trans (le_max_right ..)⟩,
          ⟨min_le_right ..,le_max_right ..⟩,⟨min_le_right ..,le_max_right ..⟩⟩
      · exact ⟨a,⟨min_le_left ..,le_max_left ..⟩,⟨min_le_left ..,le_max_left ..⟩,
          ⟨(min_le_right ..).trans hca,hab.trans (le_max_left ..)⟩⟩
  · rcases le_total a c with hac | hca
    · exact ⟨a,⟨min_le_left ..,le_max_left ..⟩,⟨min_le_left ..,le_max_left ..⟩,
        ⟨(min_le_left ..).trans hba,hac.trans (le_max_right ..)⟩⟩
    · rcases le_total b c with hbc | hcb
      · exact ⟨c,⟨(min_le_right ..).trans hbc,hca.trans (le_max_left ..)⟩,
          ⟨min_le_right ..,le_max_right ..⟩,⟨min_le_right ..,le_max_right ..⟩⟩
      · exact ⟨b,⟨min_le_right ..,le_max_right ..⟩,
          ⟨(min_le_right ..).trans hcb,hba.trans (le_max_left ..)⟩,
          ⟨min_le_left ..,le_max_left ..⟩⟩

theorem half_weight_scalar_budget {q a b c w1 w2 w3 : ℝ} (hq : 1 ≤ q)
    (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hw3 : 0 ≤ w3)
    (hsum : w1+w2+w3=1/2) :
    ∃ h : ℝ, (1/2)*moment q ((a+b+c-h)/2) + w1*moment q ((a-b-c-h)/2)
      + w2*moment q ((-a+b-c-h)/2) + w3*moment q ((-a-b+c-h)/2) ≤
      (w2+w3)*moment q a+(w1+w3)*moment q b+(w1+w2)*moment q c := by
  obtain ⟨m,hab,hac,hbc⟩ := median_exists a b c
  refine ⟨a+b+c-2*m, ?_⟩
  rw [show (a+b+c-(a+b+c-2*m))/2=m by ring,
      show (a-b-c-(a+b+c-2*m))/2= -(b+c-m) by ring,
      show (-a+b-c-(a+b+c-2*m))/2= -(a+c-m) by ring,
      show (-a-b+c-(a+b+c-2*m))/2= -(a+b-m) by ring]
  simp only [moment_even]
  have h1 := mul_le_mul_of_nonneg_left (paired_mean hq hbc.1 hbc.2) hw1
  have h2 := mul_le_mul_of_nonneg_left (paired_mean hq hac.1 hac.2) hw2
  have h3 := mul_le_mul_of_nonneg_left (paired_mean hq hab.1 hab.2) hw3
  rw [← hsum]
  linarith only [h1,h2,h3]


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 3000000

def signCenters {E : Type*} [AddCommGroup E] (a b c : E) : Fin 4 → E :=
  ![a+b+c,a-b-c,-a+b-c,-a-b+c]

def ScalarBudget (q : ℝ) (w : Fin 4 → ℝ) (k : ℝ) : Prop :=
  ∃ α : Fin 3 → ℝ, (∀ j, 0 ≤ α j) ∧ (∑ j, α j) ≤ k ∧
    ∀ x : Fin 3 → ℝ, ∃ h : ℝ,
      (∑ i, w i * moment q ((signCenters (x 0) (x 1) (x 2) i-h)/2)) ≤
        ∑ j, α j*moment q (x j)


noncomputable def criticalQ : ℝ := Real.log 3/Real.log 2

end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

def logScale : ℕ := 10^32

private theorem logScale_pos : 0<logScale := by decide

private theorem logScale_real_pos : 0<(logScale:ℝ) := by exact_mod_cast logScale_pos

def ceilDiv (a b : ℕ) : ℕ := (a+b-1)/b

private theorem le_ceilDiv_mul (a b : ℕ) (hb : 0<b) : a≤ceilDiv a b*b := by
  have h₁ := Nat.mod_lt (a+b-1) hb
  have h₂ := Nat.mod_add_div' (a+b-1) b
  unfold ceilDiv
  omega

private theorem floorDiv_real (a b : ℕ) (hb : 0<b) :
    ((a/b:ℕ):ℝ)≤(a:ℝ)/b := by
  rw [le_div_iff₀ (show (0:ℝ)<b by exact_mod_cast hb)]
  exact_mod_cast Nat.div_mul_le_self a b

private theorem ceilDiv_real (a b : ℕ) (hb : 0<b) :
    (a:ℝ)/b≤(ceilDiv a b:ℝ) := by
  rw [div_le_iff₀ (show (0:ℝ)<b by exact_mod_cast hb)]
  exact_mod_cast le_ceilDiv_mul a b hb

private noncomputable abbrev logScaled (a : ℕ) : ℝ := (a:ℝ)/logScale

private theorem scaledFloor (a b : ℕ) (hb : 0<b) :
    logScaled (a*logScale/b)≤(a:ℝ)/b := by
  calc
    _ ≤ (((a*logScale:ℕ):ℝ)/b)/logScale :=
      div_le_div_of_nonneg_right (floorDiv_real (a*logScale) b hb) logScale_real_pos.le
    _ = _ := by push_cast; field_simp [logScale_real_pos.ne']

private theorem scaledCeil (a b : ℕ) (hb : 0<b) :
    (a:ℝ)/b≤logScaled (ceilDiv (a*logScale) b) := by
  calc
    _ = (((a*logScale:ℕ):ℝ)/b)/logScale := by
      push_cast
      field_simp [logScale_real_pos.ne']
    _ ≤ _ := div_le_div_of_nonneg_right (ceilDiv_real (a*logScale) b hb) logScale_real_pos.le

private theorem scaledFloorMul (a b : ℕ) :
    logScaled (a*b/logScale)≤logScaled a*logScaled b := by
  calc
    _ ≤ (((a*b:ℕ):ℝ)/logScale)/logScale :=
      div_le_div_of_nonneg_right (floorDiv_real (a*b) logScale logScale_pos) logScale_real_pos.le
    _ = _ := by push_cast; ring

private theorem scaledCeilMul (a b : ℕ) :
    logScaled a*logScaled b≤logScaled (ceilDiv (a*b) logScale) := by
  calc
    _ = (((a*b:ℕ):ℝ)/logScale)/logScale := by push_cast; ring
    _ ≤ _ := div_le_div_of_nonneg_right (ceilDiv_real (a*b) logScale logScale_pos) logScale_real_pos.le

def lowerLogPower (a b : ℕ) : ℕ → ℕ
  | 0 => a
  | n+1 => lowerLogPower a b n*b/logScale

def upperLogPower (a b : ℕ) : ℕ → ℕ
  | 0 => a
  | n+1 => ceilDiv (upperLogPower a b n*b) logScale

private theorem lowerLogPower_sound {a b : ℕ} {r : ℝ} (hr : 0≤r)
    (ha : logScaled a≤r) (hb : logScaled b≤r^2) (j : ℕ) :
    logScaled (lowerLogPower a b j)≤r^(2*j+1) := by
  induction j with
  | zero => simpa [lowerLogPower] using ha
  | succ j ih =>
    rw [lowerLogPower,show 2*(j+1)+1=(2*j+1)+2 by omega,pow_add]
    exact (scaledFloorMul _ _).trans (mul_le_mul ih hb (by positivity) (by positivity))

private theorem upperLogPower_sound {a b : ℕ} {r : ℝ} (hr : 0≤r)
    (ha : r≤logScaled a) (hb : r^2≤logScaled b) (j : ℕ) :
    r^(2*j+1)≤logScaled (upperLogPower a b j) := by
  induction j with
  | zero => simpa [upperLogPower] using ha
  | succ j ih =>
    rw [upperLogPower,show 2*(j+1)+1=(2*j+1)+2 by omega,pow_add]
    exact (mul_le_mul ih hb (by positivity) (by positivity)).trans (scaledCeilMul _ _)

private theorem logTerm_floor (a b : ℕ) (hb : 0<b) :
    logScaled (2*a/b)≤2*logScaled a/b := by
  calc
    _ ≤ (((2*a:ℕ):ℝ)/b)/logScale :=
      div_le_div_of_nonneg_right (floorDiv_real (2*a) b hb) logScale_real_pos.le
    _ = _ := by push_cast; ring

private theorem logTerm_ceil (m a b : ℕ) (hb : 0<b) :
    (m:ℝ)*logScaled a/b≤logScaled (ceilDiv (m*a) b) := by
  calc
    _ = (((m*a:ℕ):ℝ)/b)/logScale := by push_cast; ring
    _ ≤ _ := div_le_div_of_nonneg_right (ceilDiv_real (m*a) b hb) logScale_real_pos.le

def normalizedLogBoundsWithTerms (n a b : ℕ) : ℕ × ℕ :=
  let lo := (a-b)*logScale/(a+b)
  let hi := ceilDiv ((a-b)*logScale) (a+b)
  let loSq := lo*lo/logScale
  let hiSq := ceilDiv (hi*hi) logScale
  (∑ j ∈ Finset.range n, 2*lowerLogPower lo loSq j/(2*j+1),
   (∑ j ∈ Finset.range n, ceilDiv (2*upperLogPower hi hiSq j) (2*j+1))+
           ceilDiv (9*upperLogPower hi hiSq n) 4)

theorem normalizedLogBoundsWithTerms_sound (n a b : ℕ) (hb : 0<b) (hba : b≤a) (hab : a≤2*b) :
    logScaled (normalizedLogBoundsWithTerms n a b).1≤Real.log ((a:ℝ)/b) ∧
      Real.log ((a:ℝ)/b)≤logScaled (normalizedLogBoundsWithTerms n a b).2 := by
  let r := ((a-b:ℕ):ℝ)/((a+b:ℕ):ℝ)
  let lo := (a-b)*logScale/(a+b)
  let hi := ceilDiv ((a-b)*logScale) (a+b)
  let ls := lo*lo/logScale
  let us := ceilDiv (hi*hi) logScale
  have hab_pos : 0<a+b := by omega
  have hr : 0≤r := by dsimp [r]; positivity
  have hA : (a:ℝ)≤2*(b:ℝ) := by exact_mod_cast hab
  have hB : (0:ℝ)<b := by exact_mod_cast hb
  have hA₀ : 0<(a:ℝ) := by exact_mod_cast (hb.trans_le hba)
  have hr₃ : r≤1/3 := by
    dsimp [r]
    rw [Nat.cast_sub hba,Nat.cast_add,div_le_iff₀ (add_pos hA₀ hB)]
    linarith only [hA]
  have hr₁ : r<1 := hr₃.trans_lt (by norm_num)
  have hratio : (1+r)/(1-r)=(a:ℝ)/b := by
    dsimp [r]
    rw [Nat.cast_sub hba,Nat.cast_add]
    field_simp [hB.ne']
    <;> ring
  have hlo : logScaled lo≤r := scaledFloor _ _ hab_pos
  have hhi : r≤logScaled hi := scaledCeil _ _ hab_pos
  have hls : logScaled ls≤r^2 := by
    rw [pow_two]
    exact (scaledFloorMul lo lo).trans (mul_le_mul hlo hlo (by positivity) hr)
  have hus : r^2≤logScaled us := by
    rw [pow_two]
    exact (mul_le_mul hhi hhi hr (by positivity)).trans (scaledCeilMul hi hi)
  have hLo (j : ℕ) : logScaled (2*lowerLogPower lo ls j/(2*j+1))≤
      2*(r^(2*j+1))/((2*j+1:ℕ):ℝ) := by
    exact (logTerm_floor _ _ (by omega)).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (lowerLogPower_sound hr hlo hls j)
        (by norm_num)) (by positivity))
  have hHi (j : ℕ) : 2*(r^(2*j+1))/((2*j+1:ℕ):ℝ)≤
      logScaled (ceilDiv (2*upperLogPower hi us j) (2*j+1)) := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (upperLogPower_sound hr hhi hus j) (by norm_num)) (by positivity)).trans ?_
    exact logTerm_ceil 2 _ _ (by omega)
  have hmainder : 2*(r^(2*n+1)/(1-r^2))≤logScaled (ceilDiv (9*upperLogPower hi us n) 4) := by
    have hrsq : r^2≤(1/3:ℝ)^2 := by gcongr
    have hn : 0<1-r^2 := by linarith only [hrsq]
    have hp : 0≤r^(2*n+1) := pow_nonneg hr _
    have hf : (2:ℝ)/(1-r^2)≤9/4 := by
      rw [div_le_iff₀ hn]
      linarith only [hrsq]
    have hrat : 2*(r^(2*n+1)/(1-r^2)) ≤ 9*r^(2*n+1)/4 := by
      calc
        _ = (2/(1-r^2))*r^(2*n+1) := by ring
        _ ≤ (9/4)*r^(2*n+1) := mul_le_mul_of_nonneg_right hf hp
        _ = _ := by ring
    refine hrat.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (upperLogPower_sound hr hhi hus n) (by norm_num)) (by norm_num)).trans ?_)
    exact logTerm_ceil 9 _ 4 (by decide)
  have C₁ := Real.sum_range_le_log_div hr hr₁ n
  have C₂ := Real.log_div_le_sum_range_add hr hr₁ n
  rw [hratio] at C₁ C₂
  have H₁ := Finset.sum_le_sum (s:=Finset.range n) fun j _ => hLo j
  have H₂ := Finset.sum_le_sum (s:=Finset.range n) fun j _ => hHi j
  simp only [logScaled,← Finset.sum_div,← Nat.cast_sum] at H₁ H₂
  push_cast at H₁ H₂
  have C (j : ℕ) : 2*r^(2*j+1)/(2*(j:ℝ)+1)=2*(r^(2*j+1)/(2*(j:ℝ)+1)) := by ring
  simp_rw [C,← Finset.mul_sum] at H₁ H₂
  constructor
  · change logScaled (∑ j ∈ Finset.range n,2*lowerLogPower lo ls j/(2*j+1))≤_
    simp only [logScaled,Nat.cast_sum]
    linarith only [H₁,C₁]
  · change _≤logScaled ((∑ j ∈ Finset.range n,ceilDiv (2*upperLogPower hi us j) (2*j+1))+
        ceilDiv (9*upperLogPower hi us n) 4)
    simp only [logScaled,Nat.cast_add,add_div,Nat.cast_sum] at hmainder ⊢
    linarith only [H₂,C₂,hmainder]

def normalizedLogBounds : ℕ → ℕ → ℕ × ℕ := normalizedLogBoundsWithTerms 22

theorem normalizedLogBounds_sound (a b : ℕ) (hb : 0<b) (hba : b≤a) (hab : a≤2*b) :
    logScaled (normalizedLogBounds a b).1≤Real.log ((a:ℝ)/b) ∧
      Real.log ((a:ℝ)/b)≤logScaled (normalizedLogBounds a b).2 :=
  normalizedLogBoundsWithTerms_sound 22 a b hb hba hab


end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold

set_option autoImplicit false

structure LogWitness where
  num : ℕ
  den : ℕ
  shift : ℤ

def LogWitness.rational (a : LogWitness) : ℚ := (a.num:ℚ)/a.den*(2:ℚ)^a.shift

def LogWitness.Valid (a : LogWitness) (x : ℚ) : Prop :=
  0<a.den ∧ a.den≤a.num ∧ a.num≤2*a.den ∧ x=a.rational

instance (a : LogWitness) (x : ℚ) : Decidable (a.Valid x) := by
  unfold LogWitness.Valid
  infer_instance

private def logTwoIntegerBounds : ℕ × ℕ :=
  (69314718055994530941721528616600,69314718055994530941797688462369)

private theorem exact_log_two_bounds : normalizedLogBounds 2 1=logTwoIntegerBounds := by
  decide +kernel

def LogWitness.bounds (a : LogWitness) : ℤ × ℤ :=
  let l := normalizedLogBounds a.num a.den
  let base := logTwoIntegerBounds
  if 0≤a.shift then
    (l.1+a.shift*base.1,l.2+a.shift*base.2)
  else (l.1+a.shift*base.2,l.2+a.shift*base.1)

private theorem LogWitness.real_eq {a : LogWitness} {x : ℚ} (ha : a.Valid x) :
    (x:ℝ)=(a.num:ℝ)/a.den*(2:ℝ)^a.shift := by
  rw [ha.2.2.2]
  simp [LogWitness.rational]

theorem LogWitness.real_pos {a : LogWitness} {x : ℚ} (ha : a.Valid x) : 0<(x:ℝ) := by
  rw [LogWitness.real_eq ha]
  have hn : 0<a.num := ha.1.trans_le ha.2.1
  have hn' : 0<(a.num:ℝ) := by exact_mod_cast hn
  have hd' : 0<(a.den:ℝ) := by exact_mod_cast ha.1
  exact mul_pos (div_pos hn' hd') (zpow_pos (by norm_num) _)

theorem LogWitness.sound {a : LogWitness} {x : ℚ} (ha : a.Valid x) :
    (a.bounds.1:ℝ)/logScale≤Real.log (x:ℝ) ∧
      Real.log (x:ℝ)≤(a.bounds.2:ℝ)/logScale := by
  have hb := normalizedLogBounds_sound a.num a.den ha.1 ha.2.1 ha.2.2.1
  have ht := normalizedLogBounds_sound 2 1 (by decide) (by decide) (by decide)
  rw [exact_log_two_bounds] at ht
  norm_num at ht
  have hn : (0:ℝ)<a.num := by exact_mod_cast (ha.1.trans_le ha.2.1)
  have hd : (0:ℝ)<a.den := by exact_mod_cast ha.1
  rw [LogWitness.real_eq ha,Real.log_mul (div_pos hn hd).ne' (zpow_pos (by norm_num : (0:ℝ)<2) _).ne',
    Real.log_zpow]
  by_cases h : 0≤a.shift
  · rw [LogWitness.bounds,if_pos h]
    push_cast
    simp only [add_div,mul_div_assoc]
    have hE : (0:ℝ)≤a.shift := by exact_mod_cast h
    exact ⟨add_le_add hb.1 (mul_le_mul_of_nonneg_left ht.1 hE),
      add_le_add hb.2 (mul_le_mul_of_nonneg_left ht.2 hE)⟩
  · rw [LogWitness.bounds,if_neg h]
    push_cast
    simp only [add_div,mul_div_assoc]
    have hE : (a.shift:ℝ)≤0 := by exact_mod_cast (le_of_not_ge h)
    exact ⟨add_le_add hb.1 (mul_le_mul_of_nonpos_left ht.2 hE),
      add_le_add hb.2 (mul_le_mul_of_nonpos_left ht.1 hE)⟩

private theorem scale_pos : (0:ℝ)<logScale := by norm_num [logScale]

theorem rational_rpow_upper {x y p : ℚ} (a b : LogWitness)
    (ha : a.Valid x) (hb : b.Valid y) (hp : 0≤p)
    (test : (p:ℚ)*(a.bounds.2:ℚ)≤(b.bounds.1:ℚ)) :
    (x:ℝ)^(p:ℝ)≤(y:ℝ) := by
  have hp' : (0:ℝ)≤p := by exact_mod_cast hp
  have htest : (p:ℝ)*(a.bounds.2:ℝ)≤(b.bounds.1:ℝ) := by exact_mod_cast test
  have hs := div_le_div_of_nonneg_right htest scale_pos.le
  rw [mul_div_assoc] at hs
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos (LogWitness.real_pos ha) _) (LogWitness.real_pos hb)).mp
  rw [Real.log_rpow (LogWitness.real_pos ha)]
  exact ((mul_le_mul_of_nonneg_left (LogWitness.sound ha).2 hp').trans hs).trans (LogWitness.sound hb).1

theorem rational_rpow_lower {x y p : ℚ} (a b : LogWitness)
    (ha : a.Valid x) (hb : b.Valid y) (hp : 0≤p)
    (test : (b.bounds.2:ℚ)≤(p:ℚ)*(a.bounds.1:ℚ)) :
    (y:ℝ)≤(x:ℝ)^(p:ℝ) := by
  have hp' : (0:ℝ)≤p := by exact_mod_cast hp
  have htest : (b.bounds.2:ℝ)≤(p:ℝ)*(a.bounds.1:ℝ) := by exact_mod_cast test
  have hs := div_le_div_of_nonneg_right htest scale_pos.le
  rw [mul_div_assoc] at hs
  apply (Real.log_le_log_iff (LogWitness.real_pos hb) (Real.rpow_pos_of_pos (LogWitness.real_pos ha) _)).mp
  rw [Real.log_rpow (LogWitness.real_pos ha)]
  exact ((LogWitness.sound hb).2.trans hs).trans (mul_le_mul_of_nonneg_left (LogWitness.sound ha).1 hp')


end HlawkaSchatten.Threshold
end

section
open Set
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

noncomputable def signedMoment (q t : ℝ) : ℝ :=
  if 0≤t then t^(q-1) else -(-t)^(q-1)

theorem signedMoment_mono {q : ℝ} (hq : 1≤q) : Monotone (signedMoment q) := by
  intro s t h
  unfold signedMoment
  have hp : 0≤q-1 := sub_nonneg.mpr hq
  by_cases hs : 0≤s
  · rw [if_pos hs,if_pos (hs.trans h)]
    exact Real.rpow_le_rpow hs h hp
  · by_cases ht : 0≤t
    · rw [if_neg hs,if_pos ht]
      exact (neg_nonpos.mpr (Real.rpow_nonneg (by linarith only [hs]) _)).trans
        (Real.rpow_nonneg ht _)
    · rw [if_neg hs,if_neg ht]
      exact neg_le_neg (Real.rpow_le_rpow (by linarith only [ht]) (by linarith only [h]) hp)

theorem hasDerivAt_moment {q : ℝ} (hq : 1<q) (t : ℝ) :
    HasDerivAt (moment q) (q*signedMoment q t) t := by
  have hv : q*signedMoment q t=q*|t|^(q-2)*t := by
    unfold signedMoment
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · rw [if_neg (not_le.mpr ht),abs_of_neg ht,show q-1=q-2+1 by ring,
        Real.rpow_add_one (neg_ne_zero.mpr ht.ne)]
      ring
    · simp [Real.zero_rpow (sub_ne_zero.mpr hq.ne')]
    · rw [if_pos ht.le,abs_of_pos ht,show q-1=q-2+1 by ring,Real.rpow_add_one ht.ne']
      ring
  rw [hv]
  exact hasDerivAt_abs_rpow t hq

/-- A signed linear combination of scalar power moments of affine forms. -/
noncomputable def affinePowerSum {ι : Type*} [Fintype ι] (q : ℝ) (w c u v : ι → ℝ)
    (x y : ℝ) : ℝ := ∑ i,w i*moment q (c i+u i*x+v i*y)

/-- A partial derivative divided by the common power q. -/
noncomputable def affinePowerPartial {ι : Type*} [Fintype ι] (q : ℝ) (w c u v d : ι → ℝ)
    (x y : ℝ) : ℝ := ∑ i,w i*d i*signedMoment q (c i+u i*x+v i*y)

private theorem affinePower_line_deriv {ι : Type*} [Fintype ι] {q : ℝ} (hq : 1<q)
    (w c u v : ι → ℝ) (x y r : ℝ) :
    HasDerivAt (fun t => affinePowerSum q w c u v (t*x) (t*y))
      (q*(x*affinePowerPartial q w c u v u (r*x) (r*y)+
           y*affinePowerPartial q w c u v v (r*x) (r*y))) r := by
  have H (i : ι) :
      HasDerivAt (fun t => w i*moment q (c i+u i*(t*x)+v i*(t*y)))
        (w i*(q*signedMoment q (c i+u i*(r*x)+v i*(r*y))*(u i*x+v i*y))) r := by
    have h₁ := ((hasDerivAt_id r).mul_const x).const_mul (u i) |>.const_add (c i)
    have h₂ := ((hasDerivAt_id r).mul_const y).const_mul (v i)
    simpa only [Function.comp_apply,Pi.add_apply,id_eq,one_mul] using
      ((hasDerivAt_moment hq _).comp r (h₁.add h₂)).const_mul (w i)
  have Hsum := HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => H i)
  have hder : (∑ i,w i*(q*signedMoment q (c i+u i*(r*x)+v i*(r*y))*(u i*x+v i*y)))=
      q*(x*affinePowerPartial q w c u v u (r*x) (r*y)+
          y*affinePowerPartial q w c u v v (r*x) (r*y)) := by
    unfold affinePowerPartial
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hder] at Hsum
  exact Hsum

theorem affinePowerSum_le_midpoint {ι : Type*} [Fintype ι] {q : ℝ} (hq : 1<q)
    (w c u v : ι → ℝ) {rx ry lx ly x y : ℝ}
    (hlx : 0≤lx) (hly : 0≤ly) (hx : |x|≤rx) (hy : |y|≤ry)
    (gx : ∀ a b : ℝ, |a|≤rx → |b|≤ry → |affinePowerPartial q w c u v u a b|≤lx)
    (gy : ∀ a b : ℝ, |a|≤rx → |b|≤ry → |affinePowerPartial q w c u v v a b|≤ly) :
    affinePowerSum q w c u v x y≤affinePowerSum q w c u v 0 0+q*(rx*lx+ry*ly) := by
  let F (t : ℝ) := affinePowerSum q w c u v (t*x) (t*y)
  obtain ⟨t,ht,hder⟩ := exists_deriv_eq_slope F (show (0:ℝ)<1 by norm_num)
    (fun t _ => (affinePower_line_deriv hq w c u v x y t).continuousAt.continuousWithinAt)
    (fun t _ => (affinePower_line_deriv hq w c u v x y t).differentiableAt.differentiableWithinAt)
  rw [(affinePower_line_deriv hq w c u v x y t).deriv] at hder
  have hscale (z R : ℝ) (h : |z|≤R) : |t*z|≤R := by
    rw [abs_mul,abs_of_nonneg ht.1.le]
    exact (mul_le_mul_of_nonneg_right ht.2.le (abs_nonneg z)).trans_eq (one_mul _)|>.trans h
  have Hx := gx _ _ (hscale _ _ hx) (hscale _ _ hy)
  have Hy := gy _ _ (hscale _ _ hx) (hscale _ _ hy)
  have hprod (z a L R : ℝ) (hz : |z|≤R) (ha : |a|≤L) (hL : 0≤L) : z*a≤R*L := by
    calc
      z*a ≤ |z*a| := le_abs_self _
      _ = |z| * |a| := abs_mul _ _
      _ ≤ |z| * L := mul_le_mul_of_nonneg_left ha (abs_nonneg _)
      _ ≤ R*L := mul_le_mul_of_nonneg_right hz hL
  have H := mul_le_mul_of_nonneg_left (add_le_add (hprod _ _ _ _ hx Hx hlx)
    (hprod _ _ _ _ hy Hy hly)) (zero_lt_one.trans hq).le
  simp only [F,one_mul,zero_mul,sub_zero,div_one] at hder
  linarith only [hder,H]


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

structure RatInterval where
  lo : ℚ
  hi : ℚ

def RatInterval.Contains (I : RatInterval) (x : ℝ) : Prop := (I.lo:ℝ)≤x ∧ x≤(I.hi:ℝ)

def RatInterval.scale (b : ℚ) (I : RatInterval) : RatInterval :=
  if 0≤b then ⟨b*I.lo,b*I.hi⟩ else ⟨b*I.hi,b*I.lo⟩

def RatInterval.sum {ι : Type*} [Fintype ι] (F : ι → RatInterval) : RatInterval :=
  ⟨∑ i,(F i).lo,∑ i,(F i).hi⟩

def RatInterval.absUpper (I : RatInterval) : ℚ := max (-I.lo) I.hi

theorem RatInterval.contains_scale {x : ℝ} {I : RatInterval} (h : I.Contains x) (b : ℚ) :
    (I.scale b).Contains ((b:ℝ)*x) := by
  unfold RatInterval.Contains RatInterval.scale
  by_cases H : 0≤b
  · rw [if_pos H]
    have H' : (0:ℝ)≤b := by exact_mod_cast H
    simp only [Rat.cast_mul]
    exact ⟨mul_le_mul_of_nonneg_left h.1 H',mul_le_mul_of_nonneg_left h.2 H'⟩
  · rw [if_neg H]
    have H' : (b:ℝ)≤0 := by exact_mod_cast (le_of_not_ge H)
    simp only [Rat.cast_mul]
    exact ⟨mul_le_mul_of_nonpos_left h.2 H',mul_le_mul_of_nonpos_left h.1 H'⟩

theorem RatInterval.contains_sum {ι : Type*} [Fintype ι] {F : ι → RatInterval} {f : ι → ℝ}
    (h : ∀ i,(F i).Contains (f i)) : (RatInterval.sum F).Contains (∑ i,f i) := by
  unfold RatInterval.sum RatInterval.Contains
  simp only [Rat.cast_sum]
  exact ⟨Finset.sum_le_sum fun i _ => (h i).1,Finset.sum_le_sum fun i _ => (h i).2⟩

theorem RatInterval.abs_le_upper {x : ℝ} {I : RatInterval} (h : I.Contains x) :
    |x|≤(I.absUpper:ℝ) := by
  have h₁ : -I.lo≤I.absUpper := le_max_left _ _
  have h₂ : I.hi≤I.absUpper := le_max_right _ _
  have hL : -(I.lo:ℝ)≤(I.absUpper:ℝ) := by exact_mod_cast h₁
  have hR : (I.hi:ℝ)≤(I.absUpper:ℝ) := by exact_mod_cast h₂
  exact abs_le.mpr ⟨(neg_le_neg hL).trans_eq (neg_neg _)|>.trans h.1,h.2.trans hR⟩

def affineArgumentInterval (c u v rx ry : ℚ) : RatInterval :=
  ⟨c - |u| * rx - |v| * ry,c + |u| * rx + |v| * ry⟩

theorem affineArgument_contains {c u v rx ry : ℚ} {a b : ℝ}
    (ha : |a|≤(rx:ℝ)) (hb : |b|≤(ry:ℝ)) :
    (affineArgumentInterval c u v rx ry).Contains ((c:ℝ)+(u:ℝ)*a+(v:ℝ)*b) := by
  have A : |(u:ℝ)*a|≤|(u:ℝ)| * (rx:ℝ) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)
  have B : |(v:ℝ)*b|≤|(v:ℝ)| * (ry:ℝ) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
  obtain ⟨al,au⟩ := abs_le.mp A
  obtain ⟨bl,bu⟩ := abs_le.mp B
  simp only [affineArgumentInterval,RatInterval.Contains,Rat.cast_sub,Rat.cast_add,
    Rat.cast_mul,Rat.cast_abs]
  constructor <;> linarith only [al,au,bl,bu]

def affinePowerBound {ι : Type*} [Fintype ι] (w u v : ι → ℚ) (center slope : ι → RatInterval)
    (rx ry qUpper : ℚ) : ℚ :=
  let C := RatInterval.sum (fun i => (center i).scale (w i))
  let U := RatInterval.sum (fun i => (slope i).scale (w i*u i))
  let V := RatInterval.sum (fun i => (slope i).scale (w i*v i))
  C.hi+qUpper*(rx*U.absUpper+ry*V.absUpper)

theorem affinePowerBound_sound {ι : Type*} [Fintype ι] {q : ℝ} (hq : 1<q)
    (w c u v : ι → ℚ) (center slope : ι → RatInterval) {rx ry qUpper : ℚ}
    (hqUpper : q≤(qUpper:ℝ)) (hc : ∀ i,(center i).Contains (moment q (c i:ℝ)))
    (hj : ∀ i t, (affineArgumentInterval (c i) (u i) (v i) rx ry).Contains t →
      (slope i).Contains (signedMoment q t)) {x y : ℝ} (hx : |x|≤(rx:ℝ)) (hy : |y|≤(ry:ℝ)) :
    affinePowerSum q (fun i => w i) (fun i => c i) (fun i => u i) (fun i => v i) x y≤
      (affinePowerBound w u v center slope rx ry qUpper:ℝ) := by
  let C := RatInterval.sum (fun i => (center i).scale (w i))
  let U := RatInterval.sum (fun i => (slope i).scale (w i*u i))
  let V := RatInterval.sum (fun i => (slope i).scale (w i*v i))
  let pp (d : ι → ℚ) (a b : ℝ) :=
    affinePowerPartial q (fun i => w i) (fun i => c i) (fun i => u i) (fun i => v i)
      (fun i => d i) a b
  have H (d : ι → ℚ) (a b : ℝ) (ha : |a|≤(rx:ℝ)) (hb : |b|≤(ry:ℝ)) :
      |pp d a b|≤((RatInterval.sum fun i => (slope i).scale (w i*d i)).absUpper:ℝ) := by
    have h := RatInterval.contains_sum fun i =>
      RatInterval.contains_scale (hj i _ (affineArgument_contains ha hb)) (w i*d i)
    simpa only [pp,affinePowerPartial,Rat.cast_mul] using RatInterval.abs_le_upper h
  have hmid := RatInterval.contains_sum fun i => RatInterval.contains_scale (hc i) (w i)
  have hm : affinePowerSum q (fun i => w i) (fun i => c i) (fun i => u i) (fun i => v i) 0 0≤(C.hi:ℝ) := by
    simpa only [affinePowerSum,mul_zero,add_zero] using hmid.2
  have hx₀ := (abs_nonneg _).trans hx
  have hy₀ := (abs_nonneg _).trans hy
  have hxZero : |(0:ℝ)|≤(rx:ℝ) := by simpa only [abs_zero] using hx₀
  have hyZero : |(0:ℝ)|≤(ry:ℝ) := by simpa only [abs_zero] using hy₀
  have hU : (0:ℝ)≤U.absUpper := (abs_nonneg _).trans (H u 0 0 hxZero hyZero)
  have hV : (0:ℝ)≤V.absUpper := (abs_nonneg _).trans (H v 0 0 hxZero hyZero)
  apply (affinePowerSum_le_midpoint hq _ _ _ _ hU hV hx hy (H u) (H v)).trans
  unfold affinePowerBound
  push_cast
  exact add_le_add hm (mul_le_mul_of_nonneg_right hqUpper
    (add_nonneg (mul_nonneg hx₀ hU) (mul_nonneg hy₀ hV)))


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

structure PowerIntervalCertificate where
  values : RatInterval
  argumentLog : LogWitness
  lowerLog : LogWitness
  upperLog : LogWitness

def lowerPowerExponent (x lo hi : ℚ) : ℚ := if x≤1 then hi else lo
def upperPowerExponent (x lo hi : ℚ) : ℚ := if x≤1 then lo else hi

def PowerIntervalCertificate.Valid (c : PowerIntervalCertificate) (x lo hi : ℚ) : Prop :=
  if x=0 then c.values.lo≤0 ∧ 0≤c.values.hi
  else c.argumentLog.Valid x ∧ c.upperLog.Valid c.values.hi ∧
    upperPowerExponent x lo hi*(c.argumentLog.bounds.2:ℚ)≤(c.upperLog.bounds.1:ℚ) ∧
    (c.values.lo≤0 ∨ c.lowerLog.Valid c.values.lo ∧
      (c.lowerLog.bounds.2:ℚ)≤lowerPowerExponent x lo hi*(c.argumentLog.bounds.1:ℚ))

instance (c : PowerIntervalCertificate) (x lo hi : ℚ) : Decidable (c.Valid x lo hi) := by
  unfold PowerIntervalCertificate.Valid
  split <;> infer_instance

theorem PowerIntervalCertificate.sound {c : PowerIntervalCertificate} {x lo hi : ℚ}
    (hc : c.Valid x lo hi) (hlo : 0<lo) {q : ℝ} (hl : (lo:ℝ)≤q) (hh : q≤(hi:ℝ)) :
    c.values.Contains ((x:ℝ)^q) := by
  have hLo : (0:ℝ)<lo := by exact_mod_cast hlo
  have hq := hLo.trans_le hl
  have hHi : (0:ℝ)<hi := hq.trans_le hh
  by_cases hzero : x=0
  · rw [PowerIntervalCertificate.Valid,if_pos hzero] at hc
    rw [hzero,Rat.cast_zero,Real.zero_rpow hq.ne']
    exact ⟨by exact_mod_cast hc.1,by exact_mod_cast hc.2⟩
  rw [PowerIntervalCertificate.Valid,if_neg hzero] at hc
  obtain ⟨ha,hb,hhigh,hlow⟩ := hc
  have hpos := LogWitness.real_pos ha
  have hplo : 0≤lowerPowerExponent x lo hi := by
    unfold lowerPowerExponent
    split
    · exact_mod_cast hHi.le
    · exact hlo.le
  have hphi : 0≤upperPowerExponent x lo hi := by
    unfold upperPowerExponent
    split
    · exact hlo.le
    · exact_mod_cast hHi.le
  have hleft : (x:ℝ)^((lowerPowerExponent x lo hi):ℝ)≤(x:ℝ)^q := by
    unfold lowerPowerExponent
    split
    · have h : (x:ℝ)≤1 := by exact_mod_cast ‹x≤1›
      exact Real.rpow_le_rpow_of_exponent_ge' hpos.le h hq.le hh
    · have h : (1:ℝ)≤x := by exact_mod_cast (le_of_not_ge ‹¬x≤1›)
      exact Real.rpow_le_rpow_of_exponent_le h hl
  have hright : (x:ℝ)^q≤(x:ℝ)^((upperPowerExponent x lo hi):ℝ) := by
    unfold upperPowerExponent
    split
    · have h : (x:ℝ)≤1 := by exact_mod_cast ‹x≤1›
      exact Real.rpow_le_rpow_of_exponent_ge' hpos.le h hLo.le hl
    · have h : (1:ℝ)≤x := by exact_mod_cast (le_of_not_ge ‹¬x≤1›)
      exact Real.rpow_le_rpow_of_exponent_le h hh
  refine ⟨?_,hright.trans (rational_rpow_upper _ _ ha hb hphi hhigh)⟩
  rcases hlow with h | ⟨h,test⟩
  · exact (show (c.values.lo:ℝ)≤0 by exact_mod_cast h).trans (Real.rpow_nonneg hpos.le _)
  · exact (rational_rpow_lower _ _ ha h hplo test).trans hleft

def signedPowerInterval (t : ℚ) (b : RatInterval) : RatInterval :=
  if 0≤t then b else ⟨-b.hi,-b.lo⟩

theorem signedPowerInterval_sound {t lo hi : ℚ} {b : PowerIntervalCertificate}
    (hb : b.Valid |t| lo hi) (hlo : 0<lo) {q : ℝ}
    (hl : (lo:ℝ)≤q-1) (hh : q-1≤(hi:ℝ)) :
    (signedPowerInterval t b.values).Contains (signedMoment q (t:ℝ)) := by
  have H := PowerIntervalCertificate.sound hb hlo hl hh
  rw [signedPowerInterval,signedMoment]
  by_cases ht : 0≤t
  · have ht' : (0:ℝ)≤t := by exact_mod_cast ht
    rw [if_pos ht,if_pos ht']
    simpa only [abs_of_nonneg ht] using H
  · have ht' : ¬ (0:ℝ)≤t := by exact_mod_cast ht
    have H' : b.values.Contains ((-(t:ℝ))^(q-1)) := by
      simpa only [abs_of_neg (lt_of_not_ge ht),Rat.cast_neg] using H
    rw [if_neg ht,if_neg ht']
    simp only [RatInterval.Contains,Rat.cast_neg]
    exact ⟨neg_le_neg H'.2,neg_le_neg H'.1⟩

structure PowerRowCertificate where
  center : PowerIntervalCertificate
  left : PowerIntervalCertificate
  right : PowerIntervalCertificate

def PowerRowCertificate.slopes (b : PowerRowCertificate) (arg : RatInterval) : RatInterval :=
  ⟨(signedPowerInterval arg.lo b.left.values).lo,(signedPowerInterval arg.hi b.right.values).hi⟩

def PowerRowCertificate.Valid (b : PowerRowCertificate) (c : ℚ) (arg : RatInterval)
    (lo hi : ℚ) : Prop :=
  b.center.Valid |c| lo hi ∧ b.left.Valid |arg.lo| (lo-1) (hi-1) ∧
    b.right.Valid |arg.hi| (lo-1) (hi-1)

instance (b : PowerRowCertificate) (c : ℚ) (arg : RatInterval) (lo hi : ℚ) :
    Decidable (b.Valid c arg lo hi) := by
  unfold PowerRowCertificate.Valid
  infer_instance

theorem PowerRowCertificate.sound {b : PowerRowCertificate} {c : ℚ} {arg : RatInterval}
    {lo hi : ℚ} (hb : b.Valid c arg lo hi) (hlo : 1<lo) {q : ℝ}
    (hl : (lo:ℝ)≤q) (hh : q≤(hi:ℝ)) :
      b.center.values.Contains (moment q (c:ℝ)) ∧
      ∀ t, arg.Contains t → (b.slopes arg).Contains (signedMoment q t) := by
  have H : b.center.values.Contains (|(c:ℝ)|^q) := by
    simpa only [Rat.cast_abs] using PowerIntervalCertificate.sound hb.1 (zero_lt_one.trans hlo) hl hh
  refine ⟨H,?_⟩
  intro t ht
  have hsub : 0<lo-1 := sub_pos.mpr hlo
  have hl' : ((lo-1:ℚ):ℝ)≤q-1 := by simpa using sub_le_sub_right hl 1
  have hh' : q-1≤((hi-1:ℚ):ℝ) := by simpa using sub_le_sub_right hh 1
  have hq : 1≤q := (show (1:ℝ)<lo by exact_mod_cast hlo).le.trans hl
  exact ⟨(signedPowerInterval_sound hb.2.1 hsub hl' hh').1.trans (signedMoment_mono hq ht.1),
    (signedMoment_mono hq ht.2).trans (signedPowerInterval_sound hb.2.2 hsub hl' hh').2⟩

theorem affinePowerSum_nonpos_of_certificate {ι : Type*} [Fintype ι] {q : ℝ}
    (w c u v : ι → ℚ) (certificate : ι → PowerRowCertificate) {rx ry lo hi : ℚ}
    (hlo : 1<lo) (hl : (lo:ℝ)≤q) (hh : q≤(hi:ℝ))
    (valid : ∀ i,(certificate i).Valid (c i) (affineArgumentInterval (c i) (u i) (v i) rx ry) lo hi)
    (total : affinePowerBound w u v (fun i => (certificate i).center.values)
      (fun i => (certificate i).slopes (affineArgumentInterval (c i) (u i) (v i) rx ry)) rx ry hi≤0)
    {x y : ℝ} (hx : |x|≤(rx:ℝ)) (hy : |y|≤(ry:ℝ)) :
    affinePowerSum q (fun i => w i) (fun i => c i) (fun i => u i) (fun i => v i) x y≤0 := by
  have hq : 1<q := (show (1:ℝ)<lo by exact_mod_cast hlo).trans_le hl
  have h (i : ι) := PowerRowCertificate.sound (valid i) hlo hl hh
  exact (affinePowerBound_sound hq w c u v _ _ hh (fun i => (h i).1)
    (fun i => (h i).2) hx hy).trans (by exact_mod_cast total)


end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold

set_option autoImplicit false

def RatInterval.point (a : ℚ) : RatInterval := ⟨a,a⟩
def RatInterval.add (a b : RatInterval) : RatInterval := ⟨a.lo+b.lo,a.hi+b.hi⟩
def RatInterval.sub (a b : RatInterval) : RatInterval := ⟨a.lo-b.hi,a.hi-b.lo⟩
def RatInterval.mulNonneg (a b : RatInterval) : RatInterval := ⟨a.lo*b.lo,a.hi*b.hi⟩
def RatInterval.reciprocal (a : RatInterval) : RatInterval := ⟨1/a.hi,1/a.lo⟩

theorem RatInterval.point_contains (a : ℚ) : (RatInterval.point a).Contains (a:ℝ) :=
  ⟨le_rfl,le_rfl⟩

theorem RatInterval.contains_add {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) : (a.add b).Contains (x+y) := by
  simp only [RatInterval.add,RatInterval.Contains,Rat.cast_add]
  exact ⟨add_le_add ha.1 hb.1,add_le_add ha.2 hb.2⟩

theorem RatInterval.contains_sub {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) : (a.sub b).Contains (x-y) := by
  simp only [RatInterval.sub,RatInterval.Contains,Rat.cast_sub]
  exact ⟨sub_le_sub ha.1 hb.2,sub_le_sub ha.2 hb.1⟩

def RatInterval.maximum (a b : RatInterval) : RatInterval :=
  ⟨max a.lo b.lo,max a.hi b.hi⟩

theorem RatInterval.contains_maximum {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) : (a.maximum b).Contains (max x y) := by
  simp only [RatInterval.maximum,RatInterval.Contains,Rat.cast_max]
  exact ⟨max_le_max ha.1 hb.1,max_le_max ha.2 hb.2⟩

def RatInterval.absolute (a : RatInterval) : RatInterval :=
  ⟨max 0 (max a.lo (-a.hi)),a.absUpper⟩

theorem RatInterval.contains_absolute {a : RatInterval} {x : ℝ} (ha : a.Contains x) :
    a.absolute.Contains |x| := by
  refine ⟨?_,RatInterval.abs_le_upper ha⟩
  simp only [RatInterval.absolute,Rat.cast_max,Rat.cast_zero,Rat.cast_neg]
  exact max_le (abs_nonneg _) (max_le (ha.1.trans (le_abs_self _))
    ((neg_le_neg ha.2).trans (neg_le_abs _)))

theorem RatInterval.contains_mulNonneg {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) (h₁ : 0≤a.lo) (h₂ : 0≤b.lo) :
    (a.mulNonneg b).Contains (x*y) := by
  have h₁' : (0:ℝ)≤a.lo := by exact_mod_cast h₁
  have h₂' : (0:ℝ)≤b.lo := by exact_mod_cast h₂
  simp only [RatInterval.mulNonneg,RatInterval.Contains,Rat.cast_mul]
  exact ⟨mul_le_mul ha.1 hb.1 h₂' (h₁'.trans ha.1),
    mul_le_mul ha.2 hb.2 (h₂'.trans hb.1) (h₁'.trans (ha.1.trans ha.2))⟩

def RatInterval.mul (a b : RatInterval) : RatInterval :=
  let lower := b.scale a.lo
  let upper := b.scale a.hi
  ⟨min lower.lo upper.lo,max lower.hi upper.hi⟩

theorem RatInterval.contains_mul {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) : (a.mul b).Contains (x*y) := by
  have lo := RatInterval.contains_scale hb a.lo
  have hi := RatInterval.contains_scale hb a.hi
  simp only [RatInterval.mul,RatInterval.Contains,Rat.cast_min,Rat.cast_max] at ⊢
  rcases le_total 0 y with hy | hy
  · exact ⟨(min_le_left _ _).trans (lo.1.trans (mul_le_mul_of_nonneg_right ha.1 hy)),
      (mul_le_mul_of_nonneg_right ha.2 hy).trans (hi.2.trans (le_max_right _ _))⟩
  · exact ⟨(min_le_right _ _).trans (hi.1.trans (mul_le_mul_of_nonpos_right ha.2 hy)),
      (mul_le_mul_of_nonpos_right ha.1 hy).trans (lo.2.trans (le_max_left _ _))⟩

theorem RatInterval.contains_reciprocal {a : RatInterval} {x : ℝ}
    (ha : a.Contains x) (h₁ : 0<a.lo) : a.reciprocal.Contains (1/x) := by
  have h₁' : (0:ℝ)<a.lo := by exact_mod_cast h₁
  simp only [RatInterval.reciprocal,RatInterval.Contains,Rat.cast_div,Rat.cast_one]
  exact ⟨one_div_le_one_div_of_le (h₁'.trans_le ha.1) ha.2,one_div_le_one_div_of_le h₁' ha.1⟩

def RatInterval.divPos (a b : RatInterval) : RatInterval :=
  a.mul b.reciprocal

theorem RatInterval.contains_divPos {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) (hn : 0<b.lo) :
    (a.divPos b).Contains (x/y) := by
  simpa only [RatInterval.divPos,div_eq_mul_inv,one_mul] using
    RatInterval.contains_mul ha (RatInterval.contains_reciprocal hb hn)

theorem RatInterval.contains_divNonneg {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) (h₁ : 0≤a.lo) (h₂ : 0<b.lo)
    (h₃ : 0≤b.reciprocal.lo) : (a.mulNonneg b.reciprocal).Contains (x/y) := by
  simpa only [div_eq_mul_inv,one_mul] using
    RatInterval.contains_mulNonneg ha (RatInterval.contains_reciprocal hb h₂) h₁ h₃

theorem RatInterval.contains_of_endpoints {a b : RatInterval} {x : ℝ}
    (ha : a.Contains x) (h₁ : b.lo≤a.lo) (h₂ : a.hi≤b.hi) : b.Contains x := by
  exact ⟨(by exact_mod_cast h₁ : (b.lo:ℝ)≤a.lo).trans ha.1,
    ha.2.trans (by exact_mod_cast h₂)⟩

theorem RatInterval.contains_rpow_of_certificates {a exponent : RatInterval} {x q : ℝ}
    (ha : a.Contains x) (he : exponent.Contains q) (hX : 0≤a.lo) (hE : 0<exponent.lo)
    {left right : PowerIntervalCertificate}
    (hl : left.Valid a.lo exponent.lo exponent.hi) (hr : right.Valid a.hi exponent.lo exponent.hi) :
    (⟨left.values.lo,right.values.hi⟩ : RatInterval).Contains (x^q) := by
  have h0 : (0:ℝ)≤a.lo := by exact_mod_cast hX
  have h1 : (0:ℝ)<exponent.lo := by exact_mod_cast hE
  have hq : 0≤q := h1.le.trans he.1
  have hl' := PowerIntervalCertificate.sound hl hE he.1 he.2
  have hr' := PowerIntervalCertificate.sound hr hE he.1 he.2
  exact ⟨hl'.1.trans (Real.rpow_le_rpow h0 ha.1 hq),
    (Real.rpow_le_rpow (h0.trans ha.1) ha.2 hq).trans hr'.2⟩


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

private def logTwo : LogWitness := ⟨1,1,1⟩
private def logThree : LogWitness := ⟨3,2,1⟩

private theorem criticalQ_bounds_of_integer_logs {lo hi : ℚ}
    (hlo₀ : (0:ℚ)≤lo) (hhi₀ : (0:ℚ)≤hi)
    (hlo : lo*(logTwo.bounds.2:ℚ)≤(logThree.bounds.1:ℚ))
    (hhi : (logThree.bounds.2:ℚ)≤hi*(logTwo.bounds.1:ℚ)) :
    (lo:ℝ)≤criticalQ ∧ criticalQ≤(hi:ℝ) := by
  have h₂ := LogWitness.sound (a:=logTwo) (x:=2) (by decide +kernel)
  have h₃ := LogWitness.sound (a:=logThree) (x:=3) (by decide +kernel)
  norm_num only [Rat.cast_ofNat] at h₂ h₃
  have hS : (0:ℝ)<logScale := by norm_num [logScale]
  have hlog : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hlo' : (lo:ℝ)*(logTwo.bounds.2:ℝ)≤(logThree.bounds.1:ℝ) := by
    exact_mod_cast hlo
  have hhi' : (logThree.bounds.2:ℝ)≤(hi:ℝ)*(logTwo.bounds.1:ℝ) := by
    exact_mod_cast hhi
  unfold criticalQ
  constructor
  · refine (le_div_iff₀ hlog).mpr ?_
    have hnonneg : (0:ℝ)≤lo := by exact_mod_cast hlo₀
    exact (mul_le_mul_of_nonneg_left h₂.2 hnonneg).trans
      ((by simpa only [mul_div_assoc] using div_le_div_of_nonneg_right hlo' hS.le) :
        (lo:ℝ)*((logTwo.bounds.2:ℝ)/logScale)≤
          (logThree.bounds.1:ℝ)/logScale) |>.trans h₃.1
  · refine (div_le_iff₀ hlog).mpr ?_
    have hnonneg : (0:ℝ)≤hi := by exact_mod_cast hhi₀
    exact h₃.2.trans (((by simpa only [mul_div_assoc] using
      div_le_div_of_nonneg_right hhi' hS.le) :
        (logThree.bounds.2:ℝ)/logScale≤
          (hi:ℝ)*((logTwo.bounds.1:ℝ)/logScale)).trans
      (mul_le_mul_of_nonneg_left h₂.1 hnonneg))

theorem criticalQ_rational_bounds :
    ((39624/25000:ℚ):ℝ)≤criticalQ ∧ criticalQ≤((396241/250000:ℚ):ℝ) :=
  criticalQ_bounds_of_integer_logs (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem criticalQ_tight_rational_bounds :
    ((780239/492276:ℚ):ℝ)≤criticalQ ∧ criticalQ≤((301994/190537:ℚ):ℝ) :=
  criticalQ_bounds_of_integer_logs (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

def rayPoint {R : Type*} [One R] (main : Fin 3) (x y : R) : Fin 3 → R :=
  ![![1,x,y],![x,1,y],![x,y,1]] main

private theorem rayPoint_zero {R : Type*} [One R] (x y : R) : rayPoint 0 x y=![1,x,y] := rfl
private theorem rayPoint_one {R : Type*} [One R] (x y : R) : rayPoint 1 x y=![x,1,y] := rfl
private theorem rayPoint_two {R : Type*} [One R] (x y : R) : rayPoint 2 x y=![x,y,1] := rfl

theorem ray_normalize (v : Fin 3 → ℝ) (h : v≠0) :
    ∃ (t : ℝ) (main : Fin 3) (x y : ℝ), |x|≤1 ∧ |y|≤1 ∧ v=t • rayPoint main x y := by
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun i => |v i|) Finset.univ_nonempty
  have hmax (k : Fin 3) : |v k|≤|v j| := hj k (Finset.mem_univ k)
  have ht : v j≠0 := by
    intro he
    apply h
    funext k
    have H := hmax k
    rw [he,abs_zero] at H
    exact abs_eq_zero.mp (le_antisymm H (abs_nonneg _))
  have hratio (k : Fin 3) : |v k/v j|≤1 := by
    rw [abs_div,div_le_iff₀ (abs_pos.mpr ht),one_mul]
    exact hmax k
  fin_cases j
  · refine ⟨v 0,0,v 1/v 0,v 2/v 0,hratio 1,hratio 2,?_⟩
    funext k
    fin_cases k <;> simp [rayPoint_zero,Pi.smul_apply,Matrix.cons_val_two,smul_eq_mul,
      (show v 0≠0 from ht),mul_comm (v 0)]
  · refine ⟨v 1,1,v 0/v 1,v 2/v 1,hratio 0,hratio 2,?_⟩
    funext k
    fin_cases k <;> simp [rayPoint_one,Pi.smul_apply,Matrix.cons_val_two,smul_eq_mul,
      (show v 1≠0 from ht),mul_comm (v 1)]
  · refine ⟨v 2,2,v 0/v 2,v 1/v 2,hratio 0,hratio 1,?_⟩
    funext k
    fin_cases k <;> simp [rayPoint_two,Pi.smul_apply,Matrix.cons_val_two,smul_eq_mul,
      (show v 2≠0 from ht),mul_comm (v 2)]

def RayBudget (q : ℝ) (w : Fin 4 → ℝ) (a x : Fin 3 → ℝ) (h : ℝ) : Prop :=
  (∑ i,w i * moment q ((signCenters (x 0) (x 1) (x 2) i-h)/2))≤
    ∑ j,a j * moment q (x j)

private theorem signCenters_mul (t x y z : ℝ) (i : Fin 4) :
    signCenters (t*x) (t*y) (t*z) i = t*signCenters x y z i := by
  fin_cases i <;> simp [signCenters,Matrix.cons_val_two,Matrix.cons_val_three] <;> ring

theorem RayBudget.scale {q : ℝ} {w : Fin 4 → ℝ} {a x : Fin 3 → ℝ} {h : ℝ}
    (H : RayBudget q w a x h) (t : ℝ) : RayBudget q w a (t • x) (t*h) := by
  have moment_mul (s : ℝ) : moment q (t*s)=|t|^q*moment q s := by
    rw [moment,abs_mul,Real.mul_rpow (abs_nonneg _) (abs_nonneg _),moment]
  unfold RayBudget at H ⊢
  simp only [Pi.smul_apply,smul_eq_mul]
  simp_rw [signCenters_mul,← mul_sub,mul_div_assoc,moment_mul]
  have reorder (a b : ℝ) : a*(|t|^q*b)=|t|^q*(a*b) := by ring
  simp_rw [reorder,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left H (Real.rpow_nonneg (abs_nonneg _) _)

theorem scalarBudget_of_charts {q : ℝ} {w : Fin 4 → ℝ} {a : Fin 3 → ℝ} {cap : ℝ}
    (hq : 0<q) (ha : ∀ j,0≤a j) (hs : ∑ j,a j≤cap)
    (charts : ∀ (main : Fin 3) (x y : ℝ), |x|≤1 → |y|≤1 →
      ∃ h, RayBudget q w a (rayPoint main x y) h) :
    ScalarBudget q w cap := by
  refine ⟨a,ha,hs,?_⟩
  intro v
  by_cases h : v=0
  · subst v
    refine ⟨0,?_⟩
    have hc : signCenters (0:ℝ) 0 0=0 := by
      funext i
      fin_cases i <;> norm_num [signCenters,Matrix.cons_val_two,Matrix.cons_val_three]
    simp [hc,moment,Real.zero_rpow hq.ne']
  obtain ⟨t,main,x,y,hx,hy,he⟩ := ray_normalize v h
  obtain ⟨u,hu⟩ := charts main x y hx hy
  exact ⟨t*u,he.symm ▸ hu.scale t⟩

end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 2500000

structure RayRectangle where
  horizontal : RatInterval
  vertical : RatInterval

private def RatInterval.midpoint (r : RatInterval) : ℚ := (r.lo+r.hi)/2
def RatInterval.radius (r : RatInterval) : ℚ := (r.hi-r.lo)/2
private def RatInterval.half (r : RatInterval) (right : Bool) : RatInterval :=
  if right then ⟨r.midpoint,r.hi⟩ else ⟨r.lo,r.midpoint⟩

def RayRectangle.root : RayRectangle := ⟨⟨-1,1⟩,⟨-1,1⟩⟩

def RayRectangle.half (r : RayRectangle) (vertical right : Bool) : RayRectangle :=
  if vertical then ⟨r.horizontal,r.vertical.half right⟩ else ⟨r.horizontal.half right,r.vertical⟩

private theorem RatInterval.centered {r : RatInterval} {x : ℝ} (hx : r.Contains x) :
    |x-(r.midpoint:ℝ)|≤(r.radius:ℝ) := by
  obtain ⟨h0,h1⟩ := hx
  rw [abs_le, RatInterval.radius, RatInterval.midpoint]
  push_cast
  constructor <;> linarith only [h0,h1]

private theorem RatInterval.half_covers {r : RatInterval} {x : ℝ} (hx : r.Contains x) :
    ∃ right, (r.half right).Contains x := by
  obtain ⟨h0,h1⟩ := hx
  rcases le_or_gt x (r.midpoint:ℝ) with h | h
  · exact ⟨false,h0,h⟩
  · exact ⟨true,h.le,h1⟩

theorem RayRectangle.half_covers {r : RayRectangle} {x y : ℝ}
    (hx : r.horizontal.Contains x) (hy : r.vertical.Contains y) (axis : Bool) :
    ∃ side, (r.half axis side).horizontal.Contains x ∧ (r.half axis side).vertical.Contains y := by
  cases axis
  · obtain ⟨side,hs⟩ := RatInterval.half_covers hx
    exact ⟨side,hs,hy⟩
  · obtain ⟨side,hs⟩ := RatInterval.half_covers hy
    exact ⟨side,hx,hs⟩

structure RayProfile where
  weights : Fin 4 → ℚ
  coefficients : Fin 3 → ℚ

def RayProfile.signed (p : RayProfile) : Fin (4+3) → ℚ :=
  Fin.addCases p.weights (fun j => -p.coefficients j)

structure RayTrial where
  center : ℚ
  horizontal : ℚ
  vertical : ℚ

def rayMeasurements {R : Type*} [Field R] (x : Fin 3 → R) (h : R) : Fin (4+3) → R :=
  Fin.addCases (fun i => (signCenters (x 0) (x 1) (x 2) i-h)/2) x

private def horizontalRay {R : Type*} [Zero R] [One R] (main : Fin 3) : Fin 3 → R :=
  ![![0,1,0],![1,0,0],![1,0,0]] main
private def verticalRay {R : Type*} [Zero R] [One R] (main : Fin 3) : Fin 3 → R :=
  ![![0,0,1],![0,0,1],![0,1,0]] main

def RayTrial.midpoints (t : RayTrial) (r : RayRectangle) (main : Fin 3) : Fin (4+3) → ℚ :=
  rayMeasurements (rayPoint main r.horizontal.midpoint r.vertical.midpoint) t.center
def RayTrial.first (t : RayTrial) (main : Fin 3) : Fin (4+3) → ℚ :=
  rayMeasurements (horizontalRay main) t.horizontal
def RayTrial.second (t : RayTrial) (main : Fin 3) : Fin (4+3) → ℚ :=
  rayMeasurements (verticalRay main) t.vertical

def RayTrial.translation (t : RayTrial) (r : RayRectangle) (x y : ℝ) : ℝ :=
  (t.center:ℝ)+(t.horizontal:ℝ)*(x-r.horizontal.midpoint)+
    (t.vertical:ℝ)*(y-r.vertical.midpoint)

private theorem measurements_affine (t : RayTrial) (r : RayRectangle) (main : Fin 3) (x y : ℝ)
    (i : Fin (4+3)) :
    rayMeasurements (rayPoint main x y) (t.translation r x y) i =
      (t.midpoints r main i:ℝ)+(t.first main i:ℝ)*(x-r.horizontal.midpoint)+
        (t.second main i:ℝ)*(y-r.vertical.midpoint) := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [rayMeasurements,RayTrial.midpoints,RayTrial.first,RayTrial.second,
      Fin.addCases_left,RayTrial.translation]
    fin_cases main <;> fin_cases j <;> simp [rayPoint,horizontalRay,verticalRay,signCenters,
      Matrix.cons_val_two,Matrix.cons_val_three] <;> ring
  · simp only [rayMeasurements,RayTrial.midpoints,RayTrial.first,RayTrial.second,
      Fin.addCases_right]
    fin_cases main <;> fin_cases j <;> simp [rayPoint,horizontalRay,verticalRay,
      Matrix.cons_val_two]

structure RayLeaf where
  trial : RayTrial
  powers : Fin (4+3) → PowerRowCertificate

def RayLeaf.Valid (leaf : RayLeaf) (r : RayRectangle) (main : Fin 3) (lo hi : ℚ)
    (profiles : List RayProfile) : Prop :=
  let c := leaf.trial.midpoints r main
  let u := leaf.trial.first main
  let v := leaf.trial.second main
  let rx := r.horizontal.radius
  let ry := r.vertical.radius
  (∀ i,(leaf.powers i).Valid (c i) (affineArgumentInterval (c i) (u i) (v i) rx ry) lo hi) ∧
    profiles.Forall (fun p => affinePowerBound p.signed u v (fun i => (leaf.powers i).center.values)
      (fun i => (leaf.powers i).slopes (affineArgumentInterval (c i) (u i) (v i) rx ry)) rx ry hi≤0)

instance (leaf : RayLeaf) (r : RayRectangle) (main : Fin 3) (lo hi : ℚ)
    (profiles : List RayProfile) : Decidable (leaf.Valid r main lo hi profiles) := by
  unfold RayLeaf.Valid
  infer_instance

def RayLeaf.check (leaf : RayLeaf) (r : RayRectangle) (main : Fin 3) (lo hi : ℚ)
    (profiles : List RayProfile) : Bool :=
  let c := leaf.trial.midpoints r main
  let u := leaf.trial.first main
  let v := leaf.trial.second main
  let rx := r.horizontal.radius
  let ry := r.vertical.radius
  (List.finRange (4+3)).all (fun i =>
    decide ((leaf.powers i).Valid (c i) (affineArgumentInterval (c i) (u i) (v i) rx ry) lo hi)) &&
    profiles.all (fun p => decide (affinePowerBound p.signed u v (fun i => (leaf.powers i).center.values)
      (fun i => (leaf.powers i).slopes (affineArgumentInterval (c i) (u i) (v i) rx ry)) rx ry hi≤0))

private theorem RayLeaf.valid_of_check {leaf : RayLeaf} {r : RayRectangle} {main : Fin 3} {lo hi : ℚ}
    {profiles : List RayProfile} (H : leaf.check r main lo hi profiles=true) :
    leaf.Valid r main lo hi profiles := by
  simp only [RayLeaf.check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at H
  exact ⟨fun i => H.1 i (List.mem_finRange i),List.forall_iff_forall_mem.mpr H.2⟩

private theorem RayLeaf.sound {leaf : RayLeaf} {r : RayRectangle} {main : Fin 3}
    {lo hi : ℚ} {profiles : List RayProfile} {q x y : ℝ}
    (H : leaf.Valid r main lo hi profiles) (hlo : 1<lo) (hl : (lo:ℝ)≤q) (hh : q≤(hi:ℝ))
    (hx : r.horizontal.Contains x) (hy : r.vertical.Contains y) :
    profiles.Forall (fun p => RayBudget q (fun i => (p.weights i:ℝ)) (fun j => (p.coefficients j:ℝ))
      (rayPoint main x y) (leaf.trial.translation r x y)) := by
  rw [List.forall_iff_forall_mem] at ⊢
  intro p hp
  obtain ⟨valid,check⟩ := H
  have bound := (List.forall_iff_forall_mem.mp check) p hp
  have Hr := affinePowerSum_nonpos_of_certificate p.signed (leaf.trial.midpoints r main)
    (leaf.trial.first main) (leaf.trial.second main) leaf.powers hlo hl hh valid bound
    (RatInterval.centered hx) (RatInterval.centered hy)
  unfold affinePowerSum at Hr
  simp_rw [←measurements_affine] at Hr
  rw [Fin.sum_univ_add] at Hr
  simp only [RayProfile.signed,rayMeasurements,Fin.addCases_left,Fin.addCases_right,
    Rat.cast_neg,neg_mul,Finset.sum_neg_distrib] at Hr
  exact le_of_sub_nonpos (by simpa only [sub_eq_add_neg] using Hr)

inductive RayTree where
  | leaf (data : RayLeaf)
  | split (axis : Bool) (lower upper : RayTree)

def RayTree.Valid (r : RayRectangle) (main : Fin 3) (lo hi : ℚ) (profiles : List RayProfile) :
    RayTree → Prop
  | .leaf data => data.Valid r main lo hi profiles
  | .split axis lower upper =>
    lower.Valid (r.half axis false) main lo hi profiles ∧ upper.Valid (r.half axis true) main lo hi profiles

instance RayTree.validDecidable (r : RayRectangle) (main : Fin 3) (lo hi : ℚ)
    (profiles : List RayProfile) (tree : RayTree) :
    Decidable (tree.Valid r main lo hi profiles) :=
  match tree with
  | .leaf data => inferInstanceAs (Decidable (data.Valid r main lo hi profiles))
  | .split axis lower upper =>
    @instDecidableAnd _ _ (RayTree.validDecidable (r.half axis false) main lo hi profiles lower)
      (RayTree.validDecidable (r.half axis true) main lo hi profiles upper)

def RayTree.check (r : RayRectangle) (main : Fin 3) (lo hi : ℚ) (profiles : List RayProfile) :
    RayTree → Bool
  | .leaf data => data.check r main lo hi profiles
  | .split axis lower upper =>
    lower.check (r.half axis false) main lo hi profiles && upper.check (r.half axis true) main lo hi profiles

theorem RayTree.valid_of_check {tree : RayTree} {r : RayRectangle} {main : Fin 3} {lo hi : ℚ}
    {profiles : List RayProfile} (H : tree.check r main lo hi profiles=true) :
    tree.Valid r main lo hi profiles := by
  induction tree generalizing r with
  | leaf data => exact RayLeaf.valid_of_check H
  | split axis lower upper left right =>
    rw [RayTree.check,Bool.and_eq_true] at H
    exact ⟨left H.1,right H.2⟩

theorem RayTree.sound {tree : RayTree} {r : RayRectangle} {main : Fin 3} {lo hi : ℚ}
    {profiles : List RayProfile} {q x y : ℝ} (H : tree.Valid r main lo hi profiles)
    (hlo : 1<lo) (hl : (lo:ℝ)≤q) (hh : q≤(hi:ℝ))
    (hx : r.horizontal.Contains x) (hy : r.vertical.Contains y) :
    ∃ h, profiles.Forall (fun p => RayBudget q (fun i => (p.weights i:ℝ)) (fun j => (p.coefficients j:ℝ))
      (rayPoint main x y) h) := by
  induction tree generalizing r with
  | leaf data => exact ⟨_,RayLeaf.sound H hlo hl hh hx hy⟩
  | split axis lower upper left right =>
    obtain ⟨side,hs,ht⟩ := r.half_covers hx hy axis
    cases side
    · exact left H.1 hs ht
    · exact right H.2 hs ht

theorem RayTree.critical_root {tree : RayTree} {main : Fin 3}
    {profiles : List RayProfile} {x y : ℝ}
    (H : tree.Valid RayRectangle.root main (39624/25000) (396241/250000) profiles)
    (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, profiles.Forall (fun p => RayBudget criticalQ (fun i => (p.weights i:ℝ))
      (fun j => (p.coefficients j:ℝ)) (rayPoint main x y) h) :=
  RayTree.sound H (by norm_num) criticalQ_rational_bounds.1 criticalQ_rational_bounds.2
    (by simpa [RayRectangle.root,RatInterval.Contains] using (abs_le.mp hx))
    (by simpa [RayRectangle.root,RatInterval.Contains] using (abs_le.mp hy))

theorem scalarBudget_of_profile_mix {n : ℕ} {q cap : ℝ} (hq : 0<q)
    (p : Fin n → RayProfile) (μ : Fin n → ℝ) (hμ : ∀ i,0≤μ i)
    (hSum : ∑ i,μ i=1)
    (ha : ∀ i j,0≤(p i).coefficients j)
    (hs : ∀ i,∑ j,((p i).coefficients j:ℝ)≤cap)
    (charts : ∀ (main : Fin 3) (x y : ℝ), |x|≤1 → |y|≤1 →
      ∃ h,(List.ofFn p).Forall (fun profile =>
        RayBudget q (fun i => (profile.weights i:ℝ)) (fun j => (profile.coefficients j:ℝ))
          (rayPoint main x y) h)) :
    ScalarBudget q (fun j => ∑ i,μ i*((p i).weights j:ℝ)) cap := by
  let a := fun (j : Fin 3) => ∑ i,μ i*((p i).coefficients j:ℝ)
  apply scalarBudget_of_charts (a:=a) hq
  · intro j
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hμ i) (by exact_mod_cast ha i j)
  · unfold a
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    calc
      _ ≤ ∑ i,μ i*cap := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hs i) (hμ i)
      _ = cap := by rw [← Finset.sum_mul,hSum,one_mul]
  · intro main x y hx hy
    obtain ⟨h,H⟩ := charts main x y hx hy
    refine ⟨h,?_⟩
    have ht (i : Fin n) := (List.forall_iff_forall_mem.mp H) (p i) (List.mem_ofFn.mpr ⟨i,rfl⟩)
    unfold RayBudget a at *
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm,Finset.sum_comm (f:=fun j i =>
      μ i*((p i).coefficients j:ℝ)*moment q (rayPoint main x y j))]
    simp_rw [mul_assoc,← Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ht i) (hμ i)

end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold

set_option autoImplicit false

structure CubePower (lo hi : ℚ) where
  base : ℚ
  cert : PowerIntervalCertificate
  valid : cert.Valid base lo hi


end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold

set_option autoImplicit false

def logWitnessFor (x : ℚ) : LogWitness :=
  if x.num≤0 then ⟨1,1,0⟩ else
    let a := x.num.natAbs
    let b := x.den
    let k := (a.log2:ℤ)-(b.log2:ℤ)
    let numerator := a <<< (-k).toNat
    let denominator := b <<< k.toNat
    if numerator<denominator then ⟨2*numerator,denominator,k-1⟩
    else ⟨numerator,denominator,k⟩

def packedPowerScale : ℕ := 10^13

def powerIntervalFromScaled (x : ℚ) (data : ℕ × ℕ) : PowerIntervalCertificate :=
  let lower := (data.1:ℚ)/packedPowerScale
  let upper := (data.2:ℚ)/packedPowerScale
  ⟨⟨lower,upper⟩,logWitnessFor x,logWitnessFor lower,logWitnessFor upper⟩


end HlawkaSchatten.Threshold
end

section
open Set

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

theorem signedMoment_sub_bound {q x y : ℝ} (hq : 1<q) (hq' : q≤2) (hxy : x≤y) :
    signedMoment q y-signedMoment q x≤2^(2-q)*(y-x)^(q-1) := by
  have hs : 0≤q-1 := sub_nonneg.mpr hq.le
  have hs' : q-1≤1 := by linarith only [hq']
  have hxyn : 0≤y-x := sub_nonneg.mpr hxy
  have hC : (1:ℝ)≤(2:ℝ)^(2-q) := Real.one_le_rpow (by norm_num) (sub_nonneg.mpr hq')
  have hconst : (y-x)^(q-1)≤(2:ℝ)^(2-q)*(y-x)^(q-1) :=
    le_mul_of_one_le_left (Real.rpow_nonneg hxyn _) hC
  unfold signedMoment
  by_cases hx : 0≤x
  · rw [if_pos hx,if_pos (hx.trans hxy)]
    have H := Real.rpow_add_le_add_rpow hxyn hx hs hs'
    rw [sub_add_cancel] at H
    exact (sub_le_iff_le_add.mpr (by simpa [add_comm] using H)).trans hconst
  by_cases hy : 0≤y
  · rw [if_neg hx,if_pos hy,sub_neg_eq_add]
    have huv : 0≤-x := neg_nonneg.mpr (le_of_not_ge hx)
    have hhalf : (0:ℝ)≤1/2 := by norm_num
    have hJ := (Real.concaveOn_rpow hs hs').2
      (show y∈Ici 0 from hy) (show -x∈Ici 0 from huv)
      hhalf hhalf (by norm_num : (1/2:ℝ)+1/2=1)
    simp only [smul_eq_mul] at hJ
    rw [show (1/2:ℝ)*y+1/2 * -x=(y-x)/2 by ring,
      Real.div_rpow hxyn (by norm_num)] at hJ
    have H : (2:ℝ)/2^(q-1)=2^(2-q) := by
      conv_lhs => lhs; rw [← Real.rpow_one (2:ℝ)]
      rw [← Real.rpow_sub (by norm_num : (0:ℝ)<2)]
      ring
    calc
      _ ≤ 2*((y-x)^(q-1)/2^(q-1)) := by linarith only [hJ]
      _ = _ := by rw [←H]; ring
  · rw [if_neg hx,if_neg hy,sub_neg_eq_add]
    have hyn : 0≤-y := neg_nonneg.mpr (le_of_not_ge hy)
    have H := Real.rpow_add_le_add_rpow hxyn hyn hs hs'
    rw [show y-x+ -y= -x by ring] at H
    exact (by linarith only [H] : -(-y)^(q-1)+(-x)^(q-1)≤(y-x)^(q-1)).trans hconst

/-- Sharp uniform Jensen-gap bound for powers between one and two. -/
theorem moment_jensen_gap {q a b θ : ℝ} (hq : 1<q) (hq' : q≤2)
    (hθ : 0≤θ) (hθ' : θ≤1) (hab : a≤b) :
    θ*moment q a+(1-θ)*moment q b-moment q (θ*a+(1-θ)*b)
      ≤ 4*θ*(1-θ)*moment q ((b-a)/2) := by
  let L := b-a
  let m := θ*a+(1-θ)*b
  let C := θ*(1-θ)*2^(2-q)*L^q
  let f := fun t : ℝ =>
    C*t^q-θ*moment q (m-(1-θ)*L*t)-(1-θ)*moment q (m+θ*L*t)+moment q m
  have hL : 0≤L := sub_nonneg.mpr hab
  have hW : 0≤1-θ := sub_nonneg.mpr hθ'
  have hd (t : ℝ) :
      HasDerivAt f (C*(q*t^(q-1))-θ*(1-θ)*L*q*
        (signedMoment q (m+θ*L*t)-signedMoment q (m-(1-θ)*L*t))) t := by
    have h₁ : HasDerivAt (fun s : ℝ => m-(1-θ)*L*s) (-(1-θ)*L) t := by
      have H := (((hasDerivAt_id t).const_mul ((1-θ)*L)).neg).const_add m
      simpa only [id_eq,Pi.neg_apply,mul_one,sub_eq_add_neg,neg_mul] using H
    have h₂ : HasDerivAt (fun s : ℝ => m+θ*L*s) (θ*L) t := by
      simpa only [id_eq,one_mul,mul_one,add_comm] using
        (((hasDerivAt_id t).const_mul (θ*L)).add_const m)
    have hR := (Real.hasDerivAt_rpow_const (x:=t) (p:=q) (Or.inr hq.le)).const_mul C
    have hA := ((hasDerivAt_moment hq _).comp t h₁).const_mul θ
    have hB := ((hasDerivAt_moment hq _).comp t h₂).const_mul (1-θ)
    convert ((hR.sub hA).sub hB).add_const (moment q m) using 1 <;>
      first | rfl | ring
  have hmono : MonotoneOn f (Icc (0:ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have ht' : 0≤t := (interior_subset ht : t∈Icc (0:ℝ) 1).1
    have E : (m+θ*L*t)-(m-(1-θ)*L*t)=L*t := by ring
    have horder := sub_nonneg.mp (E.symm ▸ mul_nonneg hL ht')
    have H := signedMoment_sub_bound hq hq' horder
    rw [E,Real.mul_rpow hL ht'] at H
    have hfactor : 0≤θ*(1-θ)*L*q :=
      mul_nonneg (mul_nonneg (mul_nonneg hθ hW) hL) (by linarith only [hq])
    have hPow : L*L^(q-1)=L^q := by
      by_cases hz : L=0
      · simp [hz,Real.zero_rpow (by linarith only [hq] : q≠0)]
      · rw [mul_comm,← Real.rpow_add_one hz]
        congr 1
        ring
    rw [(hd t).deriv]
    refine sub_nonneg.mpr ((mul_le_mul_of_nonneg_left H hfactor).trans_eq ?_)
    dsimp [C]
    calc
      _ = θ*(1-θ)*2^(2-q)*q*(L*L^(q-1))*t^(q-1) := by ring
      _ = _ := by rw [hPow]; ring
  have H := hmono (show (0:ℝ)∈Icc 0 1 by norm_num)
    (show (1:ℝ)∈Icc 0 1 by norm_num) zero_le_one
  have h0 : f 0=0 := by
    simp [f,Real.zero_rpow (by linarith only [hq] : q≠0)]
    ring
  have ha : m-(1-θ)*L=a := by dsimp [m,L]; ring
  have hb : m+θ*L=b := by dsimp [m,L]; ring
  have HC : C=4*θ*(1-θ)*moment q (L/2) := by
    dsimp only [C]
    rw [moment,abs_of_nonneg (div_nonneg hL (by norm_num)),Real.div_rpow hL (by norm_num),
      Real.rpow_sub (by norm_num : (0:ℝ)<2),show (2:ℝ)^(2:ℝ)=4 by norm_num]
    ring
  rw [h0] at H
  simp only [f,Real.one_rpow,mul_one,ha,hb] at H
  rw [← show L=b-a from rfl,←HC]
  linarith only [H]


end HlawkaSchatten.Threshold
end

section
open Set

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

theorem signedMoment_sub_lower {q B x y : ℝ} (hq : 1<q) (hq₂ : q≤2)
    (hB : 0<B) (hx : -B≤x) (hy : y≤B) (hxy : x≤y) :
    (q-1)*B^(q-2)*(y-x)≤signedMoment q y-signedMoment q x := by
  let C := (q-1)*B^(q-2)
  have hpositive {s t : ℝ} (hs : 0≤s) (ht : t≤B) (hst : s≤t) :
      C*(t-s)≤t^(q-1)-s^(q-1) := by
    have mono : MonotoneOn (fun z : ℝ => z^(q-1)-C*z) (Icc 0 B) := by
      have hD (z : ℝ) (hz : 0<z) :
          HasDerivAt (fun z : ℝ => z^(q-1)-C*z) ((q-1)*z^(q-2)-C) z := by
        have H := (Real.hasDerivAt_rpow_const (p:=q-1) (Or.inl hz.ne')).sub
          ((hasDerivAt_id z).const_mul C)
        convert H using 1 <;> first | rfl |
          simp [Pi.sub_apply,id_eq,show q-1-1=q-2 by ring]
      refine monotoneOn_of_deriv_nonneg (f:=fun z : ℝ => z^(q-1)-C*z)
        (convex_Icc _ _) ?_ ?_ ?_
      · exact ((Real.continuous_rpow_const (sub_nonneg.mpr hq.le)).sub
          (continuous_const.mul continuous_id)).continuousOn
      · intro z hz
        rw [interior_Icc] at hz
        exact (hD z hz.1).differentiableAt.differentiableWithinAt
      · intro z hz
        rw [interior_Icc] at hz
        rw [(hD z hz.1).deriv]
        exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hz.1 hz.2.le (sub_nonpos.mpr hq₂))
          (sub_nonneg.mpr hq.le))
    have H := mono ⟨hs,hst.trans ht⟩ ⟨hs.trans hst,ht⟩ hst
    change s^(q-1)-C*s≤t^(q-1)-C*t at H
    linarith only [H]
  unfold signedMoment
  by_cases hx₀ : 0≤x
  · rw [if_pos hx₀,if_pos (hx₀.trans hxy)]
    exact hpositive hx₀ hy hxy
  · by_cases hy₀ : 0≤y
    · rw [if_neg hx₀,if_pos hy₀,sub_neg_eq_add]
      have H := hpositive (s:=0) le_rfl hy hy₀
      have G := hpositive (s:=0) le_rfl (neg_le.mp hx) (neg_nonneg.mpr (le_of_not_ge hx₀))
      rw [Real.zero_rpow (sub_ne_zero.mpr hq.ne')] at H G
      linarith only [H,G]
    · rw [if_neg hx₀,if_neg hy₀,sub_neg_eq_add]
      have H := hpositive (neg_nonneg.mpr (le_of_not_ge hy₀)) (neg_le.mp hx) (neg_le_neg hxy)
      linarith only [H]

/-- The sum of two power moments gains the quadratic Jensen gap on a bounded interval. -/
theorem moment_jensen_gap_lower {q B a b θ : ℝ} (hq : 1<q) (hq₂ : q≤2)
    (hB : 0<B) (ha : |a|≤B) (hb : |b|≤B) (hθ : 0≤θ) (hθ₁ : θ≤1) :
    q*(q-1)/2*B^(q-2)*θ*(1-θ)*(b-a)^2≤
      θ*moment q a+(1-θ)*moment q b-moment q (θ*a+(1-θ)*b) := by
  let C := q*(q-1)/2*B^(q-2)
  let f := fun x : ℝ => moment q x-C*x^2
  have hd (x : ℝ) : HasDerivAt f (q*signedMoment q x-(2*C)*x) x := by
    have H := (hasDerivAt_moment hq x).sub (((hasDerivAt_id x).pow 2).const_mul C)
    convert H using 1 <;> first | rfl | simp only [id_eq] <;> ring
  have H : MonotoneOn (deriv f) (interior (Icc (-B) B)) := by
    intro x hx y hy hxy
    rw [(hd x).deriv,(hd y).deriv]
    have H := signedMoment_sub_lower hq hq₂ hB (interior_subset hx).1 (interior_subset hy).2 hxy
    have H' := mul_le_mul_of_nonneg_left H (zero_lt_one.trans hq).le
    dsimp only [C]
    linarith only [H']
  have HF := H.convexOn_of_deriv (convex_Icc (-B) B)
    (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
  have HH := HF.2 (abs_le.mp ha) (abs_le.mp hb) hθ (sub_nonneg.mpr hθ₁)
    (by ring : θ+(1-θ)=1)
  simp only [smul_eq_mul,f] at HH
  have E : θ*(C*a^2)+(1-θ)*(C*b^2)-C*(θ*a+(1-θ)*b)^2=C*θ*(1-θ)*(b-a)^2 := by ring
  change C*θ*(1-θ)*(b-a)^2≤_
  linarith only [HH,E]

theorem rpow_sub_upper {q B x y : ℝ} (hq : 1<q) (hq₂ : q≤2)
    (hB : 0<B) (hx : B≤x) (hxy : x≤y) :
    y^(q-1)-x^(q-1)≤(q-1)*B^(q-2)*(y-x) := by
  let C := (q-1)*B^(q-2)
  let f := fun x : ℝ => C*x-x^(q-1)
  have hd {z : ℝ} (hz : 0<z) : HasDerivAt f (C-(q-1)*z^(q-2)) z := by
    have H := ((hasDerivAt_id z).const_mul C).sub
      (Real.hasDerivAt_rpow_const (p:=q-1) (Or.inl hz.ne'))
    convert H using 1 <;> first | rfl |
      simp [Pi.sub_apply,id_eq,show q-1-1=q-2 by ring]
  have hm : MonotoneOn f (Ici B) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici B)
      (fun x h => (hd (hB.trans_le h)).continuousAt.continuousWithinAt)
      (fun x h => (hd (hB.trans_le (interior_subset h))).differentiableAt.differentiableWithinAt) ?_
    intro z hz
    have hz' : B≤z := interior_subset hz
    rw [(hd (hB.trans_le hz')).deriv]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hB hz' (sub_nonpos.mpr hq₂)) (sub_nonneg.mpr hq.le))
  have H := hm hx (hx.trans hxy) hxy
  change C*x-x^(q-1)≤C*y-y^(q-1) at H
  linarith only [H]

private theorem moment_jensen_gap_upper_of_positive {q B a b θ : ℝ}
    (hq : 1<q) (hq₂ : q≤2) (hB : 0<B) (ha : B≤a) (hb : B≤b)
    (hθ : 0≤θ) (hθ₁ : θ≤1) :
    θ*moment q a+(1-θ)*moment q b-moment q (θ*a+(1-θ)*b)≤
      q*(q-1)/2*B^(q-2)*θ*(1-θ)*(b-a)^2 := by
  let C := q*(q-1)/2*B^(q-2)
  let f := fun x : ℝ => C*x^2-moment q x
  have hd (x : ℝ) : HasDerivAt f ((2*C)*x-q*signedMoment q x) x := by
    have H := (((hasDerivAt_id x).pow 2).const_mul C).sub (hasDerivAt_moment hq x)
    convert H using 1 <;> first | rfl | simp only [id_eq] <;> ring
  have H : MonotoneOn (deriv f) (interior (Ici B)) := by
    intro x hx y hy hxy
    have h₀ : B≤x := interior_subset hx
    have h₁ : B≤y := interior_subset hy
    simp only [(hd x).deriv,(hd y).deriv,signedMoment,if_pos (hB.le.trans h₀),if_pos (hB.le.trans h₁)]
    have H := mul_le_mul_of_nonneg_left (rpow_sub_upper hq hq₂ hB h₀ hxy) (zero_lt_one.trans hq).le
    dsimp only [C]
    linarith only [H]
  have HF := H.convexOn_of_deriv (convex_Ici B)
    (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
  have HH := HF.2 ha hb hθ (sub_nonneg.mpr hθ₁) (by ring : θ+(1-θ)=1)
  simp only [smul_eq_mul,f] at HH
  have E : θ*(C*a^2)+(1-θ)*(C*b^2)-C*(θ*a+(1-θ)*b)^2=C*θ*(1-θ)*(b-a)^2 := by ring
  change _≤C*θ*(1-θ)*(b-a)^2
  linarith only [HH,E]

theorem moment_jensen_gap_upper_of_separation {q B a b θ : ℝ}
    (hq : 1<q) (hq₂ : q≤2) (hB : 0<B)
    (hs : (B≤a ∧ B≤b) ∨ (a≤ -B ∧ b≤ -B))
    (hθ : 0≤θ) (hθ₁ : θ≤1) :
    θ*moment q a+(1-θ)*moment q b-moment q (θ*a+(1-θ)*b)≤
      q*(q-1)/2*B^(q-2)*θ*(1-θ)*(b-a)^2 := by
  rcases hs with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact moment_jensen_gap_upper_of_positive hq hq₂ hB ha hb hθ hθ₁
  · have H := moment_jensen_gap_upper_of_positive hq hq₂ hB (le_neg.mp ha) (le_neg.mp hb) hθ hθ₁
    have E : θ* -a+(1-θ)* -b= -(θ*a+(1-θ)*b) := by ring
    have G : (-b - -a)^2=(b-a)^2 := by ring
    simpa only [E,G,moment,abs_neg] using H


end HlawkaSchatten.Threshold
end

section
open Set
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

def MomentGapBound (q a b bound : ℝ) : Prop :=
  ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
    θ * moment q a + (1 - θ) * moment q b - moment q (θ*a + (1-θ)*b) ≤ bound

theorem momentGapBound_uniform {q a b bound : ℝ}
    (hq : 1 < q) (hq₂ : q ≤ 2) (hab : a ≤ b)
    (hbound : moment q ((b-a)/2) ≤ bound) : MomentGapBound q a b bound := by
  intro θ hθ hθ₁
  apply (moment_jensen_gap hq hq₂ hθ hθ₁ hab).trans
  exact (mul_le_of_le_one_left (Real.rpow_nonneg (abs_nonneg _) _) (by nlinarith [sq_nonneg (2*θ-1)])).trans hbound

theorem momentGapBound_separated {q B a b bound : ℝ}
    (hq : 1 < q) (hq₂ : q ≤ 2) (hB : 0 < B)
    (hs : (B ≤ a ∧ B ≤ b) ∨ (a ≤ -B ∧ b ≤ -B))
    (hbound : q*(q-1)/8 * B^(q-2) * (b-a)^2 ≤ bound) : MomentGapBound q a b bound := by
  intro θ hθ hθ₁
  apply (moment_jensen_gap_upper_of_separation hq hq₂ hB hs hθ hθ₁).trans
  have hK : 0 ≤ q*(q-1)/2 * B^(q-2) * (b-a)^2 := by positivity
  have hθb : θ*(1-θ) ≤ 1/4 := by nlinarith [sq_nonneg (2*θ-1)]
  calc
    _ = (q*(q-1)/2 * B^(q-2) * (b-a)^2) * (θ*(1-θ)) := by ring
    _ ≤ (q*(q-1)/2 * B^(q-2) * (b-a)^2) * (1/4) := mul_le_mul_of_nonneg_left hθb hK
    _ = q*(q-1)/8 * B^(q-2) * (b-a)^2 := by ring
    _ ≤ bound := hbound

private theorem on_segment {a b x : ℝ} (ha : a ≤ x) (hb : x ≤ b) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ x = θ*a + (1-θ)*b := by
  by_cases he : a = b
  · have hx := le_antisymm (he ▸ ha) hb
    exact ⟨0, le_rfl, zero_le_one, by simp [← hx]⟩
  have hd : 0 < b-a := sub_pos.mpr (lt_of_le_of_ne (ha.trans hb) he)
  refine ⟨(b-x)/(b-a), div_nonneg (sub_nonneg.mpr hb) hd.le, (div_le_one hd).mpr ?_, ?_⟩
  · linarith
  · field_simp [hd.ne']
    ring

theorem affineMomentResidual_segment {n : ℕ} {q a b x ax c error : ℝ}
    (w offset slope : Fin n → ℝ) (hq : 1 ≤ q) (hw : ∀ i, 0 ≤ w i) (hax : 0 ≤ ax)
    (hgap : MomentGapBound q a b error) (ha : a ≤ x) (hb : x ≤ b) :
    let R := fun y => (∑ i, w i * moment q (offset i + slope i * y)) - (c + ax * moment q y)
    R x ≤ max (R a) (R b) + ax * error := by
  obtain ⟨θ,hθ,hθ₁,hx⟩ := on_segment ha hb
  have ht : 0 ≤ 1-θ := sub_nonneg.mpr hθ₁
  have hj := mul_le_mul_of_nonneg_left (hgap θ hθ hθ₁) hax
  rw [← hx] at hj
  have hsum : ∑ i, w i * moment q (offset i + slope i * x) ≤
      θ*(∑ i, w i * moment q (offset i + slope i * a)) +
      (1-θ)*(∑ i, w i * moment q (offset i + slope i * b)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have H := (moment_convex hq).2 (mem_univ (offset i + slope i*a))
      (mem_univ (offset i + slope i*b)) hθ ht (by ring : θ+(1-θ)=1)
    simp only [smul_eq_mul] at H
    have he : offset i + slope i*x = θ*(offset i+slope i*a) + (1-θ)*(offset i+slope i*b) := by
      rw [hx]
      ring
    rw [← he] at H
    simpa only [mul_add, mul_left_comm (w i)] using mul_le_mul_of_nonneg_left H (hw i)
  dsimp only
  let A := (∑ i, w i * moment q (offset i + slope i * a)) - (c + ax * moment q a)
  let B := (∑ i, w i * moment q (offset i + slope i * b)) - (c + ax * moment q b)
  have hmax := add_le_add (mul_le_mul_of_nonneg_left (le_max_left A B) hθ)
    (mul_le_mul_of_nonneg_left (le_max_right A B) ht)
  change _ ≤ max A B + _
  dsimp only [A, B] at hmax
  linarith only [hmax, hsum, hj]

theorem affineMomentResidual_rectangle {n : ℕ} {q a b c d x y k ax ay ex ey cap : ℝ}
    (w offset sx sy : Fin n → ℝ) (hq : 1 ≤ q) (hw : ∀ i, 0 ≤ w i)
    (hax : 0 ≤ ax) (hay : 0 ≤ ay)
    (hgx : MomentGapBound q a b ex) (hgy : MomentGapBound q c d ey)
    (ha : a ≤ x) (hb : x ≤ b) (hc : c ≤ y) (hd : y ≤ d) :
    let R := fun u v => (∑ i, w i * moment q (offset i + sx i*u + sy i*v)) -
      (k + ax * moment q u + ay * moment q v)
    R a c ≤ cap → R a d ≤ cap → R b c ≤ cap → R b d ≤ cap →
    R x y ≤ cap + ax * ex + ay * ey := by
  dsimp only
  intro hAC hAD hBC hBD
  have hY (u : ℝ) := affineMomentResidual_segment w (fun i => offset i + sx i*u) sy
    hq hw hay (c:=k+ax*moment q u) hgy hc hd
  have hA := (hY a).trans (add_le_add (max_le hAC hAD) (le_refl (ay*ey)))
  have hB := (hY b).trans (add_le_add (max_le hBC hBD) (le_refl (ay*ey)))
  have hX := affineMomentResidual_segment w (fun i => offset i + sy i*y) sx
    hq hw hax (c:=k+ay*moment q y) hgx ha hb
  dsimp only at hX
  have h (u : ℝ) : (∑ i, w i * moment q (offset i + sy i*y + sx i*u)) -
      (k+ay*moment q y+ax*moment q u) =
      (∑ i, w i * moment q (offset i + sx i*u + sy i*y)) -
      (k+ax*moment q u+ay*moment q y) := by simp only [add_right_comm]
  rw [h x, h a, h b] at hX
  exact hX.trans ((add_le_add (max_le hA hB) (le_refl (ax*ex))).trans_eq (by ring))


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

structure CornerChart where
  offsets : Fin 4 → ℚ
  horizontal : Fin 4 → ℚ
  vertical : Fin 4 → ℚ

structure CornerProfile where
  weight : Fin 4 → ℚ
  constant : ℚ
  horizontal : ℚ
  vertical : ℚ

def CornerProfile.Nonneg (p : CornerProfile) : Prop :=
  (∀ i, 0 ≤ p.weight i) ∧ 0 ≤ p.horizontal ∧ 0 ≤ p.vertical

instance (p : CornerProfile) : Decidable p.Nonneg := by
  unfold CornerProfile.Nonneg
  infer_instance

noncomputable def CornerChart.residual (form : CornerChart) (p : CornerProfile) (q x y : ℝ) : ℝ :=
  (∑ i, (p.weight i:ℝ) * moment q ((form.offsets i:ℝ) + (form.horizontal i:ℝ)*x +
    (form.vertical i:ℝ)*y)) - ((p.constant:ℝ) + (p.horizontal:ℝ)*moment q x + (p.vertical:ℝ)*moment q y)

structure CornerPoint (lo hi : ℚ) where
  first : CubePower lo hi
  second : CubePower lo hi
  shifted : Fin 4 → CubePower lo hi

def CornerPoint.Matches {lo hi : ℚ} (point : CornerPoint lo hi) (form : CornerChart) (a b : ℚ) : Prop :=
  |a| = point.first.base ∧ |b| = point.second.base ∧
    ∀ i, |form.offsets i + form.horizontal i*a + form.vertical i*b| = (point.shifted i).base

instance {lo hi : ℚ} (point : CornerPoint lo hi) (form : CornerChart) (a b : ℚ) :
    Decidable (point.Matches form a b) := by
  unfold CornerPoint.Matches
  infer_instance

def CornerPoint.upper {lo hi : ℚ} (point : CornerPoint lo hi) (p : CornerProfile) : ℚ :=
  (∑ i, p.weight i * (point.shifted i).cert.values.hi) -
    (p.constant + p.horizontal * point.first.cert.values.lo + p.vertical * point.second.cert.values.lo)

theorem CubePower.contains_moment {lo hi t : ℚ} (p : CubePower lo hi) (hmatch : |t|=p.base)
    (hlo : 0 < lo) {q : ℝ} (hl : (lo:ℝ) ≤ q) (hh : q ≤ (hi:ℝ)) :
    p.cert.values.Contains (moment q (t:ℝ)) := by
  have h := PowerIntervalCertificate.sound p.valid hlo hl hh
  rwa [← hmatch, Rat.cast_abs] at h

theorem CubePower.upper_rpow {lo hi t : ℚ} (p : CubePower lo hi) (hmatch : t=p.base)
    (hlo : 0 < lo) {q : ℝ} (hl : (lo:ℝ) ≤ q) (hh : q ≤ (hi:ℝ)) :
    (t:ℝ)^q ≤ (p.cert.values.hi:ℝ) := by
  rw [hmatch]
  exact (PowerIntervalCertificate.sound p.valid hlo hl hh).2

theorem CornerPoint.sound {lo hi a b : ℚ} (point : CornerPoint lo hi) (form : CornerChart)
    (p : CornerProfile) (hmatch : point.Matches form a b) (hp : p.Nonneg)
    (hlo : 0 < lo) {q : ℝ} (hl : (lo:ℝ) ≤ q) (hh : q ≤ (hi:ℝ)) :
    form.residual p q (a:ℝ) (b:ℝ) ≤ (point.upper p:ℝ) := by
  have hex := (point.first.contains_moment hmatch.1 hlo hl hh).1
  have hey := (point.second.contains_moment hmatch.2.1 hlo hl hh).1
  have hsum : ∑ i, (p.weight i:ℝ) * moment q ((form.offsets i:ℝ) + (form.horizontal i:ℝ)*a +
      (form.vertical i:ℝ)*b) ≤ ∑ i, (p.weight i:ℝ) * ((point.shifted i).cert.values.hi:ℝ) := by
    apply Finset.sum_le_sum
    intro i _
    have h := ((point.shifted i).contains_moment (hmatch.2.2 i) hlo hl hh).2
    push_cast at h
    exact mul_le_mul_of_nonneg_left h (by exact_mod_cast hp.1 i)
  unfold CornerChart.residual CornerPoint.upper
  push_cast
  refine sub_le_sub hsum (add_le_add (add_le_add (le_refl _) ?_) ?_)
  · exact mul_le_mul_of_nonneg_left hex (by exact_mod_cast hp.2.1)
  · exact mul_le_mul_of_nonneg_left hey (by exact_mod_cast hp.2.2)

theorem momentGapBound_rational_uniform {lo hi a b : ℚ} {q : ℝ}
    (pow : CubePower lo hi) (ha : a ≤ b) (hm : |(b-a)/2| = pow.base)
    (hlo : 0 < lo) (hl : (lo:ℝ) ≤ q) (hh : q ≤ (hi:ℝ))
    (hq : 1 < q) (hq₂ : q ≤ 2) : MomentGapBound q (a:ℝ) (b:ℝ) pow.cert.values.hi := by
  apply momentGapBound_uniform hq hq₂ (by exact_mod_cast ha)
  have h := (pow.contains_moment hm hlo hl hh).2
  push_cast at h
  exact h

def cornerSeparatedError (hi a b powerCap : ℚ) : ℚ := hi*(hi-1)/8 * powerCap * (b-a)^2

theorem momentGapBound_rational_separated {lo hi a b B : ℚ} {q : ℝ}
    (pow : CubePower (2-hi) (2-lo)) (hB : 0 < B) (hm : 1/B=pow.base)
    (hSep : (B≤a ∧ B≤b) ∨ (a≤ -B ∧ b≤ -B)) (hhi : hi<2)
    (hl : (lo:ℝ) ≤ q) (hh : q ≤ (hi:ℝ)) (hq : 1 < q) (hq₂ : q ≤ 2) :
    MomentGapBound q (a:ℝ) (b:ℝ) (cornerSeparatedError hi a b pow.cert.values.hi:ℝ) := by
  have hB' : 0 < (B:ℝ) := by exact_mod_cast hB
  have hs : ((B:ℝ)≤a ∧ (B:ℝ)≤b) ∨ ((a:ℝ)≤ -(B:ℝ) ∧ (b:ℝ)≤ -(B:ℝ)) := by
    rcases hSep with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · exact Or.inl ⟨by exact_mod_cast hx,by exact_mod_cast hy⟩
    · exact Or.inr ⟨by exact_mod_cast hx,by exact_mod_cast hy⟩
  have hp := pow.upper_rpow hm (sub_pos.mpr hhi) (q:=2-q) (by push_cast; linarith) (by push_cast; linarith)
  push_cast at hp
  rw [one_div, Real.inv_rpow hB'.le, ← Real.rpow_neg hB'.le, neg_sub] at hp
  apply momentGapBound_separated hq hq₂ hB' hs
  unfold cornerSeparatedError
  push_cast
  have hq0 : 0 ≤ q := (zero_lt_one.trans hq).le
  have hhi₁ : (1:ℝ) < hi := hq.trans_le hh
  have hhi₀ : (0:ℝ) < hi := zero_lt_one.trans hhi₁
  gcongr

def CornerCheck (form : CornerChart) (profiles : List CornerProfile) (q : ℝ) (rect : RayRectangle) : Prop :=
  ∀ x y : ℝ, rect.horizontal.Contains x → rect.vertical.Contains y →
    profiles.Forall (fun p => form.residual p q x y ≤ 0)

def CornerCellMargin {lo hi : ℚ} (p00 p01 p10 p11 : CornerPoint lo hi) (p : CornerProfile)
    (ex ey : ℚ) : ℚ :=
  max (max (p00.upper p) (p01.upper p)) (max (p10.upper p) (p11.upper p)) +
    p.horizontal * ex + p.vertical * ey

theorem cornerCheck_leaf {lo hi : ℚ} {q : ℝ} {form : CornerChart} {profiles : List CornerProfile}
    (rect : RayRectangle) (hlo : 0 < lo) (hl : (lo:ℝ) ≤ q) (hh : q ≤ (hi:ℝ)) (hq : 1 ≤ q)
    (p00 p01 p10 p11 : CornerPoint lo hi)
    (m00 : p00.Matches form rect.horizontal.lo rect.vertical.lo)
    (m01 : p01.Matches form rect.horizontal.lo rect.vertical.hi)
    (m10 : p10.Matches form rect.horizontal.hi rect.vertical.lo)
    (m11 : p11.Matches form rect.horizontal.hi rect.vertical.hi)
    {ex ey : ℚ} (hgx : MomentGapBound q rect.horizontal.lo rect.horizontal.hi ex)
    (hgy : MomentGapBound q rect.vertical.lo rect.vertical.hi ey)
    (hp : profiles.Forall (fun p => p.Nonneg))
    (hm : profiles.Forall (fun p => CornerCellMargin p00 p01 p10 p11 p ex ey ≤ 0)) :
    CornerCheck form profiles q rect := by
  intro x y hx hy
  apply List.forall_iff_forall_mem.mpr
  intro p hmem
  have hn := List.forall_iff_forall_mem.mp hp p hmem
  have b00 := p00.sound form p m00 hn hlo hl hh
  have b01 := p01.sound form p m01 hn hlo hl hh
  have b10 := p10.sound form p m10 hn hlo hl hh
  have b11 := p11.sound form p m11 hn hlo hl hh
  let cap := max (max (p00.upper p:ℝ) (p01.upper p:ℝ)) (max (p10.upper p:ℝ) (p11.upper p:ℝ))
  have margin : (CornerCellMargin p00 p01 p10 p11 p ex ey:ℝ) ≤ 0 := by
    exact_mod_cast List.forall_iff_forall_mem.mp hm p hmem
  unfold CornerCellMargin at margin
  push_cast at margin
  have hc := affineMomentResidual_rectangle (fun i => (p.weight i:ℝ)) (fun i => (form.offsets i:ℝ))
    (fun i => (form.horizontal i:ℝ)) (fun i => (form.vertical i:ℝ)) hq
    (fun i => by exact_mod_cast hn.1 i) (by exact_mod_cast hn.2.1) (by exact_mod_cast hn.2.2)
    hgx hgy hx.1 hx.2 hy.1 hy.2 (k:=(p.constant:ℝ))
    (b00.trans ((le_max_left _ _).trans (le_max_left _ _) : _ ≤ cap))
    (b01.trans ((le_max_right _ _).trans (le_max_left _ _) : _ ≤ cap))
    (b10.trans ((le_max_left _ _).trans (le_max_right _ _) : _ ≤ cap))
    (b11.trans ((le_max_right _ _).trans (le_max_right _ _) : _ ≤ cap))
  exact hc.trans margin

theorem cornerCheck_split {form : CornerChart} {profiles : List CornerProfile} {q : ℝ}
    (rect : RayRectangle) (axis : Bool)
    (h0 : CornerCheck form profiles q (rect.half axis false))
    (h1 : CornerCheck form profiles q (rect.half axis true)) : CornerCheck form profiles q rect := by
  intro x y hx hy
  obtain ⟨side,hx',hy'⟩ := RayRectangle.half_covers hx hy axis
  cases side
  · exact h0 x y hx' hy'
  · exact h1 x y hx' hy'

theorem momentGapBound_cast_interval {q : ℝ} {bound a b : ℚ} {r : RatInterval}
    (hlo : r.lo=a) (hhi : r.hi=b) (h : MomentGapBound q (a:ℝ) (b:ℝ) bound) :
    MomentGapBound q (r.lo:ℝ) (r.hi:ℝ) bound := by
  rwa [hlo,hhi]

def chartHorizontal (main : Fin 3) : Fin 3 := ![1,0,0] main
def chartVertical (main : Fin 3) : Fin 3 := ![2,2,1] main

def cornerChartOf (main : Fin 3) (shift : Fin 3 → ℚ) : CornerChart :=
  let signs : Fin 4 → Fin 3 → ℚ := ![![1,1,1],![1,-1,-1],![-1,1,-1],![-1,-1,1]]
  let entry k i := (signs i k - shift k)/2
  ⟨entry main, entry (chartHorizontal main), entry (chartVertical main)⟩

def cornerProfileOf (main : Fin 3) (w : Fin 4 → ℚ) (a : Fin 3 → ℚ) : CornerProfile :=
  ⟨w,a main,a (chartHorizontal main),a (chartVertical main)⟩

noncomputable def cornerShift (main : Fin 3) (shift : Fin 3 → ℚ) (x y : ℝ) : ℝ :=
  (shift main:ℝ)+(shift (chartHorizontal main):ℝ)*x+(shift (chartVertical main):ℝ)*y

theorem rayBudget_of_corner {main : Fin 3} {shift : Fin 3 → ℚ} {w : Fin 4 → ℚ} {a : Fin 3 → ℚ}
    {q x y : ℝ} (h : (cornerChartOf main shift).residual (cornerProfileOf main w a) q x y ≤ 0) :
    RayBudget q (fun i => (w i:ℝ)) (fun j => (a j:ℝ)) (rayPoint main x y) (cornerShift main shift x y) := by
  have hx (i : Fin 4) :
      ((cornerChartOf main shift).offsets i:ℝ) + ((cornerChartOf main shift).horizontal i:ℝ)*x +
        ((cornerChartOf main shift).vertical i:ℝ)*y =
      (signCenters (rayPoint main x y 0) (rayPoint main x y 1) (rayPoint main x y 2) i -
        cornerShift main shift x y)/2 := by
    fin_cases main <;> fin_cases i <;> simp [cornerChartOf, cornerShift, chartHorizontal, chartVertical,
      signCenters, rayPoint, Matrix.cons_val_two, Matrix.cons_val_three] <;> ring
  have hy : (a main:ℝ)+(a (chartHorizontal main):ℝ)*moment q x+(a (chartVertical main):ℝ)*moment q y =
      ∑ j, (a j:ℝ)*moment q (rayPoint main x y j) := by
    fin_cases main <;> simp [Fin.sum_univ_succ, chartHorizontal, chartVertical, rayPoint, moment,
      Matrix.cons_val_two, Matrix.cons_val_three] <;> ring
  unfold CornerChart.residual at h
  simp_rw [hx] at h
  have H := sub_nonpos.mp h
  change _ ≤ (a main:ℝ)+(a (chartHorizontal main):ℝ)*moment q x+(a (chartVertical main):ℝ)*moment q y at H
  rwa [hy] at H


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

def blendCap (a b c : ℚ) : ℚ :=
  if c ≤ |a-b| then max a b else b+(a-b+c)^2/(4*c)

private theorem blend_le_max {a b c θ : ℝ} (hc : c ≤ |a-b|)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    θ*a+(1-θ)*b+c*θ*(1-θ) ≤ max a b := by
  have hθc := sub_nonneg.mpr hθ'
  rcases le_total b a with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hc
    rw [max_eq_left h]
    have h₀ := (mul_le_mul_of_nonneg_right hc hθ).trans
      (mul_le_of_le_one_right (sub_nonneg.mpr h) hθ')
    have h₁ := mul_nonpos_of_nonneg_of_nonpos hθc (sub_nonpos.mpr h₀)
    nlinarith only [h₁]
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hc
    rw [max_eq_right h]
    have hab : 0 ≤ -(a-b) := neg_nonneg.mpr (sub_nonpos.mpr h)
    have h₀ := (mul_le_mul_of_nonneg_right hc hθc).trans
      (mul_le_of_le_one_right hab (by linarith only [hθ]))
    have h₁ := mul_nonpos_of_nonneg_of_nonpos hθ (sub_nonpos.mpr h₀)
    nlinarith only [h₁]

theorem blendCap_sound (a b c : ℚ) {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    θ*(a:ℝ)+(1-θ)*(b:ℝ)+(c:ℝ)*θ*(1-θ) ≤ (blendCap a b c:ℝ) := by
  unfold blendCap
  split
  · rename_i h
    push_cast
    exact blend_le_max (by exact_mod_cast h) hθ hθ'
  · rename_i h
    push_cast
    have hc : |(a:ℝ)-(b:ℝ)| < (c:ℝ) := by exact_mod_cast lt_of_not_ge h
    have hC : 0 < 4*(c:ℝ) := mul_pos (by norm_num) ((abs_nonneg _).trans_lt hc)
    rw [← sub_le_iff_le_add']
    apply (le_div_iff₀ hC).2
    nlinarith only [sq_nonneg (2*(c:ℝ)*θ-((a:ℝ)-(b:ℝ)+(c:ℝ)))]

theorem exists_blend {a b x : ℝ} (ha : a ≤ x) (hb : x ≤ b) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ x = θ*a + (1-θ)*b := by
  by_cases he : a = b
  · have hx := le_antisymm (he ▸ ha) hb
    exact ⟨0, le_rfl, zero_le_one, by simp [← hx]⟩
  have hd : 0 < b-a := sub_pos.mpr (lt_of_le_of_ne (ha.trans hb) he)
  refine ⟨(b-x)/(b-a), div_nonneg (sub_nonneg.mpr hb) hd.le, (div_le_one hd).mpr ?_, ?_⟩
  · linarith
  · field_simp [hd.ne']
    ring

def MomentBlendGap (q a b cap : ℝ) : Prop :=
  ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
    θ*moment q a+(1-θ)*moment q b-moment q (θ*a+(1-θ)*b) ≤ cap*θ*(1-θ)

theorem momentBlendGap_uniform {q a b cap : ℝ} (hq : 1 < q) (hq₂ : q ≤ 2)
    (hab : a ≤ b) (hcap : 4*moment q ((b-a)/2) ≤ cap) : MomentBlendGap q a b cap := by
  intro θ hθ hθ'
  have H := moment_jensen_gap hq hq₂ hθ hθ' hab
  nlinarith only [H, mul_le_mul_of_nonneg_right hcap (mul_nonneg hθ (sub_nonneg.mpr hθ'))]

theorem momentBlendGap_separated {q a b B cap : ℝ} (hq : 1 < q) (hq₂ : q ≤ 2)
    (hB : 0 < B) (hs : (B ≤ a ∧ B ≤ b) ∨ (a ≤ -B ∧ b ≤ -B))
    (hcap : q*(q-1)/2*B^(q-2)*(b-a)^2 ≤ cap) : MomentBlendGap q a b cap := by
  intro θ hθ hθ'
  have H := moment_jensen_gap_upper_of_separation hq hq₂ hB hs hθ hθ'
  nlinarith only [H, mul_le_mul_of_nonneg_right hcap (mul_nonneg hθ (sub_nonneg.mpr hθ'))]

theorem affineMomentResidual_blend {n : ℕ} {q a b ax k upper : ℝ}
    (w offset slope radius curvature : Fin n → ℝ) (hq : 1 < q) (hq₂ : q ≤ 2)
    (hw : ∀ i, 0 ≤ w i) (hax : 0 ≤ ax)
    (hr : ∀ i, 0 < radius i)
    (ha : ∀ i, |offset i+slope i*a| ≤ radius i)
    (hb : ∀ i, |offset i+slope i*b| ≤ radius i)
    (hcurv : ∀ i, curvature i ≤ q*(q-1)/2*(radius i)^(q-2)*(slope i*(b-a))^2)
    (hgap : MomentBlendGap q a b upper) {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    let R := fun t => (∑ i, w i*moment q (offset i+slope i*t))-(k+ax*moment q t)
    R (θ*a+(1-θ)*b) ≤ θ*R a+(1-θ)*R b+
      (ax*upper-∑ i, w i*curvature i)*θ*(1-θ) := by
  let t := θ*a+(1-θ)*b
  have hθc := sub_nonneg.mpr hθ'
  have hR (i : Fin n) : curvature i*θ*(1-θ) ≤
      θ*moment q (offset i+slope i*a)+(1-θ)*moment q (offset i+slope i*b)-
        moment q (offset i+slope i*t) := by
    have H := moment_jensen_gap_lower hq hq₂ (hr i) (ha i) (hb i) hθ hθ'
    have h₀ : θ*(offset i+slope i*a)+(1-θ)*(offset i+slope i*b) = offset i+slope i*t := by
      dsimp [t]
      ring
    have h₁ : offset i+slope i*b-(offset i+slope i*a) = slope i*(b-a) := by ring
    rw [h₀,h₁] at H
    nlinarith only [H, mul_le_mul_of_nonneg_right (hcurv i) (mul_nonneg hθ hθc)]
  have hL (i : Fin n) : w i*moment q (offset i+slope i*t) ≤
      θ*(w i*moment q (offset i+slope i*a))+(1-θ)*(w i*moment q (offset i+slope i*b))-
        w i*curvature i*θ*(1-θ) := by
    have H := mul_le_mul_of_nonneg_left (hR i) (hw i)
    nlinarith only [H]
  have hS := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => hL i)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul] at hS
  have hG := mul_le_mul_of_nonneg_left (hgap θ hθ hθ') hax
  change _ ≤ _ at hG
  change (∑ i, w i*moment q (offset i+slope i*t))-(k+ax*moment q t) ≤ _
  nlinarith only [hS,hG]

private theorem blendCap_bound {x A B θ : ℝ} {a b c : ℚ}
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (ha : A ≤ a) (hb : B ≤ b)
    (hx : x ≤ θ*A+(1-θ)*B+(c:ℝ)*θ*(1-θ)) : x ≤ (blendCap a b c:ℝ) := by
  calc
    x ≤ θ*A+(1-θ)*B+(c:ℝ)*θ*(1-θ) := hx
    _ ≤ θ*(a:ℝ)+(1-θ)*(b:ℝ)+(c:ℝ)*θ*(1-θ) := by gcongr
    _ ≤ _ := blendCap_sound a b c hθ hθ'

theorem abs_biaffine_rectangle_le {a b c d x y offset sx sy t bound : ℝ}
    (h00 : |offset+sx*a+sy*c+t*a*c| ≤ bound) (h01 : |offset+sx*a+sy*d+t*a*d| ≤ bound)
    (h10 : |offset+sx*b+sy*c+t*b*c| ≤ bound) (h11 : |offset+sx*b+sy*d+t*b*d| ≤ bound)
    (hxa : a ≤ x) (hxb : x ≤ b) (hyc : c ≤ y) (hyd : y ≤ d) :
    |offset+sx*x+sy*y+t*x*y| ≤ bound := by
  obtain ⟨θ,hθ,hθ',ex⟩ := exists_blend hxa hxb
  obtain ⟨η,hη,hη',ey⟩ := exists_blend hyc hyd
  have mix {A B t : ℝ} (h₀ : |A| ≤ bound) (h₁ : |B| ≤ bound)
      (ht : 0 ≤ t) (ht' : t ≤ 1) : |t*A+(1-t)*B| ≤ bound := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg ht,abs_of_nonneg (sub_nonneg.mpr ht')]
    have H := add_le_add (mul_le_mul_of_nonneg_left h₀ ht)
      (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr ht'))
    linarith only [H]
  have hY (z : ℝ) (hzc : |offset+sx*z+sy*c+t*z*c| ≤ bound)
      (hzd : |offset+sx*z+sy*d+t*z*d| ≤ bound) : |offset+sx*z+sy*y+t*z*y| ≤ bound := by
    rw [ey,show offset+sx*z+sy*(η*c+(1-η)*d)+t*z*(η*c+(1-η)*d) =
      η*(offset+sx*z+sy*c+t*z*c)+(1-η)*(offset+sx*z+sy*d+t*z*d) by ring]
    exact mix hzc hzd hη hη'
  rw [ex,show offset+sx*(θ*a+(1-θ)*b)+sy*y+t*(θ*a+(1-θ)*b)*y =
    θ*(offset+sx*a+sy*y+t*a*y)+(1-θ)*(offset+sx*b+sy*y+t*b*y) by ring]
  exact mix (hY a h00 h01) (hY b h10 h11) hθ hθ'

theorem abs_affine_rectangle_le {a b c d x y offset sx sy bound : ℝ}
    (h00 : |offset+sx*a+sy*c| ≤ bound) (h01 : |offset+sx*a+sy*d| ≤ bound)
    (h10 : |offset+sx*b+sy*c| ≤ bound) (h11 : |offset+sx*b+sy*d| ≤ bound)
    (hxa : a ≤ x) (hxb : x ≤ b) (hyc : c ≤ y) (hyd : y ≤ d) :
    |offset+sx*x+sy*y| ≤ bound := by
  simpa only [zero_mul,add_zero] using abs_biaffine_rectangle_le (t:=0)
    (by simpa only [zero_mul,add_zero] using h00) (by simpa only [zero_mul,add_zero] using h01)
    (by simpa only [zero_mul,add_zero] using h10) (by simpa only [zero_mul,add_zero] using h11)
    hxa hxb hyc hyd

theorem biaffineMomentResidual_rectangle_blend {n : ℕ} {q a b c d x y k ax ay gx gy : ℝ}
    {p00 p01 p10 p11 cx cy : ℚ}
    (w offset sx sy cross radius lowerX lowerY : Fin n → ℝ)
    (hq : 1 < q) (hq₂ : q ≤ 2) (hw : ∀ i, 0 ≤ w i) (hax : 0 ≤ ax) (hay : 0 ≤ ay)
    (hr : ∀ i, 0 < radius i)
    (hR : ∀ i u v, a ≤ u → u ≤ b → c ≤ v → v ≤ d →
      |offset i+sx i*u+sy i*v+cross i*u*v| ≤ radius i)
    (hLowerX : ∀ i v, c ≤ v → v ≤ d →
      lowerX i ≤ q*(q-1)/2*(radius i)^(q-2)*((sx i+cross i*v)*(b-a))^2)
    (hLowerY : ∀ i u, a ≤ u → u ≤ b →
      lowerY i ≤ q*(q-1)/2*(radius i)^(q-2)*((sy i+cross i*u)*(d-c))^2)
    (hUpperX : MomentBlendGap q a b gx) (hUpperY : MomentBlendGap q c d gy)
    (hcx : (cx:ℝ) = ax*gx-∑ i, w i*lowerX i) (hcy : (cy:ℝ) = ay*gy-∑ i, w i*lowerY i)
    (ha : a ≤ x) (hb : x ≤ b) (hc : c ≤ y) (hd : y ≤ d) :
    let R := fun u v => (∑ i, w i*moment q (offset i+sx i*u+sy i*v+cross i*u*v))-
      (k+ax*moment q u+ay*moment q v)
    R a c ≤ p00 → R a d ≤ p01 → R b c ≤ p10 → R b d ≤ p11 →
    let yFirst := blendCap (blendCap p00 p01 cy) (blendCap p10 p11 cy) cx
    let xFirst := blendCap (blendCap p00 p10 cx) (blendCap p01 p11 cx) cy
    R x y ≤ (min yFirst xFirst:ℚ) := by
  let R := fun u v => (∑ i, w i*moment q (offset i+sx i*u+sy i*v+cross i*u*v))-
    (k+ax*moment q u+ay*moment q v)
  dsimp only
  intro H00 H01 H10 H11
  obtain ⟨θ,hθ,hθ',ex⟩ := exists_blend ha hb
  obtain ⟨η,hη,hη',ey⟩ := exists_blend hc hd
  have hX (v : ℝ) (hv₀ : c ≤ v) (hv₁ : v ≤ d) :
      R x v ≤ θ*R a v+(1-θ)*R b v+(cx:ℝ)*θ*(1-θ) := by
    rw [hcx,ex]
    have e (i : Fin n) (t : ℝ) : offset i+sy i*v+(sx i+cross i*v)*t =
        offset i+sx i*t+sy i*v+cross i*t*v := by ring
    have H := affineMomentResidual_blend (k:=k+ay*moment q v) w (fun i => offset i+sy i*v)
      (fun i => sx i+cross i*v) radius lowerX
      hq hq₂ hw hax hr (fun i => by rw [e]; exact hR i a v le_rfl (ha.trans hb) hv₀ hv₁)
      (fun i => by rw [e]; exact hR i b v (ha.trans hb) le_rfl hv₀ hv₁)
      (fun i => hLowerX i v hv₀ hv₁) hUpperX hθ hθ'
    have eR (t : ℝ) : (∑ i, w i*moment q (offset i+sy i*v+(sx i+cross i*v)*t))-
        (k+ay*moment q v+ax*moment q t) = R t v := by
      unfold R
      simp_rw [e]
      ring
    dsimp only at H
    simpa only [eR] using H
  have hY (u : ℝ) (hu₀ : a ≤ u) (hu₁ : u ≤ b) :
      R u y ≤ η*R u c+(1-η)*R u d+(cy:ℝ)*η*(1-η) := by
    rw [hcy,ey]
    have e (i : Fin n) (t : ℝ) : offset i+sx i*u+(sy i+cross i*u)*t =
        offset i+sx i*u+sy i*t+cross i*u*t := by ring
    have H := affineMomentResidual_blend (k:=k+ax*moment q u) w (fun i => offset i+sx i*u)
      (fun i => sy i+cross i*u) radius lowerY
      hq hq₂ hw hay hr (fun i => by rw [e]; exact hR i u c hu₀ hu₁ le_rfl (hc.trans hd))
      (fun i => by rw [e]; exact hR i u d hu₀ hu₁ (hc.trans hd) le_rfl)
      (fun i => hLowerY i u hu₀ hu₁) hUpperY hη hη'
    have eR (t : ℝ) : (∑ i, w i*moment q (offset i+sx i*u+(sy i+cross i*u)*t))-
        (k+ax*moment q u+ay*moment q t) = R u t := by
      unfold R
      simp_rw [e]
    dsimp only at H
    simpa only [eR] using H
  push_cast
  apply le_min
  · exact blendCap_bound hθ hθ'
      (blendCap_bound hη hη' H00 H01 (hY a le_rfl (ha.trans hb)))
      (blendCap_bound hη hη' H10 H11 (hY b (ha.trans hb) le_rfl)) (hX y hc hd)
  · exact blendCap_bound hη hη'
      (blendCap_bound hθ hθ' H00 H10 (hX c le_rfl (hc.trans hd)))
      (blendCap_bound hθ hθ' H01 H11 (hX d (hc.trans hd) le_rfl)) (hY x ha hb)

theorem affineMomentResidual_rectangle_blend {n : ℕ} {q a b c d x y k ax ay gx gy : ℝ}
    {p00 p01 p10 p11 cx cy : ℚ}
    (w offset sx sy radius lowerX lowerY : Fin n → ℝ)
    (hq : 1 < q) (hq₂ : q ≤ 2) (hw : ∀ i, 0 ≤ w i) (hax : 0 ≤ ax) (hay : 0 ≤ ay)
    (hr : ∀ i, 0 < radius i)
    (hR : ∀ i u v, a ≤ u → u ≤ b → c ≤ v → v ≤ d →
      |offset i+sx i*u+sy i*v| ≤ radius i)
    (hLowerX : ∀ i, lowerX i ≤ q*(q-1)/2*(radius i)^(q-2)*(sx i*(b-a))^2)
    (hLowerY : ∀ i, lowerY i ≤ q*(q-1)/2*(radius i)^(q-2)*(sy i*(d-c))^2)
    (hUpperX : MomentBlendGap q a b gx) (hUpperY : MomentBlendGap q c d gy)
    (hcx : (cx:ℝ) = ax*gx-∑ i, w i*lowerX i) (hcy : (cy:ℝ) = ay*gy-∑ i, w i*lowerY i)
    (ha : a ≤ x) (hb : x ≤ b) (hc : c ≤ y) (hd : y ≤ d) :
    let R := fun u v => (∑ i, w i*moment q (offset i+sx i*u+sy i*v))-(k+ax*moment q u+ay*moment q v)
    R a c ≤ p00 → R a d ≤ p01 → R b c ≤ p10 → R b d ≤ p11 →
    let yFirst := blendCap (blendCap p00 p01 cy) (blendCap p10 p11 cy) cx
    let xFirst := blendCap (blendCap p00 p10 cx) (blendCap p01 p11 cx) cy
    R x y ≤ (min yFirst xFirst:ℚ) := by
  simpa only [zero_mul,add_zero] using biaffineMomentResidual_rectangle_blend
    (p00:=p00) (p01:=p01) (p10:=p10) (p11:=p11) (k:=k)
    w offset sx sy (fun _ => 0) radius lowerX lowerY hq hq₂ hw hax hay hr
    (fun i u v h₁ h₂ h₃ h₄ => by simpa only [zero_mul,add_zero] using hR i u v h₁ h₂ h₃ h₄)
    (fun i _ _ _ => by simpa only [zero_mul,add_zero] using hLowerX i)
    (fun i _ _ _ => by simpa only [zero_mul,add_zero] using hLowerY i)
    hUpperX hUpperY hcx hcy ha hb hc hd


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

theorem momentBlendGap_rational_uniform {lo hi a b : ℚ} {q : ℝ}
    (p : CubePower lo hi) (hab : a ≤ b) (hm : |(b-a)/2| = p.base)
    (hlo : 0 < lo) (hl : (lo:ℝ) ≤ q) (hh : q ≤ (hi:ℝ))
    (hq : 1 < q) (hq₂ : q ≤ 2) : MomentBlendGap q (a:ℝ) (b:ℝ) (4*p.cert.values.hi:ℚ) := by
  apply momentBlendGap_uniform hq hq₂ (by exact_mod_cast hab)
  have H := (p.contains_moment hm hlo hl hh).2
  push_cast at H ⊢
  linarith only [H]

def cornerBlendUpper (hi a b v : ℚ) : ℚ := hi*(hi-1)/2*v*(b-a)^2

theorem momentBlendGap_rational_separated {lo hi a b B : ℚ} {q : ℝ}
    (p : CubePower (2-hi) (2-lo)) (hB : 0 < B) (hm : 1/B=p.base)
    (hSep : (B≤a ∧ B≤b) ∨ (a≤ -B ∧ b≤ -B)) (hhi : hi<2)
    (hl : (lo:ℝ) ≤ q) (hh : q ≤ (hi:ℝ)) (hq : 1 < q) (hq₂ : q ≤ 2) :
    MomentBlendGap q (a:ℝ) (b:ℝ) (cornerBlendUpper hi a b p.cert.values.hi:ℝ) := by
  have hB' : 0 < (B:ℝ) := by exact_mod_cast hB
  have hs : ((B:ℝ)≤a ∧ (B:ℝ)≤b) ∨ ((a:ℝ)≤ -(B:ℝ) ∧ (b:ℝ)≤ -(B:ℝ)) := by
    rcases hSep with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · exact Or.inl ⟨by exact_mod_cast hx,by exact_mod_cast hy⟩
    · exact Or.inr ⟨by exact_mod_cast hx,by exact_mod_cast hy⟩
  have H := p.upper_rpow hm (sub_pos.mpr hhi) (q:=2-q) (by push_cast; linarith) (by push_cast; linarith)
  push_cast at H
  rw [one_div, Real.inv_rpow hB'.le, ← Real.rpow_neg hB'.le, neg_sub] at H
  apply momentBlendGap_separated hq hq₂ hB' hs
  unfold cornerBlendUpper
  push_cast
  have hq0 : 0 ≤ q := (zero_lt_one.trans hq).le
  have hhi₁ : (1:ℝ) < hi := hq.trans_le hh
  have hhi₀ : (0:ℝ) < hi := zero_lt_one.trans hhi₁
  gcongr

theorem momentBlendGap_cast_interval {q : ℝ} {bound a b : ℚ} {r : RatInterval}
    (ha : r.lo=a) (hb : r.hi=b) (h : MomentBlendGap q (a:ℝ) (b:ℝ) bound) :
    MomentBlendGap q (r.lo:ℝ) (r.hi:ℝ) bound := by
  rwa [ha,hb]

def cornerBlendLower {lo hi : ℚ} (p : CubePower (2-hi) (2-lo)) (a b slope : ℚ) : ℚ :=
  lo*(lo-1)/2*p.cert.values.lo*(slope*(b-a))^2

theorem cornerBlendLower_sound {lo hi a b s : ℚ} (p : CubePower (2-hi) (2-lo))
    (hbase : 0 < p.base) (hlo : 1 ≤ lo) (hhi : hi < 2) {q : ℝ}
    (hl : (lo:ℝ) ≤ q) (hh : q ≤ (hi:ℝ)) :
    (cornerBlendLower p a b s:ℝ) ≤ q*(q-1)/2*(1/(p.base:ℝ))^(q-2)*((s:ℝ)*(b-a))^2 := by
  have hbase' : 0 < (p.base:ℝ) := by exact_mod_cast hbase
  have hb : 0 < (1/(p.base:ℝ)) := by positivity
  have hP := (PowerIntervalCertificate.sound p.valid (sub_pos.mpr hhi) (q:=2-q)
    (by push_cast; linarith) (by push_cast; linarith)).1
  rw [show q-2 = -(2-q) by ring, Real.rpow_neg hb.le,one_div, Real.inv_rpow hbase'.le, inv_inv]
  unfold cornerBlendLower
  push_cast
  have hlo₁ : (1:ℝ) ≤ lo := by exact_mod_cast hlo
  have hlo₀ : 0 ≤ (lo:ℝ) := zero_le_one.trans hlo₁
  have hq₀ : 0 ≤ q := hlo₀.trans hl
  calc
    _ ≤ (lo:ℝ)*((lo:ℝ)-1)/2*(p.base:ℝ)^(2-q)*((s:ℝ)*((b:ℝ)-(a:ℝ)))^2 := by gcongr
    _ ≤ _ := by gcongr

def CornerBlendRadii.Valid {lo hi : ℚ} (p : Fin 4 → CubePower (2-hi) (2-lo))
    (f : CornerChart) (r : RayRectangle) : Prop :=
  ∀ i, 0 < (p i).base ∧
    |f.offsets i+f.horizontal i*r.horizontal.lo+f.vertical i*r.vertical.lo| ≤ 1/(p i).base ∧
    |f.offsets i+f.horizontal i*r.horizontal.lo+f.vertical i*r.vertical.hi| ≤ 1/(p i).base ∧
    |f.offsets i+f.horizontal i*r.horizontal.hi+f.vertical i*r.vertical.lo| ≤ 1/(p i).base ∧
    |f.offsets i+f.horizontal i*r.horizontal.hi+f.vertical i*r.vertical.hi| ≤ 1/(p i).base

instance {lo hi : ℚ} (p : Fin 4 → CubePower (2-hi) (2-lo)) (f : CornerChart) (r : RayRectangle) :
    Decidable (CornerBlendRadii.Valid p f r) := by
  unfold CornerBlendRadii.Valid
  infer_instance

def cornerSharpMargin {lo hi : ℚ} (f : CornerChart) (r : RayRectangle)
    (c00 c01 c10 c11 : CornerPoint lo hi) (rad : Fin 4 → CubePower (2-hi) (2-lo))
    (gx gy : ℚ) (p : CornerProfile) : ℚ :=
  let a := c00.upper p
  let b := c01.upper p
  let c := c10.upper p
  let d := c11.upper p
  let cx := p.horizontal*gx-∑ i, p.weight i * cornerBlendLower (rad i) r.horizontal.lo r.horizontal.hi (f.horizontal i)
  let cy := p.vertical*gy-∑ i, p.weight i * cornerBlendLower (rad i) r.vertical.lo r.vertical.hi (f.vertical i)
  min (blendCap (blendCap a b cy) (blendCap c d cy) cx) (blendCap (blendCap a c cx) (blendCap b d cx) cy)

theorem cornerCheck_sharp {lo hi : ℚ} {q : ℝ} {f : CornerChart} {ps : List CornerProfile}
    (r : RayRectangle) (hlo : 1 ≤ lo) (hhi : hi < 2) (hl : (lo:ℝ) ≤ q) (hh : q ≤ (hi:ℝ)) (hq : 1 < q)
    (c00 c01 c10 c11 : CornerPoint lo hi)
    (m00 : c00.Matches f r.horizontal.lo r.vertical.lo)
    (m01 : c01.Matches f r.horizontal.lo r.vertical.hi)
    (m10 : c10.Matches f r.horizontal.hi r.vertical.lo)
    (m11 : c11.Matches f r.horizontal.hi r.vertical.hi)
    (rad : Fin 4 → CubePower (2-hi) (2-lo)) (hr : CornerBlendRadii.Valid rad f r)
    {gx gy : ℚ} (hxg : MomentBlendGap q r.horizontal.lo r.horizontal.hi gx)
    (hyg : MomentBlendGap q r.vertical.lo r.vertical.hi gy)
    (hp : ps.Forall (fun p => p.Nonneg))
    (hm : ps.Forall (fun p => cornerSharpMargin f r c00 c01 c10 c11 rad gx gy p ≤ 0)) :
    CornerCheck f ps q r := by
  have hqp : q ≤ 2 := hh.trans (show (hi:ℝ) ≤ 2 by exact_mod_cast hhi.le)
  have hpos : 0 < lo := zero_lt_one.trans_le hlo
  intro x y hx hy
  apply List.forall_iff_forall_mem.mpr
  intro p hmem
  have hn := List.forall_iff_forall_mem.mp hp p hmem
  have hrad (i : Fin 4) : 0 < (1/(rad i).base:ℝ) := by
    have H : 0 < ((rad i).base:ℝ) := by exact_mod_cast (hr i).1
    exact one_div_pos.mpr H
  have hR (i : Fin 4) (u v : ℝ) (hu₀ : (r.horizontal.lo:ℝ) ≤ u) (hu₁ : u ≤ (r.horizontal.hi:ℝ))
      (hv₀ : (r.vertical.lo:ℝ) ≤ v) (hv₁ : v ≤ (r.vertical.hi:ℝ)) :
      |(f.offsets i:ℝ)+(f.horizontal i:ℝ)*u+(f.vertical i:ℝ)*v| ≤ 1/(rad i).base := by
    obtain ⟨_,h00,h01,h10,h11⟩ := hr i
    exact abs_affine_rectangle_le (by exact_mod_cast h00) (by exact_mod_cast h01)
      (by exact_mod_cast h10) (by exact_mod_cast h11) hu₀ hu₁ hv₀ hv₁
  have H := affineMomentResidual_rectangle_blend
    (p00:=c00.upper p) (p01:=c01.upper p) (p10:=c10.upper p) (p11:=c11.upper p)
    (k:=(p.constant:ℝ)) (ax:=(p.horizontal:ℝ)) (ay:=(p.vertical:ℝ))
    (cx:=p.horizontal*gx-∑ i, p.weight i * cornerBlendLower (rad i) r.horizontal.lo r.horizontal.hi (f.horizontal i))
    (cy:=p.vertical*gy-∑ i, p.weight i * cornerBlendLower (rad i) r.vertical.lo r.vertical.hi (f.vertical i))
    (fun i => (p.weight i:ℝ)) (fun i => (f.offsets i:ℝ)) (fun i => (f.horizontal i:ℝ)) (fun i => (f.vertical i:ℝ))
    (fun i => 1/(rad i).base)
    (fun i => (cornerBlendLower (rad i) r.horizontal.lo r.horizontal.hi (f.horizontal i):ℝ))
    (fun i => (cornerBlendLower (rad i) r.vertical.lo r.vertical.hi (f.vertical i):ℝ))
    hq hqp (fun i => by exact_mod_cast hn.1 i) (by exact_mod_cast hn.2.1) (by exact_mod_cast hn.2.2)
    hrad hR (fun i => cornerBlendLower_sound (rad i) (hr i).1 hlo hhi hl hh)
    (fun i => cornerBlendLower_sound (rad i) (hr i).1 hlo hhi hl hh)
    hxg hyg (by push_cast; rfl) (by push_cast; rfl) hx.1 hx.2 hy.1 hy.2
    (c00.sound f p m00 hn hpos hl hh) (c01.sound f p m01 hn hpos hl hh)
    (c10.sound f p m10 hn hpos hl hh) (c11.sound f p m11 hn hpos hl hh)
  exact H.trans (by exact_mod_cast List.forall_iff_forall_mem.mp hm p hmem)


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

structure CornerBilinear where
  affine : CornerChart
  mixed : ℚ

def CornerBilinear.at (f : CornerBilinear) (x y : ℚ) : CornerChart :=
  ⟨fun i => f.affine.offsets i+f.mixed*x*y, f.affine.horizontal, f.affine.vertical⟩

noncomputable def CornerBilinear.residual (f : CornerBilinear) (p : CornerProfile) (q x y : ℝ) : ℝ :=
  (∑ i, (p.weight i:ℝ)*moment q ((f.affine.offsets i:ℝ)+(f.affine.horizontal i:ℝ)*x+
    (f.affine.vertical i:ℝ)*y+(f.mixed:ℝ)*x*y))-
    ((p.constant:ℝ)+(p.horizontal:ℝ)*moment q x+(p.vertical:ℝ)*moment q y)

theorem CornerBilinear.residual_at (f : CornerBilinear) (p : CornerProfile) (q : ℝ) (x y : ℚ) :
    (f.at x y).residual p q (x:ℝ) (y:ℝ) = f.residual p q x y := by
  unfold CornerChart.residual CornerBilinear.residual
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [CornerBilinear.at]
  push_cast
  congr 2 <;> ring

def segmentMinAbs (u v : ℚ) : ℚ :=
  if 0≤u ∧ 0≤v then min u v else if u≤0 ∧ v≤0 then min (-u) (-v) else 0

theorem segmentMinAbs_nonneg (u v : ℚ) : 0≤segmentMinAbs u v := by
  unfold segmentMinAbs
  split
  · rename_i h
    exact le_min h.1 h.2
  · split
    · rename_i h
      exact le_min (neg_nonneg.mpr h.1) (neg_nonneg.mpr h.2)
    · exact le_rfl

theorem segmentMinAbs_le {a b u v : ℚ} {z : ℝ} (ha : (a:ℝ)≤z) (hb : z≤(b:ℝ)) :
    (segmentMinAbs (u+v*a) (u+v*b):ℝ) ≤ |(u:ℝ)+(v:ℝ)*z| := by
  obtain ⟨θ,hθ,hθ',hZ⟩ := exists_blend ha hb
  have hP : 0≤1-θ := sub_nonneg.mpr hθ'
  have E : (u:ℝ)+(v:ℝ)*z = θ*((u:ℝ)+(v:ℝ)*a)+(1-θ)*((u:ℝ)+(v:ℝ)*b) := by rw [hZ]; ring
  rw [E]
  unfold segmentMinAbs
  split
  · rename_i h
    push_cast
    refine le_trans ?_ (le_abs_self _)
    have H := add_le_add (mul_le_mul_of_nonneg_left (min_le_left ((u:ℝ)+v*a) ((u:ℝ)+v*b)) hθ)
      (mul_le_mul_of_nonneg_left (min_le_right ((u:ℝ)+v*a) ((u:ℝ)+v*b)) hP)
    nlinarith only [H]
  · split
    · push_cast
      refine le_trans ?_ (neg_le_abs _)
      have H := add_le_add (mul_le_mul_of_nonneg_left (min_le_left (-((u:ℝ)+v*a)) (-((u:ℝ)+v*b))) hθ)
        (mul_le_mul_of_nonneg_left (min_le_right (-((u:ℝ)+v*a)) (-((u:ℝ)+v*b))) hP)
      nlinarith only [H]
    · exact_mod_cast abs_nonneg (θ*((u:ℝ)+(v:ℝ)*a)+(1-θ)*((u:ℝ)+(v:ℝ)*b))

def CornerBilinear.radiiValid {lo hi : ℚ} (f : CornerBilinear) (r : RayRectangle)
    (rad : Fin 4 → CubePower (2-hi) (2-lo)) : Prop :=
  let inside := fun (x y : ℚ) i =>
    |(f.at x y).offsets i+f.affine.horizontal i*x+f.affine.vertical i*y| ≤ 1/(rad i).base
  ∀ i, 0 < (rad i).base ∧ inside r.horizontal.lo r.vertical.lo i ∧
    inside r.horizontal.lo r.vertical.hi i ∧ inside r.horizontal.hi r.vertical.lo i ∧ inside r.horizontal.hi r.vertical.hi i

instance {lo hi : ℚ} (f : CornerBilinear) (r : RayRectangle) (rad : Fin 4 → CubePower (2-hi) (2-lo)) :
    Decidable (f.radiiValid r rad) := by
  unfold CornerBilinear.radiiValid
  infer_instance

theorem CornerBilinear.radiiValid_sound {lo hi : ℚ} {f : CornerBilinear} {r : RayRectangle}
    {rad : Fin 4 → CubePower (2-hi) (2-lo)} (H : f.radiiValid r rad) (i : Fin 4) {x y : ℝ}
    (hx : r.horizontal.Contains x) (hy : r.vertical.Contains y) :
    |(f.affine.offsets i:ℝ)+(f.affine.horizontal i:ℝ)*x+(f.affine.vertical i:ℝ)*y+(f.mixed:ℝ)*x*y| ≤ 1/(rad i).base := by
  obtain ⟨_,h00,h01,h10,h11⟩ := H i
  simp only [CornerBilinear.at] at h00 h01 h10 h11
  have rearrange (a b : ℚ) (h : |f.affine.offsets i+f.mixed*a*b+f.affine.horizontal i*a+
      f.affine.vertical i*b| ≤ 1/(rad i).base) :
      |(f.affine.offsets i:ℝ)+(f.affine.horizontal i:ℝ)*a+(f.affine.vertical i:ℝ)*b+(f.mixed:ℝ)*a*b| ≤ 1/(rad i).base := by
    rw [show (f.affine.offsets i:ℝ)+(f.affine.horizontal i:ℝ)*a+(f.affine.vertical i:ℝ)*b+(f.mixed:ℝ)*a*b =
      (f.affine.offsets i:ℝ)+(f.mixed:ℝ)*a*b+(f.affine.horizontal i:ℝ)*a+(f.affine.vertical i:ℝ)*b by ring]
    exact_mod_cast h
  exact abs_biaffine_rectangle_le (rearrange _ _ h00) (rearrange _ _ h01)
    (rearrange _ _ h10) (rearrange _ _ h11) hx.1 hx.2 hy.1 hy.2

def CornerBilinear.horizontalMin (f : CornerBilinear) (r : RayRectangle) (i : Fin 4) : ℚ :=
  segmentMinAbs (f.affine.horizontal i+f.mixed*r.vertical.lo) (f.affine.horizontal i+f.mixed*r.vertical.hi)

def CornerBilinear.verticalMin (f : CornerBilinear) (r : RayRectangle) (i : Fin 4) : ℚ :=
  segmentMinAbs (f.affine.vertical i+f.mixed*r.horizontal.lo) (f.affine.vertical i+f.mixed*r.horizontal.hi)

theorem cornerBlendLower_of_abs {lo hi a b s : ℚ} (p : CubePower (2-hi) (2-lo))
    (hbase : 0 < p.base) (hlo : 1 ≤ lo) (hhi : hi < 2) {q t : ℝ}
    (hl : (lo:ℝ) ≤ q) (hh : q ≤ (hi:ℝ)) (ht : |(s:ℝ)|≤|t|) :
    (cornerBlendLower p a b s:ℝ) ≤ q*(q-1)/2*(1/(p.base:ℝ))^(q-2)*(t*(b-a))^2 := by
  refine (cornerBlendLower_sound p hbase hlo hhi hl hh).trans ?_
  have h : 1 ≤ q := (show (1:ℝ) ≤ lo by exact_mod_cast hlo).trans hl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_pow,mul_pow]
  exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr ht) (sq_nonneg _)

def CornerBilinear.margin {lo hi : ℚ} (f : CornerBilinear) (r : RayRectangle)
    (c00 c01 c10 c11 : CornerPoint lo hi) (rad : Fin 4 → CubePower (2-hi) (2-lo))
    (gx gy : ℚ) (p : CornerProfile) : ℚ :=
  let a := c00.upper p
  let b := c01.upper p
  let c := c10.upper p
  let d := c11.upper p
  let cx := p.horizontal*gx-∑ i, p.weight i * cornerBlendLower (rad i) r.horizontal.lo r.horizontal.hi (f.horizontalMin r i)
  let cy := p.vertical*gy-∑ i, p.weight i * cornerBlendLower (rad i) r.vertical.lo r.vertical.hi (f.verticalMin r i)
  min (blendCap (blendCap a b cy) (blendCap c d cy) cx) (blendCap (blendCap a c cx) (blendCap b d cx) cy)

theorem CornerBilinear.check {lo hi : ℚ} {q : ℝ} {f : CornerBilinear} {ps : List CornerProfile}
    (r : RayRectangle) (hlo : 1 ≤ lo) (hhi : hi < 2) (hl : (lo:ℝ) ≤ q) (hh : q ≤ (hi:ℝ)) (hq : 1 < q)
    (c00 c01 c10 c11 : CornerPoint lo hi)
    (m00 : c00.Matches (f.at r.horizontal.lo r.vertical.lo) r.horizontal.lo r.vertical.lo)
    (m01 : c01.Matches (f.at r.horizontal.lo r.vertical.hi) r.horizontal.lo r.vertical.hi)
    (m10 : c10.Matches (f.at r.horizontal.hi r.vertical.lo) r.horizontal.hi r.vertical.lo)
    (m11 : c11.Matches (f.at r.horizontal.hi r.vertical.hi) r.horizontal.hi r.vertical.hi)
    (rad : Fin 4 → CubePower (2-hi) (2-lo)) (hr : f.radiiValid r rad)
    {gx gy : ℚ} (hxg : MomentBlendGap q r.horizontal.lo r.horizontal.hi gx)
    (hyg : MomentBlendGap q r.vertical.lo r.vertical.hi gy)
    (hp : ps.Forall (fun p => p.Nonneg))
    (hm : ps.Forall (fun p => f.margin r c00 c01 c10 c11 rad gx gy p ≤ 0))
    {x y : ℝ} (hx : r.horizontal.Contains x) (hy : r.vertical.Contains y) :
    ps.Forall (fun p => f.residual p q x y ≤ 0) := by
  have hqp : q ≤ 2 := hh.trans (show (hi:ℝ) ≤ 2 by exact_mod_cast hhi.le)
  have hpos : 0 < lo := zero_lt_one.trans_le hlo
  apply List.forall_iff_forall_mem.mpr
  intro p hmem
  have hn := List.forall_iff_forall_mem.mp hp p hmem
  have hrad (i : Fin 4) : 0 < (1/(rad i).base:ℝ) := by
    have H : 0 < ((rad i).base:ℝ) := by exact_mod_cast (hr i).1
    exact one_div_pos.mpr H
  have hrX (i : Fin 4) (v : ℝ) (hv₀ : (r.vertical.lo:ℝ) ≤ v) (hv₁ : v ≤ (r.vertical.hi:ℝ)) :
      |(f.horizontalMin r i:ℝ)| ≤ |(f.affine.horizontal i:ℝ)+(f.mixed:ℝ)*v| := by
    unfold CornerBilinear.horizontalMin
    rw [abs_of_nonneg (by exact_mod_cast segmentMinAbs_nonneg _ _)]
    exact segmentMinAbs_le hv₀ hv₁
  have hrY (i : Fin 4) (u : ℝ) (hu₀ : (r.horizontal.lo:ℝ) ≤ u) (hu₁ : u ≤ (r.horizontal.hi:ℝ)) :
      |(f.verticalMin r i:ℝ)| ≤ |(f.affine.vertical i:ℝ)+(f.mixed:ℝ)*u| := by
    unfold CornerBilinear.verticalMin
    rw [abs_of_nonneg (by exact_mod_cast segmentMinAbs_nonneg _ _)]
    exact segmentMinAbs_le hu₀ hu₁
  have H := biaffineMomentResidual_rectangle_blend
    (p00:=c00.upper p) (p01:=c01.upper p) (p10:=c10.upper p) (p11:=c11.upper p)
    (k:=(p.constant:ℝ)) (ax:=(p.horizontal:ℝ)) (ay:=(p.vertical:ℝ))
    (cx:=p.horizontal*gx-∑ i, p.weight i * cornerBlendLower (rad i) r.horizontal.lo r.horizontal.hi (f.horizontalMin r i))
    (cy:=p.vertical*gy-∑ i, p.weight i * cornerBlendLower (rad i) r.vertical.lo r.vertical.hi (f.verticalMin r i))
    (fun i => (p.weight i:ℝ)) (fun i => (f.affine.offsets i:ℝ))
    (fun i => (f.affine.horizontal i:ℝ)) (fun i => (f.affine.vertical i:ℝ)) (fun _ => (f.mixed:ℝ))
    (fun i => 1/(rad i).base)
    (fun i => (cornerBlendLower (rad i) r.horizontal.lo r.horizontal.hi (f.horizontalMin r i):ℝ))
    (fun i => (cornerBlendLower (rad i) r.vertical.lo r.vertical.hi (f.verticalMin r i):ℝ))
    hq hqp (fun i => by exact_mod_cast hn.1 i) (by exact_mod_cast hn.2.1) (by exact_mod_cast hn.2.2)
    hrad (fun i _ _ ha hb hc hd => CornerBilinear.radiiValid_sound hr i ⟨ha,hb⟩ ⟨hc,hd⟩)
    (fun i v ha hb => cornerBlendLower_of_abs (rad i) (hr i).1 hlo hhi hl hh (hrX i v ha hb))
    (fun i u ha hb => cornerBlendLower_of_abs (rad i) (hr i).1 hlo hhi hl hh (hrY i u ha hb))
    hxg hyg (by push_cast; rfl) (by push_cast; rfl) hx.1 hx.2 hy.1 hy.2
    (by simpa only [f.residual_at,CornerBilinear.residual] using c00.sound _ _ m00 hn hpos hl hh)
    (by simpa only [f.residual_at,CornerBilinear.residual] using c01.sound _ _ m01 hn hpos hl hh)
    (by simpa only [f.residual_at,CornerBilinear.residual] using c10.sound _ _ m10 hn hpos hl hh)
    (by simpa only [f.residual_at,CornerBilinear.residual] using c11.sound _ _ m11 hn hpos hl hh)
  exact H.trans (by exact_mod_cast List.forall_iff_forall_mem.mp hm p hmem)

def cornerBilinearOf (main : Fin 3) (shift : Fin 3 → ℚ) (cross : ℚ) : CornerBilinear :=
  ⟨cornerChartOf main shift,-cross/2⟩

theorem rayBudget_of_bilinear_corner {main : Fin 3} {shift : Fin 3 → ℚ} {cross : ℚ}
    {w : Fin 4 → ℚ} {a : Fin 3 → ℚ} {q x y : ℝ}
    (h : (cornerBilinearOf main shift cross).residual (cornerProfileOf main w a) q x y ≤ 0) :
    RayBudget q (fun i => (w i:ℝ)) (fun j => (a j:ℝ)) (rayPoint main x y)
      (cornerShift main shift x y+(cross:ℝ)*x*y) := by
  let f := cornerChartOf main shift
  have hx (i : Fin 4) : (f.offsets i:ℝ)+(f.horizontal i:ℝ)*x+(f.vertical i:ℝ)*y+((-cross/2:ℚ):ℝ)*x*y =
      (signCenters (rayPoint main x y 0) (rayPoint main x y 1) (rayPoint main x y 2) i-
        (cornerShift main shift x y+(cross:ℝ)*x*y))/2 := by
    fin_cases main <;> fin_cases i <;> simp [f,cornerChartOf,cornerShift,chartHorizontal,chartVertical,
      signCenters,rayPoint,Matrix.cons_val_two,Matrix.cons_val_three] <;> ring
  have hy : (a main:ℝ)+(a (chartHorizontal main):ℝ)*moment q x+(a (chartVertical main):ℝ)*moment q y =
      ∑ j, (a j:ℝ)*moment q (rayPoint main x y j) := by
    fin_cases main <;> simp [Fin.sum_univ_succ,chartHorizontal,chartVertical,rayPoint,moment,
      Matrix.cons_val_two] <;> ring
  change (∑ i,(w i:ℝ)*moment q ((f.offsets i:ℝ)+(f.horizontal i:ℝ)*x+(f.vertical i:ℝ)*y+
    ((-cross/2:ℚ):ℝ)*x*y))-((a main:ℝ)+(a (chartHorizontal main):ℝ)*moment q x+(a (chartVertical main):ℝ)*moment q y) ≤ 0 at h
  simp_rw [hx] at h
  rw [hy] at h
  exact sub_nonpos.mp h

def AdaptiveCornerCheck (main : Fin 3) (profiles : List RayProfile) (q : ℝ) (r : RayRectangle) : Prop :=
  ∀ x y : ℝ, r.horizontal.Contains x → r.vertical.Contains y →
    ∃ h, profiles.Forall (fun p => RayBudget q (fun i => (p.weights i:ℝ))
      (fun j => (p.coefficients j:ℝ)) (rayPoint main x y) h)

theorem adaptiveCornerCheck_of_bilinear {main : Fin 3} {profiles : List RayProfile}
    {q : ℝ} {r : RayRectangle} {shift : Fin 3 → ℚ} {cross : ℚ}
    (valid : ∀ x y : ℝ, r.horizontal.Contains x → r.vertical.Contains y →
      (profiles.map (fun p => cornerProfileOf main p.weights p.coefficients)).Forall
        (fun p => (cornerBilinearOf main shift cross).residual p q x y ≤ 0)) :
    AdaptiveCornerCheck main profiles q r := by
  intro x y hx hy
  refine ⟨cornerShift main shift x y+(cross:ℝ)*x*y,List.forall_iff_forall_mem.mpr ?_⟩
  intro p hmem
  have hm : cornerProfileOf main p.weights p.coefficients ∈
      profiles.map (fun p => cornerProfileOf main p.weights p.coefficients) := List.mem_map_of_mem hmem
  have h := List.forall_iff_forall_mem.mp (valid x y hx hy) _ hm
  exact rayBudget_of_bilinear_corner h

theorem adaptiveCornerCheck_split {main : Fin 3} {profiles : List RayProfile} {q : ℝ}
    (rect : RayRectangle) (axis : Bool)
    (h0 : AdaptiveCornerCheck main profiles q (rect.half axis false))
    (h1 : AdaptiveCornerCheck main profiles q (rect.half axis true)) :
    AdaptiveCornerCheck main profiles q rect := by
  intro x y hx hy
  obtain ⟨side,hx',hy'⟩ := RayRectangle.half_covers hx hy axis
  cases side
  · exact h0 x y hx' hy'
  · exact h1 x y hx' hy'


end HlawkaSchatten.Threshold
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaSeamThinStrip111101Chart0

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(47/100:ℚ), (73/200:ℚ), (27/200:ℚ), (3/100:ℚ)],![(162842627/1000000000:ℚ), (605963/1562500:ℚ), (449341053/1000000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (73/200:ℚ), (31/200:ℚ), (1/100:ℚ)],![(20457649/125000000:ℚ), (36879783/100000000:ℚ), (233770489/500000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (61/160:ℚ), (19/160:ℚ), (3/100:ℚ)],![(145931647/1000000000:ℚ), (101030409/250000000:ℚ), (449946717/1000000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (321/800:ℚ), (19/160:ℚ), (1/100:ℚ)],![(127879251/1000000000:ℚ), (100888539/250000000:ℚ), (468566593/1000000000:ℚ)]⟩,
  ⟨![(389/800:ℚ), (73/200:ℚ), (19/160:ℚ), (3/100:ℚ)],![(29492319/200000000:ℚ), (391526321/1000000000:ℚ), (115253021/250000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (73/200:ℚ), (19/160:ℚ), (21/800:ℚ)],![(143222039/1000000000:ℚ), (388316229/1000000000:ℚ), (117115433/250000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (73/200:ℚ), (27/200:ℚ), (1/100:ℚ)],![(143878479/1000000000:ℚ), (93027313/250000000:ℚ), (484012269/1000000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (61/160:ℚ), (19/160:ℚ), (1/100:ℚ)],![(127816069/1000000000:ℚ), (193786583/500000000:ℚ), (96922153/200000000:ℚ)]⟩
]

private def profiles : List CornerProfile := rayProfiles.map (fun p => cornerProfileOf 0 p.weights p.coefficients)

private theorem hp : profiles.Forall (fun p => p.Nonneg) := by decide +kernel

private theorem qloPos : 0 < qLo := by norm_num [qLo]

private theorem qhiTwo : qHi < 2 := by norm_num [qHi]

private theorem qBounds : (qLo:ℝ) ≤ criticalQ ∧ criticalQ ≤ (qHi:ℝ) :=
  criticalQ_tight_rational_bounds

private theorem qOne : 1 < criticalQ :=
  (show (1:ℝ) < (qLo:ℝ) by norm_num [qLo]).trans_le qBounds.1

private theorem qTwo : criticalQ ≤ 2 :=
  qBounds.2.trans (by norm_num [qHi])

private theorem qloOne : 1 ≤ qLo := by norm_num [qLo]

private def box_root : RayRectangle := RayRectangle.root

private def box_0 : RayRectangle := box_root.half true false

private def box_00 : RayRectangle := box_0.half false false

private def box_000 : RayRectangle := box_00.half true false

private def box_0000 : RayRectangle := box_000.half false false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (11251265/16777216:ℚ) (5308595289695,5308595289721) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (22303167/16777216:ℚ) (15702734519069,15702734519120) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw1,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (14942265/33554432:ℚ) (2774275872968,2774275872995) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (35389383/33554432:ℚ) (10880509822906,10880509822915) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (31719481/33554432:ℚ) (9147220810436,9147220810445) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (16576985/33554432:ℚ) (3270500303564,3270500303591) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (33754663/33554432:ℚ) (10094745179450,10094745179454) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (33354201/33554432:ℚ) (9905584970031,9905584970035) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw8,pw7,pw9]⟩

private def pw10 := cornerPower qLo qHi (4627257/16777216:ℚ) (1298308442899,1298308442920) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (12149959/16777216:ℚ) (5996188787247,5996188787271) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (13015865/16777216:ℚ) (6687485607119,6687485607140) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw12,pw12]⟩

private def pw13 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw14 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def pw17 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw18 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def shift_0000 : Fin 3 → ℚ := ![(6629651/8388608:ℚ), (2938651/8388608:ℚ), (1303931/8388608:ℚ)]

private def mixed_0000 : ℚ := (118897/2097152:ℚ)

private def form_0000 : CornerBilinear := cornerBilinearOf 0 shift_0000 mixed_0000

private theorem check_0000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000) (cross:=mixed_0000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000) (ps:=profiles) box_0000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw16,pw17,pw18] (by decide +kernel) (gx:=gap0Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_0001 : RayRectangle := box_000.half false true

private def pw19 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (9408395/33554432:ℚ) (1332690386706,1332690386727) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (24146037/33554432:ℚ) (5936117263871,5936117263895) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (42962827/33554432:ℚ) (14795667564910,14795667564952) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw19,pw0,![pw20,pw21,pw20,pw22]⟩

private def pw23 := cornerPower qLo qHi (1405479/16777216:ℚ) (196408807979,196408807987) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (6983129/16777216:ℚ) (2492600011088,2492600011114) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (9794087/16777216:ℚ) (4260941810033,4260941810060) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (18182695/16777216:ℚ) (11359938680999,11359938681012) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw19,pw3,![pw23,pw24,pw25,pw26]⟩

private def gap1Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw27 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def pw28 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def pw29 := cornerPower (2-qHi) (2-qLo) (32/41:ℚ) (9022521056363,9022521056390) (by decide +kernel)

private def shift_0001 : Fin 3 → ℚ := ![(12990737/16777216:ℚ), (1335043/4194304:ℚ), (1791171/8388608:ℚ)]

private def mixed_0001 : ℚ := (362517/2097152:ℚ)

private def form_0001 : CornerBilinear := cornerBilinearOf 0 shift_0001 mixed_0001

private theorem check_0001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001) (cross:=mixed_0001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001) (ps:=profiles) box_0001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt3 pt4 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw14,pw27,pw28,pw29] (by decide +kernel) (gx:=gap1Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private theorem check_000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_split box_000 false check_0000 check_0001

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half false false

private def box_00100 : RayRectangle := box_0010.half true false

private def box_001000 : RayRectangle := box_00100.half false false

private def pw30 := cornerPower qLo qHi (8654819/33554432:ℚ) (1167514824435,1167514824455) (by decide +kernel)

private def pw31 := cornerPower qLo qHi (33288221/33554432:ℚ) (9874545844647,9874545844651) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (33820643/33554432:ℚ) (10126037735573,10126037735577) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw30,pw31,pw32,pw30]⟩

private def pw33 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (3020391/8388608:ℚ) (1980926054892,1980926054917) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (7465369/8388608:ℚ) (8312653618791,8312653618804) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (7214695/8388608:ℚ) (7874617276615,7874617276630) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (5117543/8388608:ℚ) (4569009223448,4569009223475) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw33,pw3,![pw34,pw35,pw36,pw37]⟩

private def pw38 := cornerPower qLo qHi (8504059/33554432:ℚ) (1135445792723,1135445792743) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (25050373/33554432:ℚ) (6292332794191,6292332794214) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (33669883/33554432:ℚ) (10054588784044,10054588784048) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (16892667/33554432:ℚ) (3369762390473,3369762390500) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw33,pw13,![pw38,pw39,pw40,pw41]⟩

private def pw42 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw43 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap2Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw43.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw44 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw44.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw45 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def pw46 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def pw47 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def shift_001000 : Fin 3 → ℚ := ![(29381313/16777216:ℚ), (6753485/4194304:ℚ), (4373311/2097152:ℚ)]

private def mixed_001000 : ℚ := (2709941/1048576:ℚ)

private def form_001000 : CornerBilinear := cornerBilinearOf 0 shift_001000 mixed_001000

private theorem check_001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000) (cross:=mixed_001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000) (ps:=profiles) box_001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt6 pt7 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw46,pw27,pw47] (by decide +kernel) (gx:=gap2Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_001001 : RayRectangle := box_00100.half false true

private def pw48 := cornerPower qLo qHi (1462071/8388608:ℚ) (627270658795,627270658810) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (4829385/8388608:ℚ) (4168012848559,4168012848587) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (7753527/8388608:ℚ) (8826919915170,8826919915180) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (5656375/8388608:ℚ) (5354648456606,5354648456632) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw48,pw49,pw50,pw51]⟩

private def gap4Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw52 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def pw53 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def shift_001001 : Fin 3 → ℚ := ![(7125135/8388608:ℚ), (427451/1048576:ℚ), (8833/32768:ℚ)]

private def mixed_001001 : ℚ := (171275/1048576:ℚ)

private def form_001001 : CornerBilinear := cornerBilinearOf 0 shift_001001 mixed_001001

private theorem check_001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001001) (cross:=mixed_001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001001) (ps:=profiles) box_001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt8 pt3 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw52,pw53,pw27,pw28] (by decide +kernel) (gx:=gap4Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private theorem check_00100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100 :=
  adaptiveCornerCheck_split box_00100 false check_001000 check_001001

private def box_00101 : RayRectangle := box_0010.half true true

private def box_001010 : RayRectangle := box_00101.half true false

private def pw54 := cornerPower qLo qHi (6703151/33554432:ℚ) (778690490051,778690490067) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (31045585/33554432:ℚ) (8841123275293,8841123275304) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (36063279/33554432:ℚ) (11210722644078,11210722644090) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw0,pw42,![pw54,pw55,pw56,pw54]⟩

private def pw57 := cornerPower qLo qHi (4191447/33554432:ℚ) (369970592247,369970592258) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (16780073/33554432:ℚ) (3334233058171,3334233058199) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (33551575/33554432:ℚ) (9998650513560,9998650513563) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (20968663/33554432:ℚ) (4746611654086,4746611654113) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw3,pw42,![pw57,pw58,pw59,pw60]⟩

private def pw61 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw62 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap5Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw62.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw62 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw63 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def pw64 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def shift_001010 : Fin 3 → ℚ := ![(17094953/16777216:ℚ), (6171735/8388608:ℚ), (367573/1048576:ℚ)]

private def mixed_001010 : ℚ := (294831/1048576:ℚ)

private def form_001010 : CornerBilinear := cornerBilinearOf 0 shift_001010 mixed_001010

private theorem check_001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001010) (cross:=mixed_001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001010) (ps:=profiles) box_001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt10 pt9 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw63,pw18,pw64,pw15] (by decide +kernel) (gx:=gap0Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_001011 : RayRectangle := box_00101.half true true

private def box_0010110 : RayRectangle := box_001011.half false false

private def pw65 := cornerPower qLo qHi (5231141/33554432:ℚ) (525644379358,525644379372) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (28323291/33554432:ℚ) (7644286741935,7644286741951) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (38785573/33554432:ℚ) (12581324044948,12581324044971) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw0,pw19,![pw65,pw66,pw67,pw65]⟩

private def pw68 := cornerPower qLo qHi (2243481/16777216:ℚ) (412157995455,412157995467) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (12436583/16777216:ℚ) (6221928852668,6221928852691) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (16923545/16777216:ℚ) (10138590876232,10138590876236) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (6437785/16777216:ℚ) (2191199230931,2191199230957) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw33,pw42,![pw68,pw69,pw70,pw71]⟩

private def pw72 := cornerPower qLo qHi (3111851/33554432:ℚ) (230759684879,230759684888) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (22053973/33554432:ℚ) (5141855831616,5141855831642) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (36666283/33554432:ℚ) (11509275657928,11509275657942) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (11500459/33554432:ℚ) (1832050375107,1832050375131) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw33,pw19,![pw72,pw73,pw74,pw75]⟩

private def gap6Cap : ℚ := 4*(pw61.cert.values.hi)

private theorem gap6 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_uniform pw61 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw76 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def pw77 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def pw78 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private def pw79 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def shift_0010110 : Fin 3 → ℚ := ![(13531197/16777216:ℚ), (1037507/2097152:ℚ), (506369/1048576:ℚ)]

private def mixed_0010110 : ℚ := (96899/524288:ℚ)

private def form_0010110 : CornerBilinear := cornerBilinearOf 0 shift_0010110 mixed_0010110

private theorem check_0010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010110) (cross:=mixed_0010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010110) (ps:=profiles) box_0010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt12 pt13 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw76,pw77,pw78,pw79] (by decide +kernel) (gx:=gap2Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_0010111 : RayRectangle := box_001011.half false true

private def pw80 := cornerPower qLo qHi (609743/16777216:ℚ) (52279408190,52279408195) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (7778865/16777216:ℚ) (2957561022165,2957561022192) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (17386959/16777216:ℚ) (10582123778466,10582123778473) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (8998351/16777216:ℚ) (3725438121523,3725438121551) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw3,pw19,![pw80,pw81,pw82,pw83]⟩

private def pw84 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def shift_0010111 : Fin 3 → ℚ := ![(3552993/4194304:ℚ), (2301939/4194304:ℚ), (-4068509/2097152:ℚ)]

private def mixed_0010111 : ℚ := (-798425/262144:ℚ)

private def form_0010111 : CornerBilinear := cornerBilinearOf 0 shift_0010111 mixed_0010111

private theorem check_0010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010111) (cross:=mixed_0010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010111) (ps:=profiles) box_0010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt14 pt11 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw84,pw43,pw64,pw47] (by decide +kernel) (gx:=gap4Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001011 :=
  adaptiveCornerCheck_split box_001011 false check_0010110 check_0010111

private theorem check_00101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101 :=
  adaptiveCornerCheck_split box_00101 true check_001010 check_001011

private theorem check_0010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_split box_0010 true check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half false true

private def box_00110 : RayRectangle := box_0011.half true false

private def box_001100 : RayRectangle := box_00110.half false false

private def pw85 := cornerPower qLo qHi (6472631/33554432:ℚ) (736675738107,736675738123) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (18693193/33554432:ℚ) (3956528338053,3956528338081) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (23249847/33554432:ℚ) (5590726589600,5590726589625) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (31638455/33554432:ℚ) (9110213990181,9110213990190) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw85,pw86,pw87,pw88]⟩

private def pw89 := cornerPower qLo qHi (3222713/33554432:ℚ) (243924747144,243924747154) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (13554503/33554432:ℚ) (2377134126533,2377134126559) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (28388537/33554432:ℚ) (7672215945975,7672215945992) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw89,pw90,pw91,pw91]⟩

private def shift_001100 : Fin 3 → ℚ := ![(892547/1048576:ℚ), (1725045/4194304:ℚ), (550349/2097152:ℚ)]

private def mixed_001100 : ℚ := (19539/131072:ℚ)

private def form_001100 : CornerBilinear := cornerBilinearOf 0 shift_001100 mixed_001100

private theorem check_001100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001100) (cross:=mixed_001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001100) (ps:=profiles) box_001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt3 pt9 pt16 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw63,pw43,pw77,pw17] (by decide +kernel) (gx:=gap3Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_001101 : RayRectangle := box_00110.half false true

private def pw92 := cornerPower qLo qHi (92387/8388608:ℚ) (7879853719,7879853723) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (2004765/8388608:ℚ) (1034535555036,1034535555055) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (6383843/8388608:ℚ) (6486512198622,6486512198644) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (8480995/8388608:ℚ) (10175119514663,10175119514668) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw19,pw13,![pw92,pw93,pw94,pw95]⟩

private def gap7Cap : ℚ := 4*(pw42.cert.values.hi)

private theorem gap7 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_uniform pw42 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw96 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def pw97 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def shift_001101 : Fin 3 → ℚ := ![(7352677/8388608:ℚ), (2149647/4194304:ℚ), (876447/2097152:ℚ)]

private def mixed_001101 : ℚ := (202127/262144:ℚ)

private def form_001101 : CornerBilinear := cornerBilinearOf 0 shift_001101 mixed_001101

private theorem check_001101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001101) (cross:=mixed_001101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001101) (ps:=profiles) box_001101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt17 pt5 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw76,pw96,pw97,pw64] (by decide +kernel) (gx:=gap7Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private theorem check_00110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_split box_00110 false check_001100 check_001101

private def box_00111 : RayRectangle := box_0011.half true true

private def box_001110 : RayRectangle := box_00111.half false false

private def box_0011100 : RayRectangle := box_001110.half true false

private def pw98 := cornerPower qLo qHi (1778853/33554432:ℚ) (95105635573,95105635579) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (10804059/33554432:ℚ) (1659358364341,1659358364364) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (31138981/33554432:ℚ) (8883315912303,8883315912313) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (26944677/33554432:ℚ) (7063007555974,7063007555993) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw13,pw42,![pw98,pw99,pw100,pw101]⟩

private def pw102 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def pw103 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def shift_0011100 : Fin 3 → ℚ := ![(932037/1048576:ℚ), (1994687/4194304:ℚ), (866269/2097152:ℚ)]

private def mixed_0011100 : ℚ := (212977/524288:ℚ)

private def form_0011100 : CornerBilinear := cornerBilinearOf 0 shift_0011100 mixed_0011100

private theorem check_0011100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011100) (cross:=mixed_0011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011100) (ps:=profiles) box_0011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt11 pt17 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw103,pw18,pw97] (by decide +kernel) (gx:=gap3Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_0011101 : RayRectangle := box_001110.half true true

private def box_00111010 : RayRectangle := box_0011101.half true false

private def pw104 := cornerPower qLo qHi (2103169/33554432:ℚ) (124018676137,124018676144) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (16771199/33554432:ℚ) (3331438756194,3331438756222) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (33560449/33554432:ℚ) (10002842312911,10002842312914) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (18880385/33554432:ℚ) (4019508743740,4019508743767) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw3,pw61,![pw104,pw105,pw106,pw107]⟩

private def pw108 := cornerPower qLo qHi (282605/8388608:ℚ) (46358222402,46358222407) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (2338835/8388608:ℚ) (1320798751346,1320798751367) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (8146925/8388608:ℚ) (9547222139048,9547222139054) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (6574061/8388608:ℚ) (6795508169500,6795508169521) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw13,pw61,![pw108,pw109,pw110,pw111]⟩

private def pw112 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw113 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap8Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw113.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw113 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw114 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def pw115 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def shift_00111010 : Fin 3 → ℚ := ![(17726299/16777216:ℚ), (582675/524288:ℚ), (459997/262144:ℚ)]

private def mixed_00111010 : ℚ := (1439845/262144:ℚ)

private def form_00111010 : CornerBilinear := cornerBilinearOf 0 shift_00111010 mixed_00111010

private theorem check_00111010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111010) (cross:=mixed_00111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111010) (ps:=profiles) box_00111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt20 pt19 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw114,pw27,pw115] (by decide +kernel) (gx:=gap3Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private def box_00111011 : RayRectangle := box_0011101.half true true

private def pw116 := cornerPower qLo qHi (1259/33554432:ℚ) (966924,966927) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (8389867/33554432:ℚ) (1111375431930,1111375431950) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (33553173/33554432:ℚ) (9999405310781,9999405310784) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (25164565/33554432:ℚ) (6337855748824,6337855748846) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw13,pw19,![pw116,pw117,pw118,pw119]⟩

private def gap9Cap : ℚ := 4*(pw112.cert.values.hi)

private theorem gap9 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_uniform pw112 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw120 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def shift_00111011 : Fin 3 → ℚ := ![(3888803/4194304:ℚ), (2973559/4194304:ℚ), (-331099/1048576:ℚ)]

private def mixed_00111011 : ℚ := (-61999/65536:ℚ)

private def form_00111011 : CornerBilinear := cornerBilinearOf 0 shift_00111011 mixed_00111011

private theorem check_00111011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111011) (cross:=mixed_00111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111011) (ps:=profiles) box_00111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt15 pt21 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw14,pw46,pw115] (by decide +kernel) (gx:=gap3Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private theorem check_0011101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011101 :=
  adaptiveCornerCheck_split box_0011101 true check_00111010 check_00111011

private theorem check_001110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001110 :=
  adaptiveCornerCheck_split box_001110 true check_0011100 check_0011101

private def box_001111 : RayRectangle := box_00111.half false true

private def box_0011110 : RayRectangle := box_001111.half true false

private def pw121 := cornerPower qLo qHi (196783/33554432:ℚ) (2902287430,2902287433) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (4391087/33554432:ℚ) (398287087347,398287087359) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (29163345/33554432:ℚ) (8006742890600,8006742890615) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (33357649/33554432:ℚ) (9907208009068,9907208009071) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw19,pw42,![pw121,pw122,pw123,pw124]⟩

private def shift_0011110 : Fin 3 → ℚ := ![(8007051/8388608:ℚ), (3096197/4194304:ℚ), (1530821/2097152:ℚ)]

private def mixed_0011110 : ℚ := (877529/524288:ℚ)

private def form_0011110 : CornerBilinear := cornerBilinearOf 0 shift_0011110 mixed_0011110

private theorem check_0011110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011110) (cross:=mixed_0011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011110) (ps:=profiles) box_0011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt19 pt18 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw79,pw77,pw27] (by decide +kernel) (gx:=gap7Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_0011111 : RayRectangle := box_001111.half true true

private def box_00111110 : RayRectangle := box_0011111.half false false

private def box_001111100 : RayRectangle := box_00111110.half true false

private def pw125 := cornerPower qLo qHi (697859/33554432:ℚ) (21583470284,21583470288) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (7690749/33554432:ℚ) (968212541531,968212541549) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (30057987/33554432:ℚ) (8399523377818,8399523377830) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw42,pw42,![pw125,pw126,pw127,pw127]⟩

private def pw128 := cornerPower qLo qHi (102055/16777216:ℚ) (3075419784,3075419787) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (3043673/16777216:ℚ) (668394058810,668394058825) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (15830695/16777216:ℚ) (9120683421879,9120683421888) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (14782119/16777216:ℚ) (8181890952982,8181890952996) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw42,pw61,![pw128,pw129,pw130,pw131]⟩

private def pw132 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def shift_001111100 : Fin 3 → ℚ := ![(15715951/16777216:ℚ), (662763/1048576:ℚ), (709511/1048576:ℚ)]

private def mixed_001111100 : ℚ := (38671/32768:ℚ)

private def form_001111100 : CornerBilinear := cornerBilinearOf 0 shift_001111100 mixed_001111100

private theorem check_001111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111100) (cross:=mixed_001111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111100) (ps:=profiles) box_001111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt21 pt24 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw113,pw132,pw18,pw53] (by decide +kernel) (gx:=gap5Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private def box_001111101 : RayRectangle := box_00111110.half true true

private def pw133 := cornerPower qLo qHi (185635/33554432:ℚ) (2646043275,2646043278) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (4379939/33554432:ℚ) (396685622464,396685622476) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (33368797/33554432:ℚ) (9912456255811,9912456255815) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (29174493/33554432:ℚ) (8011594468952,8011594468967) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw42,pw19,![pw133,pw134,pw135,pw136]⟩

private def shift_001111101 : Fin 3 → ℚ := ![(16407205/16777216:ℚ), (239097/262144:ℚ), (1400765/1048576:ℚ)]

private def mixed_001111101 : ℚ := (370967/65536:ℚ)

private def form_001111101 : CornerBilinear := cornerBilinearOf 0 shift_001111101 mixed_001111101

private theorem check_001111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111101) (cross:=mixed_001111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111101) (ps:=profiles) box_001111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt22 pt25 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw113,pw63,pw18,pw53] (by decide +kernel) (gx:=gap5Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private theorem check_00111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111110 :=
  adaptiveCornerCheck_split box_00111110 true check_001111100 check_001111101

private def box_00111111 : RayRectangle := box_0011111.half false true

private def box_001111110 : RayRectangle := box_00111111.half true false

private def pw137 := cornerPower qLo qHi (773467/33554432:ℚ) (25405518077,25405518081) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (2870619/33554432:ℚ) (203056883926,203056883934) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (30683813/33554432:ℚ) (8678389980227,8678389980238) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (32780965/33554432:ℚ) (9637119631170,9637119631176) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw19,pw61,![pw137,pw138,pw139,pw140]⟩

private def pw141 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def shift_001111110 : Fin 3 → ℚ := ![(15427065/16777216:ℚ), (32395/65536:ℚ), (117973/262144:ℚ)]

private def mixed_001111110 : ℚ := (-82935/131072:ℚ)

private def form_001111110 : CornerBilinear := cornerBilinearOf 0 shift_001111110 mixed_001111110

private theorem check_001111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111110) (cross:=mixed_001111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111110) (ps:=profiles) box_001111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt25 pt23 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw141,pw44,pw17,pw18] (by decide +kernel) (gx:=gap6Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private def box_001111111 : RayRectangle := box_00111111.half true true

private def box_0011111110 : RayRectangle := box_001111111.half false false

private def pw142 := cornerPower qLo qHi (1679/4194304:ℚ) (41201858,41201861) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (525967/4194304:ℚ) (372252035854,372252035865) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (3930481/4194304:ℚ) (9021558001975,9021558001984) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw61,pw61,![pw142,pw143,pw144,pw144]⟩

private def pw145 := cornerPower qLo qHi (461561/33554432:ℚ) (11208806188,11208806192) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (2558713/33554432:ℚ) (169216431878,169216431886) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (33092871/33554432:ℚ) (9782857891748,9782857891752) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (30995719/33554432:ℚ) (8818626151269,8818626151279) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw61,pw19,![pw145,pw146,pw147,pw148]⟩

private def shift_0011111110 : Fin 3 → ℚ := ![(16039729/16777216:ℚ), (386325/524288:ℚ), (542063/1048576:ℚ)]

private def mixed_0011111110 : ℚ := (-3649/4096:ℚ)

private def form_0011111110 : CornerBilinear := cornerBilinearOf 0 shift_0011111110 mixed_0011111110

private theorem check_0011111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011111110) (cross:=mixed_0011111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011111110) (ps:=profiles) box_0011111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt26 pt28 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw141,pw102,pw18,pw77] (by decide +kernel) (gx:=gap8Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_0011111111 : RayRectangle := box_001111111.half false true

private def box_00111111110 : RayRectangle := box_0011111111.half true false

private def pw149 := cornerPower qLo qHi (22375/4194304:ℚ) (2497719748,2497719752) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (415591/4194304:ℚ) (256275755529,256275755539) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (4040857/4194304:ℚ) (9426383980573,9426383980580) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (3909785/4194304:ℚ) (8946383353502,8946383353512) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw61,pw112,![pw149,pw150,pw151,pw152]⟩

private def pw153 := cornerPower qLo qHi (581943/16777216:ℚ) (48552234140,48552234144) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (1106231/16777216:ℚ) (134387501220,134387501227) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (15670985/16777216:ℚ) (8975273741890,8975273741900) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (16195273/16777216:ℚ) (9455836470587,9455836470593) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw19,pw112,![pw153,pw154,pw155,pw156]⟩

private def pw157 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def gap10Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw141.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw141 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00111111110 : Fin 3 → ℚ := ![(15222911/16777216:ℚ), (-161161/1048576:ℚ), (133869/524288:ℚ)]

private def mixed_00111111110 : ℚ := (-224851/32768:ℚ)

private def form_00111111110 : CornerBilinear := cornerBilinearOf 0 shift_00111111110 mixed_00111111110

private theorem check_00111111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111111110) (cross:=mixed_00111111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111111110) (ps:=profiles) box_00111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt30 pt27 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw113,pw84,pw17,pw18] (by decide +kernel) (gx:=gap9Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_00111111111 : RayRectangle := box_0011111111.half true true

private def box_001111111110 : RayRectangle := box_00111111111.half false false

private def pw158 := cornerPower qLo qHi (704921/33554432:ℚ) (21930672126,21930672129) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (2802073/33554432:ℚ) (195425745399,195425745407) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (31800935/33554432:ℚ) (9184478888509,9184478888517) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw112,pw112,![pw158,pw159,pw160,pw160]⟩

private def pw161 := cornerPower qLo qHi (823071/33554432:ℚ) (28035927482,28035927486) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (1871647/33554432:ℚ) (103088062415,103088062422) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (32731361/33554432:ℚ) (9614016602716,9614016602722) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (31682785/33554432:ℚ) (9130453870498,9130453870506) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw112,pw19,![pw161,pw162,pw163,pw164]⟩

private def gap11Cap : ℚ := 4*(pw157.cert.values.hi)

private theorem gap11 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_uniform pw157 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_001111111110 : Fin 3 → ℚ := ![(15592635/16777216:ℚ), (81389/262144:ℚ), (570549/524288:ℚ)]

private def mixed_001111111110 : ℚ := (164411/16384:ℚ)

private def form_001111111110 : CornerBilinear := cornerBilinearOf 0 shift_001111111110 mixed_001111111110

private theorem check_001111111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111111110) (cross:=mixed_001111111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111111110) (ps:=profiles) box_001111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt29 pt32 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw141,pw62,pw18,pw17] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_001111111111 : RayRectangle := box_00111111111.half false true

private def pw165 := cornerPower qLo qHi (1618645/33554432:ℚ) (81891927870,81891927875) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (31935787/33554432:ℚ) (9246284656480,9246284656488) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw19,pw19,![pw165,pw165,pw166,pw166]⟩

private def shift_001111111111 : Fin 3 → ℚ := ![(15158571/16777216:ℚ), (-135643/262144:ℚ), (69529/524288:ℚ)]

private def mixed_001111111111 : ℚ := (-336609/16384:ℚ)

private def form_001111111111 : CornerBilinear := cornerBilinearOf 0 shift_001111111111 mixed_001111111111

private theorem check_001111111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111111111) (cross:=mixed_001111111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111111111) (ps:=profiles) box_001111111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt33 pt31 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw113,pw120,pw18,pw17] (by decide +kernel) (gx:=gap11Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private theorem check_00111111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111111111 :=
  adaptiveCornerCheck_split box_00111111111 false check_001111111110 check_001111111111

private theorem check_0011111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111111 :=
  adaptiveCornerCheck_split box_0011111111 true check_00111111110 check_00111111111

private theorem check_001111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111111 :=
  adaptiveCornerCheck_split box_001111111 false check_0011111110 check_0011111111

private theorem check_00111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111111 :=
  adaptiveCornerCheck_split box_00111111 true check_001111110 check_001111111

private theorem check_0011111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111 :=
  adaptiveCornerCheck_split box_0011111 false check_00111110 check_00111111

private theorem check_001111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111 :=
  adaptiveCornerCheck_split box_001111 true check_0011110 check_0011111

private theorem check_00111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111 :=
  adaptiveCornerCheck_split box_00111 false check_001110 check_001111

private theorem check_0011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011 :=
  adaptiveCornerCheck_split box_0011 true check_00110 check_00111

private theorem check_001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001 :=
  adaptiveCornerCheck_split box_001 false check_0010 check_0011

private theorem check_00 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_split box_00 true check_000 check_001

private def box_01 : RayRectangle := box_0.half false true

private def box_010 : RayRectangle := box_01.half true false

private def pw167 := cornerPower qLo qHi (87871/16777216:ℚ) (2426049861,2426049864) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (33466561/16777216:ℚ) (29875576322498,29875576322721) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw167,pw167,pw167,pw168]⟩

private def pw169 := cornerPower qLo qHi (4857257/16777216:ℚ) (1402067808994,1402067809015) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (3531351/16777216:ℚ) (845922640891,845922640909) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (28697175/16777216:ℚ) (23414520572836,23414520572973) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw169,pw170,pw170,pw171]⟩

private def gap12Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap12 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw172 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def pw173 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (by decide +kernel)

private def shift_010 : Fin 3 → ℚ := ![(12990737/16777216:ℚ), (1310409/16777216:ℚ), (1791171/8388608:ℚ)]

private def mixed_010 : ℚ := (-2941335/8388608:ℚ)

private def form_010 : CornerBilinear := cornerBilinearOf 0 shift_010 mixed_010

private theorem check_010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010) (cross:=mixed_010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010) (ps:=profiles) box_010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt5 pt35 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw172,pw43,pw103,pw173] (by decide +kernel) (gx:=gap12Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def pw174 := cornerPower qLo qHi (1074523/33554432:ℚ) (42777891588,42777891593) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (15702693/33554432:ℚ) (3001357994128,3001357994155) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (49257125/33554432:ℚ) (18375688896874,18375688896952) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw174,pw174,pw175,pw176]⟩

private def pw177 := cornerPower qLo qHi (6524373/33554432:ℚ) (746031320683,746031320699) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (1864235/33554432:ℚ) (102441760804,102441760810) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (18641451/33554432:ℚ) (3939184663240,3939184663267) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (43807275/33554432:ℚ) (15259238759068,15259238759114) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw177,pw178,pw179,pw180]⟩

private def gap13Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap13 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw181 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def pw182 := cornerPower (2-qHi) (2-qLo) (32/47:ℚ) (8525313722457,8525313722495) (by decide +kernel)

private def shift_01100 : Fin 3 → ℚ := ![(7352677/8388608:ℚ), (-1513753/8388608:ℚ), (876447/2097152:ℚ)]

private def mixed_01100 : ℚ := (-376055/262144:ℚ)

private def form_01100 : CornerBilinear := cornerBilinearOf 0 shift_01100 mixed_01100

private theorem check_01100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100) (cross:=mixed_01100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100) (ps:=profiles) box_01100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt18 pt37 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw76,pw181,pw28,pw182] (by decide +kernel) (gx:=gap13Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_01101 : RayRectangle := box_0110.half true true

private def box_011010 : RayRectangle := box_01101.half false false

private def box_0110100 : RayRectangle := box_011010.half true false

private def pw183 := cornerPower qLo qHi (170343/4194304:ℚ) (62342645479,62342645484) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (2975385/4194304:ℚ) (5803040027762,5803040027786) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (5072537/4194304:ℚ) (13516459092770,13516459092801) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw183,pw183,pw184,pw185]⟩

private def pw186 := cornerPower qLo qHi (1030839/8388608:ℚ) (360489927097,360489927108) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (17737/8388608:ℚ) (576138468,576138471) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (6309193/8388608:ℚ) (6366703728105,6366703728127) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (9454921/8388608:ℚ) (12088358685572,12088358685590) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw13,pw42,![pw186,pw187,pw188,pw189]⟩

private def gap14Cap : ℚ := 4*(pw42.cert.values.hi)

private theorem gap14 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_uniform pw42 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw190 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (by decide +kernel)

private def shift_0110100 : Fin 3 → ℚ := ![(8007051/8388608:ℚ), (-963275/2097152:ℚ), (1530821/2097152:ℚ)]

private def mixed_0110100 : ℚ := (-2194281/524288:ℚ)

private def form_0110100 : CornerBilinear := cornerBilinearOf 0 shift_0110100 mixed_0110100

private theorem check_0110100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110100) (cross:=mixed_0110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110100) (ps:=profiles) box_0110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt23 pt39 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw44,pw97,pw190] (by decide +kernel) (gx:=gap14Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_0110101 : RayRectangle := box_011010.half true true

private def pw191 := cornerPower qLo qHi (848999/4194304:ℚ) (795111334868,795111334885) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (199577/4194304:ℚ) (80132514845,80132514851) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (3345305/4194304:ℚ) (6987444158679,6987444158698) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (4393881/4194304:ℚ) (10764598471074,10764598471082) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw13,pw19,![pw191,pw192,pw193,pw194]⟩

private def shift_0110101 : Fin 3 → ℚ := ![(15158571/16777216:ℚ), (-979043/4194304:ℚ), (337645/1048576:ℚ)]

private def mixed_0110101 : ℚ := (-623387/262144:ℚ)

private def form_0110101 : CornerBilinear := cornerBilinearOf 0 shift_0110101 mixed_0110101

private theorem check_0110101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110101) (cross:=mixed_0110101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110101) (ps:=profiles) box_0110101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt34 pt40 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw76,pw84,pw17,pw78] (by decide +kernel) (gx:=gap14Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_011010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011010 :=
  adaptiveCornerCheck_split box_011010 true check_0110100 check_0110101

private def box_011011 : RayRectangle := box_01101.half false true

private def pw195 := cornerPower qLo qHi (2734549/8388608:ℚ) (1692129562739,1692129562762) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (1459755/8388608:ℚ) (625696520969,625696520984) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (5654059/8388608:ℚ) (5351173908727,5351173908752) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (9848363/8388608:ℚ) (12895283996482,12895283996507) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw3,pw19,![pw195,pw196,pw197,pw198]⟩

private def gap15Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw44.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw199 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (by decide +kernel)

private def shift_011011 : Fin 3 → ℚ := ![(3532857/4194304:ℚ), (12025/1048576:ℚ), (-2250369/4194304:ℚ)]

private def mixed_011011 : ℚ := (1015425/1048576:ℚ)

private def form_011011 : CornerBilinear := cornerBilinearOf 0 shift_011011 mixed_011011

private theorem check_011011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011011) (cross:=mixed_011011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011011) (ps:=profiles) box_011011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt41 pt38 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw132,pw102,pw115,pw199] (by decide +kernel) (gx:=gap15Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private theorem check_01101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01101 :=
  adaptiveCornerCheck_split box_01101 false check_011010 check_011011

private theorem check_0110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_split box_0110 true check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half false true

private def pw200 := cornerPower qLo qHi (4510257/8388608:ℚ) (3739991861184,3739991861212) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (3878351/8388608:ℚ) (2944216506413,2944216506441) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (12266959/8388608:ℚ) (18263891865890,18263891865967) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw0,pw19,![pw200,pw201,pw201,pw202]⟩

private def gap16Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw203 := cornerPower (2-qHi) (2-qLo) (32/55:ℚ) (7986893704408,7986893704457) (by decide +kernel)

private def shift_0111 : Fin 3 → ℚ := ![(3235463/4194304:ℚ), (80361/524288:ℚ), (-23533/65536:ℚ)]

private def mixed_0111 : ℚ := (1537159/4194304:ℚ)

private def form_0111 : CornerBilinear := cornerBilinearOf 0 shift_0111 mixed_0111

private theorem check_0111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0111) (cross:=mixed_0111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0111) (ps:=profiles) box_0111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt42 pt36 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw45,pw15,pw203] (by decide +kernel) (gx:=gap16Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private theorem check_011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 false check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 true check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half true true

private def box_10 : RayRectangle := box_1.half false false

private def box_100 : RayRectangle := box_10.half true false

private def box_1000 : RayRectangle := box_100.half false false

private def pw204 := cornerPower qLo qHi (507659/33554432:ℚ) (13034261797,13034261801) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (16269557/33554432:ℚ) (3174890411052,3174890411079) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (50839307/33554432:ℚ) (19319952570357,19319952570445) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw204,pw205,pw206,pw204]⟩

private def pw207 := cornerPower qLo qHi (2815887/33554432:ℚ) (196954951815,196954951823) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (47515761/33554432:ℚ) (17356753413785,17356753413853) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (13961329/33554432:ℚ) (2491205873913,2491205873939) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw207,pw207,pw208,pw209]⟩

private def pw210 := cornerPower (2-qHi) (2-qLo) (32/49:ℚ) (8379130004937,8379130004978) (by decide +kernel)

private def shift_1000 : Fin 3 → ℚ := ![(13985047/16777216:ℚ), (4376953/8388608:ℚ), (78771/131072:ℚ)]

private def mixed_1000 : ℚ := (688109/4194304:ℚ)

private def form_1000 : CornerBilinear := cornerBilinearOf 0 shift_1000 mixed_1000

private theorem check_1000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1000) (cross:=mixed_1000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1000) (ps:=profiles) box_1000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt44 pt15 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw84,pw97,pw210,pw96] (by decide +kernel) (gx:=gap0Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_1001 : RayRectangle := box_100.half false true

private def box_10010 : RayRectangle := box_1001.half true false

private def box_100100 : RayRectangle := box_10010.half false false

private def pw211 := cornerPower qLo qHi (140441/33554432:ℚ) (1700409242,1700409245) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (8529049/33554432:ℚ) (1140738749482,1140738749502) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (41802599/33554432:ℚ) (14167396469336,14167396469372) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (16636775/33554432:ℚ) (3289216339577,3289216339605) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw211,pw212,pw213,pw214]⟩

private def pw215 := cornerPower qLo qHi (1201281/16777216:ℚ) (153143514077,153143514084) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (19770239/16777216:ℚ) (12971648860647,12971648860672) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (11381631/16777216:ℚ) (5406415491358,5406415491383) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw215,pw215,pw216,pw217]⟩

private def pw218 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (by decide +kernel)

private def shift_100100 : Fin 3 → ℚ := ![(3888803/4194304:ℚ), (2973559/4194304:ℚ), (751625/4194304:ℚ)]

private def mixed_100100 : ℚ := (-32543/32768:ℚ)

private def form_100100 : CornerBilinear := cornerBilinearOf 0 shift_100100 mixed_100100

private theorem check_100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100100) (cross:=mixed_100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100100) (ps:=profiles) box_100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt46 pt22 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw45,pw218,pw43] (by decide +kernel) (gx:=gap3Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_100101 : RayRectangle := box_10010.half false true

private def box_1001010 : RayRectangle := box_100101.half true false

private def box_10010100 : RayRectangle := box_1001010.half false false

private def box_100101000 : RayRectangle := box_10010100.half true false

private def box_1001010000 : RayRectangle := box_100101000.half true false

private def pw219 := cornerPower qLo qHi (91667/33554432:ℚ) (864749234,864749237) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (7431699/33554432:ℚ) (917034401076,917034401093) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (34511341/33554432:ℚ) (10455756780007,10455756780013) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (25074157/33554432:ℚ) (6301804363547,6301804363569) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw13,pw112,![pw219,pw220,pw221,pw222]⟩

private def pw223 := cornerPower qLo qHi (234109/8388608:ℚ) (34398340906,34398340910) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (1020541/8388608:ℚ) (354798756556,354798756567) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (8416643/8388608:ℚ) (10053021714079,10053021714082) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (7105923/8388608:ℚ) (7687279975006,7687279975023) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw42,pw112,![pw223,pw224,pw225,pw226]⟩

private def gap17Cap : ℚ := 4*(pw157.cert.values.hi)

private theorem gap17 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_uniform pw157 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_1001010000 : Fin 3 → ℚ := ![(16407205/16777216:ℚ), (239097/262144:ℚ), (-443453/262144:ℚ)]

private def mixed_1001010000 : ℚ := (-660393/65536:ℚ)

private def form_1001010000 : CornerBilinear := cornerBilinearOf 0 shift_1001010000 mixed_1001010000

private theorem check_1001010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010000) (cross:=mixed_1001010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010000) (ps:=profiles) box_1001010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt48 pt26 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw141,pw63,pw27,pw97] (by decide +kernel) (gx:=gap5Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_1001010001 : RayRectangle := box_100101000.half true true

private def pw227 := cornerPower qLo qHi (16699/2097152:ℚ) (4712590348,4712590352) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (409915/2097152:ℚ) (752251164854,752251164871) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (2211525/2097152:ℚ) (10878081713525,10878081713534) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (1556165/2097152:ℚ) (6232031615594,6232031615617) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw13,pw61,![pw227,pw228,pw229,pw230]⟩

private def pw231 := cornerPower qLo qHi (1307137/33554432:ℚ) (58359052283,58359052288) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (3404289/33554432:ℚ) (266063661724,266063661734) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (34344447/33554432:ℚ) (10375729467483,10375729467489) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (28052991/33554432:ℚ) (7528983170946,7528983170963) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw42,pw61,![pw231,pw232,pw233,pw234]⟩

private def gap18Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw141.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw141 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001010001 : Fin 3 → ℚ := ![(1945237/2097152:ℚ), (1447567/2097152:ℚ), (-41597/524288:ℚ)]

private def mixed_1001010001 : ℚ := (-12199/4096:ℚ)

private def form_1001010001 : CornerBilinear := cornerBilinearOf 0 shift_1001010001 mixed_1001010001

private theorem check_1001010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010001) (cross:=mixed_1001010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010001) (ps:=profiles) box_1001010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt48 pt50 pt49 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw113,pw44,pw46,pw97] (by decide +kernel) (gx:=gap5Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private theorem check_100101000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101000 :=
  adaptiveCornerCheck_split box_100101000 true check_1001010000 check_1001010001

private def box_100101001 : RayRectangle := box_10010100.half true true

private def pw235 := cornerPower qLo qHi (397053/16777216:ℚ) (26488342146,26488342150) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (2494205/16777216:ℚ) (487514409836,487514409849) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (18477315/16777216:ℚ) (11653060209317,11653060209332) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (12185859/16777216:ℚ) (6024294132890,6024294132913) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw13,pw42,![pw235,pw236,pw237,pw238]⟩

private def pw239 := cornerPower qLo qHi (1095185/16777216:ℚ) (132266870208,132266870215) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (17779183/16777216:ℚ) (10962969944233,10962969944243) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (13584879/16777216:ℚ) (7156749311606,7156749311626) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw42,pw42,![pw239,pw239,pw240,pw241]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw113.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw113 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw242 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def pw243 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def shift_100101001 : Fin 3 → ℚ := ![(7834835/8388608:ℚ), (706755/1048576:ℚ), (-23871/131072:ℚ)]

private def mixed_100101001 : ℚ := (-356311/131072:ℚ)

private def form_100101001 : CornerBilinear := cornerBilinearOf 0 shift_100101001 mixed_100101001

private theorem check_100101001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101001) (cross:=mixed_100101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101001) (ps:=profiles) box_100101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt50 pt52 pt51 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw76,pw242,pw243] (by decide +kernel) (gx:=gap5Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private theorem check_10010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010100 :=
  adaptiveCornerCheck_split box_10010100 true check_100101000 check_100101001

private def box_10010101 : RayRectangle := box_1001010.half false true

private def box_100101010 : RayRectangle := box_10010101.half true false

private def box_1001010100 : RayRectangle := box_100101010.half false false

private def box_10010101000 : RayRectangle := box_1001010100.half true false

private def box_100101010000 : RayRectangle := box_10010101000.half true false

private def pw244 := cornerPower qLo qHi (355277/16777216:ℚ) (22209080934,22209080938) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (2190285/16777216:ℚ) (396776205120,396776205131) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (16684083/16777216:ℚ) (9912159166736,9912159166739) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (14324787/16777216:ℚ) (7784330971167,7784330971183) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw42,pw157,![pw244,pw245,pw246,pw247]⟩

private def pw248 := cornerPower qLo qHi (743505/33554432:ℚ) (23863461169,23863461173) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (2316369/33554432:ℚ) (144527413583,144527413590) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (33335215/33554432:ℚ) (9896649657695,9896649657699) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (30713775/33554432:ℚ) (8691825164467,8691825164478) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw61,pw157,![pw248,pw249,pw250,pw251]⟩

private def pw252 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def gap20Cap : ℚ := 4*(pw252.cert.values.hi)

private theorem gap20 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_uniform pw252 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_100101010000 : Fin 3 → ℚ := ![(16039729/16777216:ℚ), (386325/524288:ℚ), (223175/262144:ℚ)]

private def mixed_100101010000 : ℚ := (242975/16384:ℚ)

private def form_100101010000 : CornerBilinear := cornerBilinearOf 0 shift_100101010000 mixed_100101010000

private theorem check_100101010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010000) (cross:=mixed_100101010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010000) (ps:=profiles) box_100101010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt54 pt29 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw141,pw84,pw18,pw77] (by decide +kernel) (gx:=gap8Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_100101010001 : RayRectangle := box_10010101000.half true true

private def pw253 := cornerPower qLo qHi (1260919/33554432:ℚ) (55122518896,55122518901) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (2309495/33554432:ℚ) (143848219745,143848219752) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (33342089/33554432:ℚ) (9899884399691,9899884399695) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (30196361/33554432:ℚ) (8460892827966,8460892827979) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw61,pw112,![pw253,pw254,pw255,pw256]⟩

private def pw257 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (by decide +kernel)

private def gap21Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (1/32:ℚ) pw257.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw257 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100101010001 : Fin 3 → ℚ := ![(8404853/8388608:ℚ), (1307157/1048576:ℚ), (-273401/131072:ℚ)]

private def mixed_100101010001 : ℚ := (-72883/4096:ℚ)

private def form_100101010001 : CornerBilinear := cornerBilinearOf 0 shift_100101010001 mixed_100101010001

private theorem check_100101010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010001) (cross:=mixed_100101010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010001) (ps:=profiles) box_100101010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt54 pt49 pt55 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw113,pw84,pw27,pw77] (by decide +kernel) (gx:=gap8Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_10010101000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101000 :=
  adaptiveCornerCheck_split box_10010101000 true check_100101010000 check_100101010001

private def box_10010101001 : RayRectangle := box_1001010100.half true true

private def pw258 := cornerPower qLo qHi (2083065/33554432:ℚ) (122144989890,122144989897) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (33568519/33554432:ℚ) (10006654890830,10006654890833) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (29374215/33554432:ℚ) (8098696527650,8098696527665) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw61,pw61,![pw258,pw258,pw259,pw260]⟩

private def shift_10010101001 : Fin 3 → ℚ := ![(16465405/16777216:ℚ), (587769/524288:ℚ), (-749303/524288:ℚ)]

private def mixed_10010101001 : ℚ := (-451445/32768:ℚ)

private def form_10010101001 : CornerBilinear := cornerBilinearOf 0 shift_10010101001 mixed_10010101001

private theorem check_10010101001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101001) (cross:=mixed_10010101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101001) (ps:=profiles) box_10010101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt49 pt51 pt56 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw113,pw62,pw27,pw53] (by decide +kernel) (gx:=gap8Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private theorem check_1001010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010100 :=
  adaptiveCornerCheck_split box_1001010100 true check_10010101000 check_10010101001

private def box_1001010101 : RayRectangle := box_100101010.half false true

private def box_10010101010 : RayRectangle := box_1001010101.half true false

private def box_100101010100 : RayRectangle := box_10010101010.half false false

private def box_1001010101000 : RayRectangle := box_100101010100.half true false

private def pw261 := cornerPower qLo qHi (517195/16777216:ℚ) (40273346838,40273346843) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (779339/16777216:ℚ) (77135679734,77135679739) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (16522165/16777216:ℚ) (9760124061516,9760124061521) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (15735733/16777216:ℚ) (9034120286170,9034120286179) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw112,pw157,![pw261,pw262,pw263,pw264]⟩

private def shift_1001010101000 : Fin 3 → ℚ := ![(15592635/16777216:ℚ), (81389/262144:ℚ), (60725/131072:ℚ)]

private def mixed_1001010101000 : ℚ := (70625/8192:ℚ)

private def form_1001010101000 : CornerBilinear := cornerBilinearOf 0 shift_1001010101000 mixed_1001010101000

private theorem check_1001010101000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101000) (cross:=mixed_1001010101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101000) (ps:=profiles) box_1001010101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt55 pt33 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw141,pw120,pw18,pw17] (by decide +kernel) (gx:=gap10Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_1001010101001 : RayRectangle := box_100101010100.half true true

private def pw265 := cornerPower qLo qHi (1262547/33554432:ℚ) (55235363085,55235363090) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (33340461/33554432:ℚ) (9899118266096,9899118266100) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (31243309/33554432:ℚ) (8930534800417,8930534800427) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw112,pw112,![pw265,pw265,pw266,pw267]⟩

private def shift_1001010101001 : Fin 3 → ℚ := ![(15390841/16777216:ℚ), (-27927/262144:ℚ), (80811/65536:ℚ)]

private def mixed_1001010101001 : ℚ := (289257/8192:ℚ)

private def form_1001010101001 : CornerBilinear := cornerBilinearOf 0 shift_1001010101001 mixed_1001010101001

private theorem check_1001010101001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101001) (cross:=mixed_1001010101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101001) (ps:=profiles) box_1001010101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt55 pt56 pt58 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw113,pw120,pw18,pw17] (by decide +kernel) (gx:=gap10Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_100101010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010100 :=
  adaptiveCornerCheck_split box_100101010100 true check_1001010101000 check_1001010101001

private def box_100101010101 : RayRectangle := box_10010101010.half false true

private def box_1001010101010 : RayRectangle := box_100101010101.half true false

private def pw268 := cornerPower qLo qHi (1859425/33554432:ℚ) (102023148040,102023148046) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (1335137/33554432:ℚ) (60352792852,60352792857) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (32219295/33554432:ℚ) (9376721039301,9376721039308) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (31695007/33554432:ℚ) (9136037020325,9136037020333) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw19,pw157,![pw268,pw269,pw270,pw271]⟩

private def shift_1001010101010 : Fin 3 → ℚ := ![(15158571/16777216:ℚ), (-135643/262144:ℚ), (5341/65536:ℚ)]

private def mixed_1001010101010 : ℚ := (-29461/8192:ℚ)

private def form_1001010101010 : CornerBilinear := cornerBilinearOf 0 shift_1001010101010 mixed_1001010101010

private theorem check_1001010101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101010) (cross:=mixed_1001010101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101010) (ps:=profiles) box_1001010101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt58 pt34 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw113,pw113,pw18,pw17] (by decide +kernel) (gx:=gap11Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_1001010101011 : RayRectangle := box_100101010101.half true true

private def box_10010101010110 : RayRectangle := box_1001010101011.half false false

private def pw272 := cornerPower qLo qHi (348109/8388608:ℚ) (64509251826,64509251831) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (8171571/8388608:ℚ) (9593039775650,9593039775656) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (7909427/8388608:ℚ) (9109873072203,9109873072211) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw157,pw157,![pw272,pw272,pw273,pw274]⟩

private def pw275 := cornerPower qLo qHi (1496149/33554432:ℚ) (72288998300,72288998305) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (971861/33554432:ℚ) (36483516046,36483516050) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (33106859/33554432:ℚ) (9789412694063,9789412694068) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (31533995/33554432:ℚ) (9062585968773,9062585968782) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw157,pw112,![pw275,pw276,pw277,pw278]⟩

private def gap22Cap : ℚ := cornerBlendUpper qHi (-1/32:ℚ) (-1/64:ℚ) pw257.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((-1/64:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw257 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101010110 : Fin 3 → ℚ := ![(15006003/16777216:ℚ), (-110173/131072:ℚ), (282875/262144:ℚ)]

private def mixed_10010101010110 : ℚ := (31111/1024:ℚ)

private def form_10010101010110 : CornerBilinear := cornerBilinearOf 0 shift_10010101010110 mixed_10010101010110

private theorem check_10010101010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101010110) (cross:=mixed_10010101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101010110) (ps:=profiles) box_10010101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt58 pt59 pt61 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw113,pw113,pw18,pw17] (by decide +kernel) (gx:=gap22Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_10010101010111 : RayRectangle := box_1001010101011.half false true

private def pw279 := cornerPower qLo qHi (973365/16777216:ℚ) (109719130263,109719130269) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (449077/16777216:ℚ) (32196333473,32196333477) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (16328139/16777216:ℚ) (9579085697392,9579085697398) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (15803851/16777216:ℚ) (9096182742583,9096182742592) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw19,pw112,![pw279,pw280,pw281,pw282]⟩

private def gap23Cap : ℚ := 4*(pw252.cert.values.hi)

private theorem gap23 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((0:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_uniform pw252 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101010111 : Fin 3 → ℚ := ![(1875637/2097152:ℚ), (-221253/262144:ℚ), (174839/262144:ℚ)]

private def mixed_10010101010111 : ℚ := (2051/512:ℚ)

private def form_10010101010111 : CornerBilinear := cornerBilinearOf 0 shift_10010101010111 mixed_10010101010111

private theorem check_10010101010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101010111) (cross:=mixed_10010101010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101010111) (ps:=profiles) box_10010101010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt61 pt62 pt60 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw113,pw113,pw18,pw17] (by decide +kernel) (gx:=gap23Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_1001010101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101011 :=
  adaptiveCornerCheck_split box_1001010101011 false check_10010101010110 check_10010101010111

private theorem check_100101010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010101 :=
  adaptiveCornerCheck_split box_100101010101 true check_1001010101010 check_1001010101011

private theorem check_10010101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101010 :=
  adaptiveCornerCheck_split box_10010101010 false check_100101010100 check_100101010101

private def box_10010101011 : RayRectangle := box_1001010101.half true true

private def box_100101010110 : RayRectangle := box_10010101011.half false false

private def pw283 := cornerPower qLo qHi (2262333/33554432:ℚ) (139220260334,139220260341) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (1213757/33554432:ℚ) (51890672765,51890672770) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (33389251/33554432:ℚ) (9922088241407,9922088241410) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (30243523/33554432:ℚ) (8481847028346,8481847028359) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw112,pw61,![pw283,pw284,pw285,pw286]⟩

private def shift_100101010110 : Fin 3 → ℚ := ![(16690467/16777216:ℚ), (175075/131072:ℚ), (-326569/262144:ℚ)]

private def mixed_100101010110 : ℚ := (-22205/2048:ℚ)

private def form_100101010110 : CornerBilinear := cornerBilinearOf 0 shift_100101010110 mixed_100101010110

private theorem check_100101010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010110) (cross:=mixed_100101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010110) (ps:=profiles) box_100101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt56 pt57 pt59 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw120,pw27,pw77] (by decide +kernel) (gx:=gap10Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_100101010111 : RayRectangle := box_10010101011.half false true

private def box_1001010101110 : RayRectangle := box_100101010111.half false false

private def box_10010101011100 : RayRectangle := box_1001010101110.half true false

private def pw287 := cornerPower qLo qHi (3/64:ℚ) (78251337374,78251337380) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (894683/16777216:ℚ) (95998039130,95998039136) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (632539/16777216:ℚ) (55410967444,55410967448) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (16668965/16777216:ℚ) (9897927225934,9897927225938) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (15358245/16777216:ℚ) (8693042969704,8693042969715) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw112,pw287,![pw288,pw289,pw290,pw291]⟩

private def pw292 := cornerPower qLo qHi (1800061/33554432:ℚ) (96909044395,96909044401) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (751485/33554432:ℚ) (24270682584,24270682588) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (33327235/33554432:ℚ) (9892894947610,9892894947614) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (31230083/33554432:ℚ) (8924543595489,8924543595499) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw157,pw287,![pw292,pw293,pw294,pw295]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (3/64:ℚ) pw141.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((3/64:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw141 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101011100 : Fin 3 → ℚ := ![(15209475/16777216:ℚ), (-52159/32768:ℚ), (181139/262144:ℚ)]

private def mixed_10010101011100 : ℚ := (222907/4096:ℚ)

private def form_10010101011100 : CornerBilinear := cornerBilinearOf 0 shift_10010101011100 mixed_10010101011100

private theorem check_10010101011100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101011100) (cross:=mixed_10010101011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101011100) (ps:=profiles) box_10010101011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt59 pt65 pt62 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw113,pw113,pw18,pw17] (by decide +kernel) (gx:=gap22Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_10010101011101 : RayRectangle := box_1001010101110.half true true

private def pw296 := cornerPower qLo qHi (2327541/33554432:ℚ) (145633793302,145633793309) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (754677/33554432:ℚ) (24434282260,24434282264) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (33324043/33554432:ℚ) (9891393210816,9891393210820) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (30702603/33554432:ℚ) (8686814659544,8686814659555) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw157,pw61,![pw296,pw297,pw298,pw299]⟩

private def pw300 := cornerPower (2-qHi) (2-qLo) (64/3:ℚ) (35613053098947,35613053100112) (by decide +kernel)

private def gap25Cap : ℚ := cornerBlendUpper qHi (3/64:ℚ) (1/16:ℚ) pw300.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((3/64:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw300 (B:=(3/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101011101 : Fin 3 → ℚ := ![(16712439/16777216:ℚ), (103747/65536:ℚ), (-319849/262144:ℚ)]

private def mixed_10010101011101 : ℚ := (-54513/4096:ℚ)

private def form_10010101011101 : CornerBilinear := cornerBilinearOf 0 shift_10010101011101 mixed_10010101011101

private theorem check_10010101011101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101011101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101011101) (cross:=mixed_10010101011101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101011101) (ps:=profiles) box_10010101011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt65 pt64 pt66 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw113,pw18,pw77] (by decide +kernel) (gx:=gap22Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private theorem check_1001010101110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101110 :=
  adaptiveCornerCheck_split box_1001010101110 true check_10010101011100 check_10010101011101

private def box_1001010101111 : RayRectangle := box_100101010111.half false true

private def box_10010101011110 : RayRectangle := box_1001010101111.half true false

private def box_100101010111100 : RayRectangle := box_10010101011110.half false false

private def pw301 := cornerPower qLo qHi (1679/32768:ℚ) (90108465823,90108465829) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (911/32768:ℚ) (34190608244,34190608249) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (32113/32768:ℚ) (9685039038452,9685039038457) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (30833/32768:ℚ) (9080355679772,9080355679781) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw252,pw112,![pw301,pw302,pw303,pw304]⟩

private def pw305 := cornerPower qLo qHi (119217/2097152:ℚ) (106232969500,106232969507) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (37297/2097152:ℚ) (16841677575,16841677578) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (2076239/2097152:ℚ) (9842407652461,9842407652465) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (1961551/2097152:ℚ) (8994728429731,8994728429741) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw252,pw287,![pw305,pw306,pw307,pw308]⟩

private def pw309 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def pw310 := cornerPower (2-qHi) (2-qLo) (128:ℚ) (74915409236218,74915409240096) (by decide +kernel)

private def gap26Cap : ℚ := cornerBlendUpper qHi (-1/64:ℚ) (-1/128:ℚ) pw310.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((-1/128:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw310 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100101010111100 : Fin 3 → ℚ := ![(14979653/16777216:ℚ), (-323547/131072:ℚ), (23713/32768:ℚ)]

private def mixed_100101010111100 : ℚ := (14467/256:ℚ)

private def form_100101010111100 : CornerBilinear := cornerBilinearOf 0 shift_100101010111100 mixed_100101010111100

private theorem check_100101010111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010111100) (cross:=mixed_100101010111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010111100) (ps:=profiles) box_100101010111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt62 pt66 pt68 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw113,pw141,pw18,pw17] (by decide +kernel) (gx:=gap26Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_100101010111101 : RayRectangle := box_10010101011110.half false true

private def pw311 := cornerPower qLo qHi (1032191/16777216:ℚ) (120413195797,120413195804) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (245759/16777216:ℚ) (12383550938,12383550942) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (16531457/16777216:ℚ) (9768825438837,9768825438842) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (15745025/16777216:ℚ) (9042577008640,9042577008649) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw19,pw287,![pw311,pw312,pw313,pw314]⟩

private def gap27Cap : ℚ := 4*(pw309.cert.values.hi)

private theorem gap27 : MomentBlendGap criticalQ ((-1/128:ℚ):ℝ) ((0:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_uniform pw309 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_100101010111101 : Fin 3 → ℚ := ![(7532895/8388608:ℚ), (-118705/65536:ℚ), (36123/65536:ℚ)]

private def mixed_100101010111101 : ℚ := (17631/512:ℚ)

private def form_100101010111101 : CornerBilinear := cornerBilinearOf 0 shift_100101010111101 mixed_100101010111101

private theorem check_100101010111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010111101) (cross:=mixed_100101010111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010111101) (ps:=profiles) box_100101010111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt68 pt69 pt63 pt70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw113,pw141,pw18,pw17] (by decide +kernel) (gx:=gap27Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private theorem check_10010101011110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101011110 :=
  adaptiveCornerCheck_split box_10010101011110 false check_100101010111100 check_100101010111101

private def box_10010101011111 : RayRectangle := box_1001010101111.half true true

private def box_100101010111110 : RayRectangle := box_10010101011111.half false false

private def pw315 := cornerPower qLo qHi (2334019/33554432:ℚ) (146276744496,146276744503) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (499011/33554432:ℚ) (12684095283,12684095286) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (33317565/33554432:ℚ) (9888345771812,9888345771816) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (30958269/33554432:ℚ) (8801744438589,8801744438599) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw252,pw61,![pw315,pw316,pw317,pw318]⟩

private def shift_100101010111110 : Fin 3 → ℚ := ![(15739175/16777216:ℚ), (-139569/65536:ℚ), (-31735/131072:ℚ)]

private def mixed_100101010111110 : ℚ := (100933/2048:ℚ)

private def form_100101010111110 : CornerBilinear := cornerBilinearOf 0 shift_100101010111110 mixed_100101010111110

private theorem check_100101010111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010111110) (cross:=mixed_100101010111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010111110) (ps:=profiles) box_100101010111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt66 pt67 pt69 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw141,pw18,pw77] (by decide +kernel) (gx:=gap26Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private def box_100101010111111 : RayRectangle := box_10010101011111.half false true

private def pw319 := cornerPower qLo qHi (2382481/33554432:ℚ) (151119730257,151119730264) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (285329/33554432:ℚ) (5229827140,5229827144) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (33269103/33554432:ℚ) (9865558838686,9865558838690) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (31171951/33554432:ℚ) (8898228159722,8898228159732) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw19,pw61,![pw319,pw320,pw321,pw322]⟩

private def shift_100101010111111 : Fin 3 → ℚ := ![(15667131/16777216:ℚ), (-175591/65536:ℚ), (-55955/262144:ℚ)]

private def mixed_100101010111111 : ℚ := (3389/64:ℚ)

private def form_100101010111111 : CornerBilinear := cornerBilinearOf 0 shift_100101010111111 mixed_100101010111111

private theorem check_100101010111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010111111) (cross:=mixed_100101010111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010111111) (ps:=profiles) box_100101010111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt69 pt71 pt70 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw141,pw18,pw17] (by decide +kernel) (gx:=gap27Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private theorem check_10010101011111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101011111 :=
  adaptiveCornerCheck_split box_10010101011111 false check_100101010111110 check_100101010111111

private theorem check_1001010101111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101111 :=
  adaptiveCornerCheck_split box_1001010101111 true check_10010101011110 check_10010101011111

private theorem check_100101010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010111 :=
  adaptiveCornerCheck_split box_100101010111 false check_1001010101110 check_1001010101111

private theorem check_10010101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101011 :=
  adaptiveCornerCheck_split box_10010101011 false check_100101010110 check_100101010111

private theorem check_1001010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101 :=
  adaptiveCornerCheck_split box_1001010101 true check_10010101010 check_10010101011

private theorem check_100101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010 :=
  adaptiveCornerCheck_split box_100101010 false check_1001010100 check_1001010101

private def box_100101011 : RayRectangle := box_10010101.half true true

private def box_1001010110 : RayRectangle := box_100101011.half false false

private def pw323 := cornerPower qLo qHi (3167385/33554432:ℚ) (237320752454,237320752463) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (1070233/33554432:ℚ) (42507513040,42507513045) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (34581351/33554432:ℚ) (10489394785547,10489394785553) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (28289895/33554432:ℚ) (7630005799265,7630005799282) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw61,pw42,![pw323,pw324,pw325,pw326]⟩

private def shift_1001010110 : Fin 3 → ℚ := ![(7601815/8388608:ℚ), (473735/1048576:ℚ), (-236831/1048576:ℚ)]

private def mixed_1001010110 : ℚ := (-201087/65536:ℚ)

private def form_1001010110 : CornerBilinear := cornerBilinearOf 0 shift_1001010110 mixed_1001010110

private theorem check_1001010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010110) (cross:=mixed_1001010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010110) (ps:=profiles) box_1001010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt51 pt53 pt57 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw62,pw46,pw53] (by decide +kernel) (gx:=gap8Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_1001010111 : RayRectangle := box_100101011.half false true

private def box_10010101110 : RayRectangle := box_1001010111.half false false

private def pw327 := cornerPower qLo qHi (3751493/33554432:ℚ) (310338507145,310338507156) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (605765/33554432:ℚ) (17246617050,17246617054) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (33997243/33554432:ℚ) (10209970139079,10209970139083) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (28754363/33554432:ℚ) (7829506363131,7829506363147) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw112,pw42,![pw327,pw328,pw329,pw330]⟩

private def shift_10010101110 : Fin 3 → ℚ := ![(16229615/16777216:ℚ), (187465/131072:ℚ), (-52839/65536:ℚ)]

private def mixed_10010101110 : ℚ := (-50605/4096:ℚ)

private def form_10010101110 : CornerBilinear := cornerBilinearOf 0 shift_10010101110 mixed_10010101110

private theorem check_10010101110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101110) (cross:=mixed_10010101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101110) (ps:=profiles) box_10010101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt57 pt73 pt64 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw113,pw27,pw53] (by decide +kernel) (gx:=gap10Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_10010101111 : RayRectangle := box_1001010111.half false true

private def box_100101011110 : RayRectangle := box_10010101111.half false false

private def pw331 := cornerPower qLo qHi (1018813/8388608:ℚ) (353847058504,353847058515) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (101309/8388608:ℚ) (9119595139,9119595143) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (8418371/8388608:ℚ) (10056293211038,10056293211041) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (7238723/8388608:ℚ) (7916224691570,7916224691586) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw157,pw42,![pw331,pw332,pw333,pw334]⟩

private def shift_100101011110 : Fin 3 → ℚ := ![(16390729/16777216:ℚ), (455487/262144:ℚ), (-478843/524288:ℚ)]

private def mixed_100101011110 : ℚ := (-258551/16384:ℚ)

private def form_100101011110 : CornerBilinear := cornerBilinearOf 0 shift_100101011110 mixed_100101011110

private theorem check_100101011110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101011110) (cross:=mixed_100101011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101011110) (ps:=profiles) box_100101011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt64 pt74 pt67 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw113,pw27,pw77] (by decide +kernel) (gx:=gap22Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_100101011111 : RayRectangle := box_10010101111.half false true

private def box_1001010111110 : RayRectangle := box_100101011111.half true false

private def box_10010101111100 : RayRectangle := box_1001010111110.half false false

private def pw335 := cornerPower qLo qHi (3/32:ℚ) (234754012125,234754012134) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (3263231/33554432:ℚ) (248803317287,248803317297) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (641791/33554432:ℚ) (18900345826,18900345830) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (33436929/33554432:ℚ) (9944553671484,9944553671488) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (29766913/33554432:ℚ) (8270969940292,8270969940306) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw157,pw335,![pw336,pw337,pw338,pw339]⟩

private def pw340 := cornerPower qLo qHi (1630337/16777216:ℚ) (248494388405,248494388414) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (188545/16777216:ℚ) (8136260948,8136260951) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (16719743/16777216:ℚ) (9945759035844,9945759035847) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (15015807/16777216:ℚ) (8387845557225,8387845557238) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw252,pw335,![pw340,pw341,pw342,pw343]⟩

private def gap28Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (3/32:ℚ) pw113.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((3/32:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw113 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101111100 : Fin 3 → ℚ := ![(16271959/16777216:ℚ), (26631/32768:ℚ), (-98333/131072:ℚ)]

private def mixed_10010101111100 : ℚ := (9035/4096:ℚ)

private def form_10010101111100 : CornerBilinear := cornerBilinearOf 0 shift_10010101111100 mixed_10010101111100

private theorem check_10010101111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101111100) (cross:=mixed_10010101111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101111100) (ps:=profiles) box_10010101111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt67 pt76 pt71 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw141,pw18,pw77] (by decide +kernel) (gx:=gap26Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private def box_10010101111101 : RayRectangle := box_1001010111110.half false true

private def pw344 := cornerPower qLo qHi (1663365/16777216:ℚ) (256520386220,256520386229) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (90501/16777216:ℚ) (2542140910,2542140913) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (16686715/16777216:ℚ) (9914637677672,9914637677676) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (15113851/16777216:ℚ) (8474815584388,8474815584401) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw19,pw335,![pw344,pw345,pw346,pw347]⟩

private def shift_10010101111101 : Fin 3 → ℚ := ![(16283233/16777216:ℚ), (58899/65536:ℚ), (-419961/524288:ℚ)]

private def mixed_10010101111101 : ℚ := (-8797/2048:ℚ)

private def form_10010101111101 : CornerBilinear := cornerBilinearOf 0 shift_10010101111101 mixed_10010101111101

private theorem check_10010101111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101111101) (cross:=mixed_10010101111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101111101) (ps:=profiles) box_10010101111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt71 pt77 pt72 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw141,pw18,pw77] (by decide +kernel) (gx:=gap27Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private theorem check_1001010111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010111110 :=
  adaptiveCornerCheck_split box_1001010111110 false check_10010101111100 check_10010101111101

private def box_1001010111111 : RayRectangle := box_100101011111.half true true

private def pw348 := cornerPower qLo qHi (4264969/33554432:ℚ) (380309069883,380309069894) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (70665/33554432:ℚ) (572500282,572500285) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (33483767/33554432:ℚ) (9966641555238,9966641555242) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (29289463/33554432:ℚ) (8061692328573,8061692328587) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw19,pw42,![pw348,pw349,pw350,pw351]⟩

private def gap29Cap : ℚ := cornerBlendUpper qHi (3/32:ℚ) (1/8:ℚ) pw120.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((3/32:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw120 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001010111111 : Fin 3 → ℚ := ![(16265203/16777216:ℚ), (577299/262144:ℚ), (-413951/524288:ℚ)]

private def mixed_1001010111111 : ℚ := (-63109/4096:ℚ)

private def form_1001010111111 : CornerBilinear := cornerBilinearOf 0 shift_1001010111111 mixed_1001010111111

private theorem check_1001010111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010111111) (cross:=mixed_1001010111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010111111) (ps:=profiles) box_1001010111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt76 pt75 pt78 pt79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw84,pw141,pw27,pw53] (by decide +kernel) (gx:=gap23Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private theorem check_100101011111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101011111 :=
  adaptiveCornerCheck_split box_100101011111 true check_1001010111110 check_1001010111111

private theorem check_10010101111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101111 :=
  adaptiveCornerCheck_split box_10010101111 false check_100101011110 check_100101011111

private theorem check_1001010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010111 :=
  adaptiveCornerCheck_split box_1001010111 false check_10010101110 check_10010101111

private theorem check_100101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101011 :=
  adaptiveCornerCheck_split box_100101011 false check_1001010110 check_1001010111

private theorem check_10010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101 :=
  adaptiveCornerCheck_split box_10010101 true check_100101010 check_100101011

private theorem check_1001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010 :=
  adaptiveCornerCheck_split box_1001010 false check_10010100 check_10010101

private def box_1001011 : RayRectangle := box_100101.half true true

private def box_10010110 : RayRectangle := box_1001011.half false false

private def pw352 := cornerPower qLo qHi (2290375/16777216:ℚ) (425895790194,425895790206) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (193223/16777216:ℚ) (8458530003,8458530006) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (18681145/16777216:ℚ) (11857462181423,11857462181439) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (12389689/16777216:ℚ) (6184785528839,6184785528862) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw42,pw13,![pw352,pw353,pw354,pw355]⟩

private def gap30Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw62.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw62 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw356 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (by decide +kernel)

private def shift_10010110 : Fin 3 → ℚ := ![(8181443/8388608:ℚ), (370703/524288:ℚ), (-67197/131072:ℚ)]

private def mixed_10010110 : ℚ := (-195481/65536:ℚ)

private def form_10010110 : CornerBilinear := cornerBilinearOf 0 shift_10010110 mixed_10010110

private theorem check_10010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010110) (cross:=mixed_10010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010110) (ps:=profiles) box_10010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt52 pt47 pt53 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw84,pw84,pw356,pw115] (by decide +kernel) (gx:=gap5Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private def box_10010111 : RayRectangle := box_1001011.half false true

private def box_100101110 : RayRectangle := box_10010111.half false false

private def pw357 := cornerPower qLo qHi (3127307/16777216:ℚ) (697736740176,697736740192) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (18421/16777216:ℚ) (203916028,203916031) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (17844213/16777216:ℚ) (11026592819416,11026592819426) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (12601333/16777216:ℚ) (6353071749819,6353071749842) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw61,pw13,![pw357,pw358,pw359,pw360]⟩

private def shift_100101110 : Fin 3 → ℚ := ![(8208447/8388608:ℚ), (384205/524288:ℚ), (-843463/1048576:ℚ)]

private def mixed_100101110 : ℚ := (-696849/131072:ℚ)

private def form_100101110 : CornerBilinear := cornerBilinearOf 0 shift_100101110 mixed_100101110

private theorem check_100101110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101110) (cross:=mixed_100101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101110) (ps:=profiles) box_100101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt53 pt80 pt73 pt81 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw120,pw242,pw243] (by decide +kernel) (gx:=gap8Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private def box_100101111 : RayRectangle := box_10010111.half false true

private def box_1001011110 : RayRectangle := box_100101111.half false false

private def pw361 := cornerPower qLo qHi (1766627/8388608:ℚ) (846645270884,846645270901) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (68381/8388608:ℚ) (4891054692,4891054696) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (8719133/8388608:ℚ) (10631659596193,10631659596200) (by decide +kernel)

private def pw364 := cornerPower qLo qHi (6359837/8388608:ℚ) (6447894208993,6447894209015) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw112,pw13,![pw361,pw362,pw363,pw364]⟩

private def shift_1001011110 : Fin 3 → ℚ := ![(499513/524288:ℚ), (83983/262144:ℚ), (-1445649/2097152:ℚ)]

private def mixed_1001011110 : ℚ := (-113893/32768:ℚ)

private def form_1001011110 : CornerBilinear := cornerBilinearOf 0 shift_1001011110 mixed_1001011110

private theorem check_1001011110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001011110) (cross:=mixed_1001011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001011110) (ps:=profiles) box_1001011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt73 pt81 pt74 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw76,pw113,pw64,pw97] (by decide +kernel) (gx:=gap10Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private def box_1001011111 : RayRectangle := box_100101111.half false true

private def pw365 := cornerPower qLo qHi (486599/2097152:ℚ) (987203660930,987203660949) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (37689/2097152:ℚ) (17123092788,17123092792) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (2134841/2097152:ℚ) (10286335307694,10286335307699) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (1610553/2097152:ℚ) (6580763786752,6580763786774) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw19,pw13,![pw365,pw366,pw367,pw368]⟩

private def shift_1001011111 : Fin 3 → ℚ := ![(8016431/8388608:ℚ), (54103/131072:ℚ), (-1423463/2097152:ℚ)]

private def mixed_1001011111 : ℚ := (-6425/2048:ℚ)

private def form_1001011111 : CornerBilinear := cornerBilinearOf 0 shift_1001011111 mixed_1001011111

private theorem check_1001011111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001011111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001011111) (cross:=mixed_1001011111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001011111) (ps:=profiles) box_1001011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt74 pt82 pt79 pt83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw44,pw141,pw46,pw97] (by decide +kernel) (gx:=gap11Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private theorem check_100101111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101111 :=
  adaptiveCornerCheck_split box_100101111 false check_1001011110 check_1001011111

private theorem check_10010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010111 :=
  adaptiveCornerCheck_split box_10010111 false check_100101110 check_100101111

private theorem check_1001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001011 :=
  adaptiveCornerCheck_split box_1001011 false check_10010110 check_10010111

private theorem check_100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101 :=
  adaptiveCornerCheck_split box_100101 true check_1001010 check_1001011

private theorem check_10010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010 :=
  adaptiveCornerCheck_split box_10010 false check_100100 check_100101

private def box_10011 : RayRectangle := box_1001.half true true

private def box_100110 : RayRectangle := box_10011.half false false

private def pw369 := cornerPower qLo qHi (8131085/33554432:ℚ) (1057535319009,1057535319028) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (257523/33554432:ℚ) (4445382409,4445382412) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (42200563/33554432:ℚ) (14381762293435,14381762293473) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (17034739/33554432:ℚ) (3414791596983,3414791597011) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw369,pw370,pw371,pw372]⟩

private def pw373 := cornerPower (2-qHi) (2-qLo) (16/23:ℚ) (8601750288023,8601750288059) (by decide +kernel)

private def shift_100110 : Fin 3 → ℚ := ![(20894133/16777216:ℚ), (1246315/1048576:ℚ), (-143353/131072:ℚ)]

private def mixed_100110 : ℚ := (-3053077/1048576:ℚ)

private def form_100110 : CornerBilinear := cornerBilinearOf 0 shift_100110 mixed_100110

private theorem check_100110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100110) (cross:=mixed_100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100110) (ps:=profiles) box_100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt45 pt47 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw44,pw63,pw373,pw15] (by decide +kernel) (gx:=gap3Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_100111 : RayRectangle := box_10011.half false true

private def pw374 := cornerPower qLo qHi (13139833/33554432:ℚ) (2262906424001,2262906424027) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (3637383/33554432:ℚ) (295510709076,295510709086) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (37191815/33554432:ℚ) (11771825935062,11771825935078) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (20414599/33554432:ℚ) (4549364846272,4549364846299) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw19,pw3,![pw374,pw375,pw376,pw377]⟩

private def shift_100111 : Fin 3 → ℚ := ![(14345881/16777216:ℚ), (-97687/262144:ℚ), (-1159945/4194304:ℚ)]

private def mixed_100111 : ℚ := (187137/524288:ℚ)

private def form_100111 : CornerBilinear := cornerBilinearOf 0 shift_100111 mixed_100111

private theorem check_100111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100111) (cross:=mixed_100111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100111) (ps:=profiles) box_100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt84 pt83 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw79,pw62,pw29,pw28] (by decide +kernel) (gx:=gap7Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_10011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10011 :=
  adaptiveCornerCheck_split box_10011 false check_100110 check_100111

private theorem check_1001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001 :=
  adaptiveCornerCheck_split box_1001 true check_10010 check_10011

private theorem check_100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100 :=
  adaptiveCornerCheck_split box_100 false check_1000 check_1001

private def box_101 : RayRectangle := box_10.half true true

private def pw378 := cornerPower qLo qHi (109459/1048576:ℚ) (278355320628,278355320637) (by decide +kernel)

private def pw379 := cornerPower qLo qHi (1987693/1048576:ℚ) (27556393367023,27556393367214) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw378,pw378,pw379,pw378]⟩

private def pw380 := cornerPower qLo qHi (22808673/33554432:ℚ) (5423519906807,5423519906832) (by decide +kernel)

private def pw381 := cornerPower qLo qHi (10745759/33554432:ℚ) (1645188871645,1645188871668) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (44300191/33554432:ℚ) (15532264273245,15532264273294) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw19,pw0,![pw380,pw381,pw382,pw381]⟩

private def gap31Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap31 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw383 := cornerPower (2-qHi) (2-qLo) (32/61:ℚ) (7650940999994,7650941000050) (by decide +kernel)

private def shift_101 : Fin 3 → ℚ := ![(13306223/16777216:ℚ), (8788217/16777216:ℚ), (-160029/1048576:ℚ)]

private def mixed_101 : ℚ := (-5658493/8388608:ℚ)

private def form_101 : CornerBilinear := cornerBilinearOf 0 shift_101 mixed_101

private theorem check_101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101) (cross:=mixed_101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101) (ps:=profiles) box_101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt86 pt85 pt87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw14,pw383,pw47] (by decide +kernel) (gx:=gap31Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_10 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10 :=
  adaptiveCornerCheck_split box_10 true check_100 check_101

private def box_11 : RayRectangle := box_1.half false true

private def box_110 : RayRectangle := box_11.half true false

private def box_1100 : RayRectangle := box_110.half false false

private def box_11000 : RayRectangle := box_1100.half true false

private def box_110000 : RayRectangle := box_11000.half false false

private def box_1100000 : RayRectangle := box_110000.half true false

private def box_11000000 : RayRectangle := box_1100000.half false false

private def box_110000000 : RayRectangle := box_11000000.half true false

private def box_1100000000 : RayRectangle := box_110000000.half false false

private def box_11000000000 : RayRectangle := box_1100000000.half true false

private def pw384 := cornerPower qLo qHi (1340249/16777216:ℚ) (182158367834,182158367841) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (291673/16777216:ℚ) (16245963731,16245963735) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (15436967/16777216:ℚ) (8763771638108,8763771638119) (by decide +kernel)

private def pw387 := cornerPower qLo qHi (16485543/16777216:ℚ) (9725857722768,9725857722773) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw61,pw19,![pw384,pw385,pw386,pw387]⟩

private def pw388 := cornerPower qLo qHi (3373991/33554432:ℚ) (262320326483,262320326492) (by decide +kernel)

private def pw389 := cornerPower qLo qHi (228263/33554432:ℚ) (3671875901,3671875904) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (31229017/33554432:ℚ) (8924060776061,8924060776071) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (32277593/33554432:ℚ) (9403626307694,9403626307700) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw61,pw112,![pw388,pw389,pw390,pw391]⟩

private def gap32Cap : ℚ := 4*(pw112.cert.values.hi)

private theorem gap32 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_uniform pw112 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000 : Fin 3 → ℚ := ![(15158571/16777216:ℚ), (-13277/1048576:ℚ), (196203/524288:ℚ)]

private def mixed_11000000000 : ℚ := (-11419/1024:ℚ)

private def form_11000000000 : CornerBilinear := cornerBilinearOf 0 shift_11000000000 mixed_11000000000

private theorem check_11000000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000) (cross:=mixed_11000000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000) (ps:=profiles) box_11000000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt63 pt88 pt89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw113,pw18,pw18] (by decide +kernel) (gx:=gap32Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_11000000001 : RayRectangle := box_1100000000.half true true

private def pw392 := cornerPower qLo qHi (1006009/8388608:ℚ) (346824689292,346824689303) (by decide +kernel)

private def pw393 := cornerPower qLo qHi (42567/8388608:ℚ) (2307375772,2307375775) (by decide +kernel)

private def pw394 := cornerPower qLo qHi (7906887/8388608:ℚ) (9105236690143,9105236690151) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw61,pw61,![pw392,pw393,pw394,pw394]⟩

private def shift_11000000001 : Fin 3 → ℚ := ![(15266237/16777216:ℚ), (-164391/1048576:ℚ), (88537/524288:ℚ)]

private def mixed_11000000001 : ℚ := (-107147/16384:ℚ)

private def form_11000000001 : CornerBilinear := cornerBilinearOf 0 shift_11000000001 mixed_11000000001

private theorem check_11000000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001) (cross:=mixed_11000000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001) (ps:=profiles) box_11000000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt63 pt72 pt89 pt90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw141,pw18,pw17] (by decide +kernel) (gx:=gap32Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private theorem check_1100000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000000 :=
  adaptiveCornerCheck_split box_1100000000 true check_11000000000 check_11000000001

private def box_1100000001 : RayRectangle := box_110000000.half false true

private def pw395 := cornerPower qLo qHi (4145521/33554432:ℚ) (363566100379,363566100390) (by decide +kernel)

private def pw396 := cornerPower qLo qHi (48783/33554432:ℚ) (318198701,318198704) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (29408911/33554432:ℚ) (8113863442287,8113863442301) (by decide +kernel)

private def pw398 := cornerPower qLo qHi (33603215/33554432:ℚ) (10023052721311,10023052721314) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw42,pw19,![pw395,pw396,pw397,pw398]⟩

private def pw399 := cornerPower qLo qHi (1368335/8388608:ℚ) (564736748811,564736748825) (by decide +kernel)

private def pw400 := cornerPower qLo qHi (204529/8388608:ℚ) (27768888743,27768888747) (by decide +kernel)

private def pw401 := cornerPower qLo qHi (7544561/8388608:ℚ) (8452848483898,8452848483911) (by decide +kernel)

private def pw402 := cornerPower qLo qHi (8068849/8388608:ℚ) (9402611848404,9402611848411) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw42,pw61,![pw399,pw400,pw401,pw402]⟩

private def shift_1100000001 : Fin 3 → ℚ := ![(15561741/16777216:ℚ), (-416447/1048576:ℚ), (-310681/1048576:ℚ)]

private def mixed_1100000001 : ℚ := (15719/65536:ℚ)

private def form_1100000001 : CornerBilinear := cornerBilinearOf 0 shift_1100000001 mixed_1100000001

private theorem check_1100000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000001) (cross:=mixed_1100000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000001) (ps:=profiles) box_1100000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt88 pt90 pt91 pt92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw141,pw17,pw27] (by decide +kernel) (gx:=gap19Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private theorem check_110000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000000 :=
  adaptiveCornerCheck_split box_110000000 false check_1100000000 check_1100000001

private def box_110000001 : RayRectangle := box_11000000.half true true

private def box_1100000010 : RayRectangle := box_110000001.half false false

private def box_11000000100 : RayRectangle := box_1100000010.half false false

private def box_110000001000 : RayRectangle := box_11000000100.half false false

private def box_1100000010000 : RayRectangle := box_110000001000.half true false

private def pw403 := cornerPower qLo qHi (171131/2097152:ℚ) (188401074581,188401074589) (by decide +kernel)

private def pw404 := cornerPower qLo qHi (7291/2097152:ℚ) (1267145102,1267145105) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (2057093/2097152:ℚ) (9698942433917,9698942433922) (by decide +kernel)

private def pw406 := cornerPower qLo qHi (1958789/2097152:ℚ) (8974662827987,8974662827996) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw157,pw61,![pw403,pw404,pw405,pw406]⟩

private def pw407 := cornerPower qLo qHi (1819371/16777216:ℚ) (295685721989,295685721999) (by decide +kernel)

private def pw408 := cornerPower qLo qHi (15637/16777216:ℚ) (157277212,157277215) (by decide +kernel)

private def pw409 := cornerPower qLo qHi (16530709/16777216:ℚ) (9768124877672,9768124877676) (by decide +kernel)

private def pw410 := cornerPower qLo qHi (15219989/16777216:ℚ) (8569338097762,8569338097773) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw157,pw335,![pw407,pw408,pw409,pw410]⟩

private def shift_1100000010000 : Fin 3 → ℚ := ![(16283233/16777216:ℚ), (-180677/262144:ℚ), (-419961/524288:ℚ)]

private def mixed_1100000010000 : ℚ := (43603/8192:ℚ)

private def form_1100000010000 : CornerBilinear := cornerBilinearOf 0 shift_1100000010000 mixed_1100000010000

private theorem check_1100000010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000010000) (cross:=mixed_1100000010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000010000) (ps:=profiles) box_1100000010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt72 pt78 pt93 pt94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw141,pw18,pw77] (by decide +kernel) (gx:=gap20Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private def box_1100000010001 : RayRectangle := box_110000001000.half true true

private def pw411 := cornerPower qLo qHi (4488067/33554432:ℚ) (412318883542,412318883554) (by decide +kernel)

private def pw412 := cornerPower qLo qHi (230525/33554432:ℚ) (3729714702,3729714705) (by decide +kernel)

private def pw413 := cornerPower qLo qHi (33260669/33554432:ℚ) (9861595136794,9861595136798) (by decide +kernel)

private def pw414 := cornerPower qLo qHi (29590653/33554432:ℚ) (8193480596215,8193480596229) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw157,pw42,![pw411,pw412,pw413,pw414]⟩

private def shift_1100000010001 : Fin 3 → ℚ := ![(16265203/16777216:ℚ), (-158305/131072:ℚ), (-413951/524288:ℚ)]

private def mixed_1100000010001 : ℚ := (44457/4096:ℚ)

private def form_1100000010001 : CornerBilinear := cornerBilinearOf 0 shift_1100000010001 mixed_1100000010001

private theorem check_1100000010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000010001) (cross:=mixed_1100000010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000010001) (ps:=profiles) box_1100000010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt78 pt79 pt94 pt95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw84,pw141,pw18,pw77] (by decide +kernel) (gx:=gap20Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private theorem check_110000001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000001000 :=
  adaptiveCornerCheck_split box_110000001000 true check_1100000010000 check_1100000010001

private def box_110000001001 : RayRectangle := box_11000000100.half false true

private def pw415 := cornerPower qLo qHi (3155471/33554432:ℚ) (235907456409,235907456418) (by decide +kernel)

private def pw416 := cornerPower qLo qHi (9743/33554432:ℚ) (24768344,24768347) (by decide +kernel)

private def pw417 := cornerPower qLo qHi (32496113/33554432:ℚ) (9504728995344,9504728995350) (by decide +kernel)

private def pw418 := cornerPower qLo qHi (31447537/33554432:ℚ) (9023235601931,9023235601940) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw112,pw61,![pw415,pw416,pw417,pw418]⟩

private def pw419 := cornerPower qLo qHi (4800663/33554432:ℚ) (458754695030,458754695043) (by decide +kernel)

private def pw420 := cornerPower qLo qHi (442217/33554432:ℚ) (10473433694,10473433697) (by decide +kernel)

private def pw421 := cornerPower qLo qHi (32948073/33554432:ℚ) (9715100548300,9715100548305) (by decide +kernel)

private def pw422 := cornerPower qLo qHi (29802345/33554432:ℚ) (8286579420783,8286579420797) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw112,pw42,![pw419,pw420,pw421,pw422]⟩

private def shift_110000001001 : Fin 3 → ℚ := ![(16311245/16777216:ℚ), (-130005/131072:ℚ), (-403087/524288:ℚ)]

private def mixed_110000001001 : ℚ := (104779/16384:ℚ)

private def form_110000001001 : CornerBilinear := cornerBilinearOf 0 shift_110000001001 mixed_110000001001

private theorem check_110000001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000001001) (cross:=mixed_110000001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000001001) (ps:=profiles) box_110000001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt93 pt95 pt96 pt97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw84,pw141,pw18,pw77] (by decide +kernel) (gx:=gap21Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private theorem check_11000000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000100 :=
  adaptiveCornerCheck_split box_11000000100 false check_110000001000 check_110000001001

private def box_11000000101 : RayRectangle := box_1100000010.half false true

private def pw423 := cornerPower qLo qHi (5458859/33554432:ℚ) (562370421343,562370421357) (by decide +kernel)

private def pw424 := cornerPower qLo qHi (832597/33554432:ℚ) (28551954579,28551954583) (by decide +kernel)

private def pw425 := cornerPower qLo qHi (32289877/33554432:ℚ) (9409299158433,9409299158440) (by decide +kernel)

private def pw426 := cornerPower qLo qHi (30192725/33554432:ℚ) (8459278137966,8459278137978) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw61,pw42,![pw423,pw424,pw425,pw426]⟩

private def shift_11000000101 : Fin 3 → ℚ := ![(16345871/16777216:ℚ), (-277323/262144:ℚ), (-806985/1048576:ℚ)]

private def mixed_11000000101 : ℚ := (210369/32768:ℚ)

private def form_11000000101 : CornerBilinear := cornerBilinearOf 0 shift_11000000101 mixed_11000000101

private theorem check_11000000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000101) (cross:=mixed_11000000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000101) (ps:=profiles) box_11000000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt96 pt97 pt90 pt98 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw141,pw18,pw17] (by decide +kernel) (gx:=gap18Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private theorem check_1100000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000010 :=
  adaptiveCornerCheck_split box_1100000010 false check_11000000100 check_11000000101

private def box_1100000011 : RayRectangle := box_110000001.half false true

private def pw427 := cornerPower qLo qHi (6662573/33554432:ℚ) (771232441149,771232441166) (by decide +kernel)

private def pw428 := cornerPower qLo qHi (1726035/33554432:ℚ) (90668902719,90668902725) (by decide +kernel)

private def pw429 := cornerPower qLo qHi (31086163/33554432:ℚ) (8859445710342,8859445710353) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw42,pw42,![pw427,pw428,pw429,pw429]⟩

private def shift_1100000011 : Fin 3 → ℚ := ![(15882897/16777216:ℚ), (-323159/524288:ℚ), (-631837/1048576:ℚ)]

private def mixed_1100000011 : ℚ := (122795/32768:ℚ)

private def form_1100000011 : CornerBilinear := cornerBilinearOf 0 shift_1100000011 mixed_1100000011

private theorem check_1100000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000011) (cross:=mixed_1100000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000011) (ps:=profiles) box_1100000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt90 pt98 pt92 pt99 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw76,pw113,pw17,pw17] (by decide +kernel) (gx:=gap19Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private theorem check_110000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000001 :=
  adaptiveCornerCheck_split box_110000001 false check_1100000010 check_1100000011

private theorem check_11000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000 :=
  adaptiveCornerCheck_split box_11000000 true check_110000000 check_110000001

private def box_11000001 : RayRectangle := box_1100000.half false true

private def pw430 := cornerPower qLo qHi (4591457/16777216:ℚ) (1282424022940,1282424022961) (by decide +kernel)

private def pw431 := cornerPower qLo qHi (1699999/16777216:ℚ) (265532316866,265532316876) (by decide +kernel)

private def pw432 := cornerPower qLo qHi (14282911/16777216:ℚ) (7748294217282,7748294217298) (by decide +kernel)

private def pw433 := cornerPower qLo qHi (16380063/16777216:ℚ) (9627411388612,9627411388617) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw13,pw42,![pw430,pw431,pw432,pw433]⟩

private def gap33Cap : ℚ := 4*(pw61.cert.values.hi)

private theorem gap33 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_uniform pw61 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_11000001 : Fin 3 → ℚ := ![(7639083/8388608:ℚ), (-549319/2097152:ℚ), (-273015/1048576:ℚ)]

private def mixed_11000001 : ℚ := (63065/131072:ℚ)

private def form_11000001 : CornerBilinear := cornerBilinearOf 0 shift_11000001 mixed_11000001

private theorem check_11000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000001) (cross:=mixed_11000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000001) (ps:=profiles) box_11000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt91 pt99 pt41 pt100 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw63,pw62,pw77,pw46] (by decide +kernel) (gx:=gap30Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private theorem check_1100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000 :=
  adaptiveCornerCheck_split box_1100000 false check_11000000 check_11000001

private def box_1100001 : RayRectangle := box_110000.half true true

private def box_11000010 : RayRectangle := box_1100001.half false false

private def box_110000100 : RayRectangle := box_11000010.half false false

private def box_1100001000 : RayRectangle := box_110000100.half false false

private def box_11000010000 : RayRectangle := box_1100001000.half true false

private def pw434 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (by decide +kernel)

private def pw435 := cornerPower qLo qHi (3103335/16777216:ℚ) (689278723735,689278723750) (by decide +kernel)

private def pw436 := cornerPower qLo qHi (42393/16777216:ℚ) (764148201,764148204) (by decide +kernel)

private def pw437 := cornerPower qLo qHi (16819609/16777216:ℚ) (10040078732677,10040078732680) (by decide +kernel)

private def pw438 := cornerPower qLo qHi (13673881/16777216:ℚ) (7231206980932,7231206980951) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw19,pw434,![pw435,pw436,pw437,pw438]⟩

private def pw439 := cornerPower qLo qHi (3230961/16777216:ℚ) (734744867512,734744867528) (by decide +kernel)

private def pw440 := cornerPower qLo qHi (439055/16777216:ℚ) (31064959811,31064959815) (by decide +kernel)

private def pw441 := cornerPower qLo qHi (16691983/16777216:ℚ) (9919599153214,9919599153218) (by decide +kernel)

private def pw442 := cornerPower qLo qHi (14070543/16777216:ℚ) (7566491346548,7566491346565) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw112,pw434,![pw439,pw440,pw441,pw442]⟩

private def gap34Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (3/16:ℚ) pw62.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw62 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000010000 : Fin 3 → ℚ := ![(16395649/16777216:ℚ), (-286145/262144:ℚ), (-893125/1048576:ℚ)]

private def mixed_11000010000 : ℚ := (140221/16384:ℚ)

private def form_11000010000 : CornerBilinear := cornerBilinearOf 0 shift_11000010000 mixed_11000010000

private theorem check_11000010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000010000) (cross:=mixed_11000010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000010000) (ps:=profiles) box_11000010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt79 pt101 pt97 pt102 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw76,pw141,pw27,pw53] (by decide +kernel) (gx:=gap17Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

private def box_11000010001 : RayRectangle := box_1100001000.half true true

private def pw443 := cornerPower qLo qHi (8270437/33554432:ℚ) (1086405198919,1086405198938) (by decide +kernel)

private def pw444 := cornerPower qLo qHi (1166747/33554432:ℚ) (48741532846,48741532851) (by decide +kernel)

private def pw445 := cornerPower qLo qHi (33672603/33554432:ℚ) (10055876205856,10055876205860) (by decide +kernel)

private def pw446 := cornerPower qLo qHi (26332571/33554432:ℚ) (6810393283007,6810393283027) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw112,pw13,![pw443,pw444,pw445,pw446]⟩

private def gap35Cap : ℚ := cornerBlendUpper qHi (3/16:ℚ) (1/4:ℚ) pw102.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((3/16:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw102 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000010001 : Fin 3 → ℚ := ![(1913411/2097152:ℚ), (957839/524288:ℚ), (-265169/524288:ℚ)]

private def mixed_11000010001 : ℚ := (-229601/32768:ℚ)

private def form_11000010001 : CornerBilinear := cornerBilinearOf 0 shift_11000010001 mixed_11000010001

private theorem check_11000010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000010001) (cross:=mixed_11000010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000010001) (ps:=profiles) box_11000010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt101 pt83 pt102 pt103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw44,pw113,pw27,pw243] (by decide +kernel) (gx:=gap17Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private theorem check_1100001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100001000 :=
  adaptiveCornerCheck_split box_1100001000 true check_11000010000 check_11000010001

private def box_1100001001 : RayRectangle := box_110000100.half false true

private def box_11000010010 : RayRectangle := box_1100001001.half true false

private def pw447 := cornerPower qLo qHi (6758775/33554432:ℚ) (788956901269,788956901286) (by decide +kernel)

private def pw448 := cornerPower qLo qHi (1629833/33554432:ℚ) (82790881291,82790881296) (by decide +kernel)

private def pw449 := cornerPower qLo qHi (33087113/33554432:ℚ) (9780160153259,9780160153263) (by decide +kernel)

private def pw450 := cornerPower qLo qHi (28892809/33554432:ℚ) (7889339364158,7889339364174) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw61,pw434,![pw447,pw448,pw449,pw450]⟩

private def shift_11000010010 : Fin 3 → ℚ := ![(16679953/16777216:ℚ), (-428297/262144:ℚ), (-487013/524288:ℚ)]

private def mixed_11000010010 : ℚ := (361343/32768:ℚ)

private def form_11000010010 : CornerBilinear := cornerBilinearOf 0 shift_11000010010 mixed_11000010010

private theorem check_11000010010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000010010) (cross:=mixed_11000010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000010010) (ps:=profiles) box_11000010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt97 pt102 pt98 pt104 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw76,pw113,pw18,pw53] (by decide +kernel) (gx:=gap18Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

private def box_11000010011 : RayRectangle := box_1100001001.half true true

private def pw451 := cornerPower qLo qHi (8340339/33554432:ℚ) (1100994785975,1100994785994) (by decide +kernel)

private def pw452 := cornerPower qLo qHi (2145421/33554432:ℚ) (127990743127,127990743134) (by decide +kernel)

private def pw453 := cornerPower qLo qHi (33602701/33554432:ℚ) (10022809725184,10022809725187) (by decide +kernel)

private def pw454 := cornerPower qLo qHi (27311245/33554432:ℚ) (7215909024918,7215909024937) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw61,pw13,![pw451,pw452,pw453,pw454]⟩

private def shift_11000010011 : Fin 3 → ℚ := ![(16718545/16777216:ℚ), (-226709/262144:ℚ), (-493445/524288:ℚ)]

private def mixed_11000010011 : ℚ := (226951/32768:ℚ)

private def form_11000010011 : CornerBilinear := cornerBilinearOf 0 shift_11000010011 mixed_11000010011

private theorem check_11000010011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000010011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000010011) (cross:=mixed_11000010011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000010011) (ps:=profiles) box_11000010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt102 pt103 pt104 pt105 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw44,pw120,pw27,pw97] (by decide +kernel) (gx:=gap18Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private theorem check_1100001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100001001 :=
  adaptiveCornerCheck_split box_1100001001 true check_11000010010 check_11000010011

private theorem check_110000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000100 :=
  adaptiveCornerCheck_split box_110000100 false check_1100001000 check_1100001001

private def box_110000101 : RayRectangle := box_11000010.half false true

private def box_1100001010 : RayRectangle := box_110000101.half true false

private def pw455 := cornerPower qLo qHi (1972191/8388608:ℚ) (1008020134559,1008020134577) (by decide +kernel)

private def pw456 := cornerPower qLo qHi (649249/8388608:ℚ) (173246741071,173246741078) (by decide +kernel)

private def pw457 := cornerPower qLo qHi (7989281/8388608:ℚ) (9256077906361,9256077906368) (by decide +kernel)

private def pw458 := cornerPower qLo qHi (7464993/8388608:ℚ) (8311990045581,8311990045594) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw42,pw434,![pw455,pw456,pw457,pw458]⟩

private def shift_1100001010 : Fin 3 → ℚ := ![(15269353/16777216:ℚ), (-75647/262144:ℚ), (-325065/1048576:ℚ)]

private def mixed_1100001010 : ℚ := (73725/65536:ℚ)

private def form_1100001010 : CornerBilinear := cornerBilinearOf 0 shift_1100001010 mixed_1100001010

private theorem check_1100001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100001010) (cross:=mixed_1100001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100001010) (ps:=profiles) box_1100001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt98 pt104 pt99 pt106 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw44,pw120,pw18,pw77] (by decide +kernel) (gx:=gap19Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

private def box_1100001011 : RayRectangle := box_110000101.half true true

private def pw459 := cornerPower qLo qHi (2269957/8388608:ℚ) (1259681466046,1259681466067) (by decide +kernel)

private def pw460 := cornerPower qLo qHi (875771/8388608:ℚ) (278405200647,278405200656) (by decide +kernel)

private def pw461 := cornerPower qLo qHi (8215803/8388608:ℚ) (9675471192134,9675471192139) (by decide +kernel)

private def pw462 := cornerPower qLo qHi (7167227/8388608:ℚ) (7792658756738,7792658756755) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw42,pw13,![pw459,pw460,pw461,pw462]⟩

private def shift_1100001011 : Fin 3 → ℚ := ![(8532311/8388608:ℚ), (-1252913/1048576:ℚ), (-28859/32768:ℚ)]

private def mixed_1100001011 : ℚ := (97625/16384:ℚ)

private def form_1100001011 : CornerBilinear := cornerBilinearOf 0 shift_1100001011 mixed_1100001011

private theorem check_1100001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100001011) (cross:=mixed_1100001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100001011) (ps:=profiles) box_1100001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt104 pt105 pt106 pt107 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw63,pw62,pw27,pw53] (by decide +kernel) (gx:=gap19Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private theorem check_110000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000101 :=
  adaptiveCornerCheck_split box_110000101 true check_1100001010 check_1100001011

private theorem check_11000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000010 :=
  adaptiveCornerCheck_split box_11000010 false check_110000100 check_110000101

private def box_11000011 : RayRectangle := box_1100001.half false true

private def pw463 := cornerPower qLo qHi (11128929/33554432:ℚ) (1739133774368,1739133774392) (by decide +kernel)

private def pw464 := cornerPower qLo qHi (5648287/33554432:ℚ) (593613129568,593613129582) (by decide +kernel)

private def pw465 := cornerPower qLo qHi (30814111/33554432:ℚ) (8736872398820,8736872398831) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw463,pw464,pw465,pw465]⟩

private def shift_11000011 : Fin 3 → ℚ := ![(15523479/16777216:ℚ), (-894429/2097152:ℚ), (-791343/2097152:ℚ)]

private def mixed_11000011 : ℚ := (58905/32768:ℚ)

private def form_11000011 : CornerBilinear := cornerBilinearOf 0 shift_11000011 mixed_11000011

private theorem check_11000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000011) (cross:=mixed_11000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000011) (ps:=profiles) box_11000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt99 pt107 pt100 pt108 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw132,pw102,pw18,pw18] (by decide +kernel) (gx:=gap30Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private theorem check_1100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100001 :=
  adaptiveCornerCheck_split box_1100001 false check_11000010 check_11000011

private theorem check_110000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000 :=
  adaptiveCornerCheck_split box_110000 true check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half false true

private def pw466 := cornerPower qLo qHi (7640647/16777216:ℚ) (2874703377775,2874703377802) (by decide +kernel)

private def pw467 := cornerPower qLo qHi (4942265/16777216:ℚ) (1441158089977,1441158089998) (by decide +kernel)

private def pw468 := cornerPower qLo qHi (13330873/16777216:ℚ) (6945820831744,6945820831764) (by decide +kernel)

private def pw469 := cornerPower qLo qHi (17525177/16777216:ℚ) (10715764957400,10715764957408) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw466,pw467,pw468,pw469]⟩

private def shift_110001 : Fin 3 → ℚ := ![(3532857/4194304:ℚ), (12025/1048576:ℚ), (-17059/524288:ℚ)]

private def mixed_110001 : ℚ := (-6161/1048576:ℚ)

private def form_110001 : CornerBilinear := cornerBilinearOf 0 shift_110001 mixed_110001

private theorem check_110001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110001) (cross:=mixed_110001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110001) (ps:=profiles) box_110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt108 pt42 pt109 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw172,pw77,pw356] (by decide +kernel) (gx:=gap15Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_11000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000 :=
  adaptiveCornerCheck_split box_11000 false check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half true true

private def box_110010 : RayRectangle := box_11001.half false false

private def box_1100100 : RayRectangle := box_110010.half false false

private def box_11001000 : RayRectangle := box_1100100.half false false

private def box_110010000 : RayRectangle := box_11001000.half true false

private def pw470 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw471 := cornerPower qLo qHi (5280161/16777216:ℚ) (1600418448100,1600418448123) (by decide +kernel)

private def pw472 := cornerPower qLo qHi (1011295/16777216:ℚ) (116572501577,116572501584) (by decide +kernel)

private def pw473 := cornerPower qLo qHi (17788511/16777216:ℚ) (10972087755242,10972087755252) (by decide +kernel)

private def pw474 := cornerPower qLo qHi (11497055/16777216:ℚ) (5493572938207,5493572938232) (by decide +kernel)

private def pt110 : CornerPoint qLo qHi := ⟨pw19,pw470,![pw471,pw472,pw473,pw474]⟩

private def pw475 := cornerPower qLo qHi (5855517/16777216:ℚ) (1885502111551,1885502111575) (by decide +kernel)

private def pw476 := cornerPower qLo qHi (1484515/16777216:ℚ) (214200279023,214200279032) (by decide +kernel)

private def pw477 := cornerPower qLo qHi (17213155/16777216:ℚ) (10414955223659,10414955223664) (by decide +kernel)

private def pw478 := cornerPower qLo qHi (11970275/16777216:ℚ) (5856248614957,5856248614981) (by decide +kernel)

private def pt111 : CornerPoint qLo qHi := ⟨pw61,pw470,![pw475,pw476,pw477,pw478]⟩

private def gap36Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw44.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110010000 : Fin 3 → ℚ := ![(3635277/4194304:ℚ), (1685735/1048576:ℚ), (-338793/1048576:ℚ)]

private def mixed_110010000 : ℚ := (-595957/131072:ℚ)

private def form_110010000 : CornerBilinear := cornerBilinearOf 0 shift_110010000 mixed_110010000

private theorem check_110010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110010000) (cross:=mixed_110010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110010000) (ps:=profiles) box_110010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt83 pt110 pt105 pt111 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw52,pw120,pw46,pw243] (by decide +kernel) (gx:=gap32Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private def box_110010001 : RayRectangle := box_11001000.half true true

private def pw479 := cornerPower qLo qHi (14219733/33554432:ℚ) (2564680909302,2564680909328) (by decide +kernel)

private def pw480 := cornerPower qLo qHi (4654635/33554432:ℚ) (436834887756,436834887768) (by decide +kernel)

private def pw481 := cornerPower qLo qHi (36111915/33554432:ℚ) (11234695318045,11234695318057) (by decide +kernel)

private def pw482 := cornerPower qLo qHi (21431851/33554432:ℚ) (4913866092653,4913866092680) (by decide +kernel)

private def pt112 : CornerPoint qLo qHi := ⟨pw61,pw3,![pw479,pw480,pw481,pw482]⟩

private def gap37Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw52.cert.values.hi

private theorem gap37 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_separated pw52 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw483 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def shift_110010001 : Fin 3 → ℚ := ![(13955427/16777216:ℚ), (-78643/262144:ℚ), (-482359/2097152:ℚ)]

private def mixed_110010001 : ℚ := (17703/32768:ℚ)

private def form_110010001 : CornerBilinear := cornerBilinearOf 0 shift_110010001 mixed_110010001

private theorem check_110010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110010001) (cross:=mixed_110010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110010001) (ps:=profiles) box_110010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt110 pt85 pt111 pt112 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw181,pw84,pw242,pw483] (by decide +kernel) (gx:=gap32Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

private theorem check_11001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001000 :=
  adaptiveCornerCheck_split box_11001000 true check_110010000 check_110010001

private def box_11001001 : RayRectangle := box_1100100.half false true

private def box_110010010 : RayRectangle := box_11001001.half true false

private def pw484 := cornerPower qLo qHi (3077019/8388608:ℚ) (2040112765182,2040112765207) (by decide +kernel)

private def pw485 := cornerPower qLo qHi (1117285/8388608:ℚ) (409566313721,409566313733) (by decide +kernel)

private def pw486 := cornerPower qLo qHi (8457317/8388608:ℚ) (10130130984605,10130130984609) (by decide +kernel)

private def pw487 := cornerPower qLo qHi (6360165/8388608:ℚ) (6448421282643,6448421282665) (by decide +kernel)

private def pt113 : CornerPoint qLo qHi := ⟨pw42,pw470,![pw484,pw485,pw486,pw487]⟩

private def shift_110010010 : Fin 3 → ℚ := ![(8101325/8388608:ℚ), (24193/1048576:ℚ), (-707995/1048576:ℚ)]

private def mixed_110010010 : ℚ := (142447/131072:ℚ)

private def form_110010010 : CornerBilinear := cornerBilinearOf 0 shift_110010010 mixed_110010010

private theorem check_110010010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110010010) (cross:=mixed_110010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110010010) (ps:=profiles) box_110010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt105 pt111 pt107 pt113 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw52,pw84,pw27,pw97] (by decide +kernel) (gx:=gap19Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private def box_110010011 : RayRectangle := box_11001001.half true true

private def pw488 := cornerPower qLo qHi (7631787/16777216:ℚ) (2869421744122,2869421744149) (by decide +kernel)

private def pw489 := cornerPower qLo qHi (2853973/16777216:ℚ) (603581389292,603581389307) (by decide +kernel)

private def pw490 := cornerPower qLo qHi (17534037/16777216:ℚ) (10724352673681,10724352673689) (by decide +kernel)

private def pw491 := cornerPower qLo qHi (11242581/16777216:ℚ) (5302102684289,5302102684315) (by decide +kernel)

private def pt114 : CornerPoint qLo qHi := ⟨pw42,pw3,![pw488,pw489,pw490,pw491]⟩

private def shift_110010011 : Fin 3 → ℚ := ![(2962231/4194304:ℚ), (1791931/1048576:ℚ), (8813/524288:ℚ)]

private def mixed_110010011 : ℚ := (-446799/131072:ℚ)

private def form_110010011 : CornerBilinear := cornerBilinearOf 0 shift_110010011 mixed_110010011

private theorem check_110010011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110010011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110010011) (cross:=mixed_110010011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110010011) (ps:=profiles) box_110010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt111 pt112 pt113 pt114 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw102,pw64,pw28] (by decide +kernel) (gx:=gap19Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

private theorem check_11001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001001 :=
  adaptiveCornerCheck_split box_11001001 true check_110010010 check_110010011

private theorem check_1100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100100 :=
  adaptiveCornerCheck_split box_1100100 false check_11001000 check_11001001

private def box_1100101 : RayRectangle := box_110010.half false true

private def box_11001010 : RayRectangle := box_1100101.half true false

private def box_110010100 : RayRectangle := box_11001010.half false false

private def pw492 := cornerPower qLo qHi (2530195/8388608:ℚ) (1496132671889,1496132671911) (by decide +kernel)

private def pw493 := cornerPower qLo qHi (1139821/8388608:ℚ) (422736854162,422736854174) (by decide +kernel)

private def pw494 := cornerPower qLo qHi (7955565/8388608:ℚ) (9194242440090,9194242440098) (by decide +kernel)

private def pw495 := cornerPower qLo qHi (7431277/8388608:ℚ) (8252566822764,8252566822778) (by decide +kernel)

private def pt115 : CornerPoint qLo qHi := ⟨pw434,pw13,![pw492,pw493,pw494,pw495]⟩

private def pw496 := cornerPower qLo qHi (12756245/33554432:ℚ) (2159100672506,2159100672531) (by decide +kernel)

private def pw497 := cornerPower qLo qHi (6118123/33554432:ℚ) (673758088373,673758088388) (by decide +kernel)

private def pw498 := cornerPower qLo qHi (33381099/33554432:ℚ) (9918248972286,9918248972290) (by decide +kernel)

private def pw499 := cornerPower qLo qHi (27089643/33554432:ℚ) (7123330731156,7123330731175) (by decide +kernel)

private def pt116 : CornerPoint qLo qHi := ⟨pw434,pw470,![pw496,pw497,pw498,pw499]⟩

private def shift_110010100 : Fin 3 → ℚ := ![(2325865/2097152:ℚ), (-588971/524288:ℚ), (-1158331/1048576:ℚ)]

private def mixed_110010100 : ℚ := (592783/131072:ℚ)

private def form_110010100 : CornerBilinear := cornerBilinearOf 0 shift_110010100 mixed_110010100

private theorem check_110010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110010100) (cross:=mixed_110010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110010100) (ps:=profiles) box_110010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt107 pt113 pt115 pt116 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw79,pw102,pw27,pw53] (by decide +kernel) (gx:=gap34Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private def box_110010101 : RayRectangle := box_11001010.half false true

private def pw500 := cornerPower qLo qHi (13374617/33554432:ℚ) (2327326679512,2327326679538) (by decide +kernel)

private def pw501 := cornerPower qLo qHi (7596903/33554432:ℚ) (949553839809,949553839827) (by decide +kernel)

private def pw502 := cornerPower qLo qHi (32762727/33554432:ℚ) (9628622916442,9628622916448) (by decide +kernel)

private def pw503 := cornerPower qLo qHi (28568423/33554432:ℚ) (7749412445087,7749412445103) (by decide +kernel)

private def pt117 : CornerPoint qLo qHi := ⟨pw13,pw470,![pw500,pw501,pw502,pw503]⟩

private def shift_110010101 : Fin 3 → ℚ := ![(17290475/16777216:ℚ), (-739127/1048576:ℚ), (-426911/524288:ℚ)]

private def mixed_110010101 : ℚ := (389777/131072:ℚ)

private def form_110010101 : CornerBilinear := cornerBilinearOf 0 shift_110010101 mixed_110010101

private theorem check_110010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110010101) (cross:=mixed_110010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110010101) (ps:=profiles) box_110010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt115 pt116 pt108 pt117 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw79,pw44,pw18,pw77] (by decide +kernel) (gx:=gap35Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private theorem check_11001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001010 :=
  adaptiveCornerCheck_split box_11001010 false check_110010100 check_110010101

private def box_11001011 : RayRectangle := box_1100101.half true true

private def pw504 := cornerPower qLo qHi (4100401/8388608:ℚ) (3215828645862,3215828645890) (by decide +kernel)

private def pw505 := cornerPower qLo qHi (2191055/8388608:ℚ) (1190991931575,1190991931595) (by decide +kernel)

private def pw506 := cornerPower qLo qHi (8482511/8388608:ℚ) (10178002441422,10178002441427) (by decide +kernel)

private def pw507 := cornerPower qLo qHi (6385359/8388608:ℚ) (6488953814817,6488953814839) (by decide +kernel)

private def pt118 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw504,pw505,pw506,pw507]⟩

private def shift_11001011 : Fin 3 → ℚ := ![(3546927/4194304:ℚ), (622539/1048576:ℚ), (-786857/2097152:ℚ)]

private def mixed_11001011 : ℚ := (-71489/262144:ℚ)

private def form_11001011 : CornerBilinear := cornerBilinearOf 0 shift_11001011 mixed_11001011

private theorem check_11001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11001011) (cross:=mixed_11001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11001011) (ps:=profiles) box_11001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt113 pt114 pt117 pt118 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw14,pw63,pw46,pw97] (by decide +kernel) (gx:=gap30Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

private theorem check_1100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100101 :=
  adaptiveCornerCheck_split box_1100101 true check_11001010 check_11001011

private theorem check_110010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110010 :=
  adaptiveCornerCheck_split box_110010 false check_1100100 check_1100101

private def box_110011 : RayRectangle := box_11001.half false true

private def box_1100110 : RayRectangle := box_110011.half true false

private def pw508 := cornerPower qLo qHi (17414549/33554432:ℚ) (3536250241763,3536250241790) (by decide +kernel)

private def pw509 := cornerPower qLo qHi (11945579/33554432:ℚ) (1945703505723,1945703505747) (by decide +kernel)

private def pw510 := cornerPower qLo qHi (28722795/33554432:ℚ) (7815886987634,7815886987649) (by decide +kernel)

private def pw511 := cornerPower qLo qHi (32917099/33554432:ℚ) (9700629029226,9700629029231) (by decide +kernel)

private def pt119 : CornerPoint qLo qHi := ⟨pw3,pw470,![pw508,pw509,pw510,pw511]⟩

private def shift_1100110 : Fin 3 → ℚ := ![(7258447/8388608:ℚ), (-182927/4194304:ℚ), (-260969/2097152:ℚ)]

private def mixed_1100110 : ℚ := (112433/524288:ℚ)

private def form_1100110 : CornerBilinear := cornerBilinearOf 0 shift_1100110 mixed_1100110

private theorem check_1100110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100110) (cross:=mixed_1100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100110) (ps:=profiles) box_1100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt108 pt117 pt109 pt119 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw114,pw52,pw18,pw46] (by decide +kernel) (gx:=gap15Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private def box_1100111 : RayRectangle := box_110011.half true true

private def box_11001110 : RayRectangle := box_1100111.half false false

private def box_110011100 : RayRectangle := box_11001110.half true false

private def pw512 := cornerPower qLo qHi (7/16:ℚ) (2697513854924,2697513854951) (by decide +kernel)

private def pw513 := cornerPower qLo qHi (14832757/33554432:ℚ) (2742119638753,2742119638780) (by decide +kernel)

private def pw514 := cornerPower qLo qHi (8235915/33554432:ℚ) (1079226471322,1079226471342) (by decide +kernel)

private def pw515 := cornerPower qLo qHi (33401739/33554432:ℚ) (9927970658201,9927970658205) (by decide +kernel)

private def pw516 := cornerPower qLo qHi (27110283/33554432:ℚ) (7131934827629,7131934827649) (by decide +kernel)

private def pt120 : CornerPoint qLo qHi := ⟨pw13,pw512,![pw513,pw514,pw515,pw516]⟩

private def pw517 := cornerPower qLo qHi (15273545/33554432:ℚ) (2872393265227,2872393265255) (by decide +kernel)

private def pw518 := cornerPower qLo qHi (9892279/33554432:ℚ) (1442949189879,1442949189901) (by decide +kernel)

private def pw519 := cornerPower qLo qHi (30863799/33554432:ℚ) (8759212317592,8759212317603) (by decide +kernel)

private def pt121 : CornerPoint qLo qHi := ⟨pw470,pw470,![pw517,pw518,pw519,pw519]⟩

private def pw520 := cornerPower qLo qHi (8184065/16777216:ℚ) (3205432465892,3205432465920) (by decide +kernel)

private def pw521 := cornerPower qLo qHi (5447423/16777216:ℚ) (1681512802201,1681512802224) (by decide +kernel)

private def pw522 := cornerPower qLo qHi (15933183/16777216:ℚ) (9214448311373,9214448311381) (by decide +kernel)

private def pw523 := cornerPower qLo qHi (14884607/16777216:ℚ) (8271983310363,8271983310376) (by decide +kernel)

private def pt122 : CornerPoint qLo qHi := ⟨pw470,pw512,![pw520,pw521,pw522,pw523]⟩

private def gap38Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (7/16:ℚ) pw52.cert.values.hi

private theorem gap38 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((7/16:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_separated pw52 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110011100 : Fin 3 → ℚ := ![(20311955/16777216:ℚ), (-991553/1048576:ℚ), (-568337/524288:ℚ)]

private def mixed_110011100 : ℚ := (363555/131072:ℚ)

private def form_110011100 : CornerBilinear := cornerBilinearOf 0 shift_110011100 mixed_110011100

private theorem check_110011100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110011100) (cross:=mixed_110011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110011100) (ps:=profiles) box_110011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt117 pt120 pt121 pt122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw14,pw132,pw18,pw77] (by decide +kernel) (gx:=gap36Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel) hx hy)

private def box_110011101 : RayRectangle := box_11001110.half true true

private def pw524 := cornerPower qLo qHi (8729509/16777216:ℚ) (3550573150940,3550573150968) (by decide +kernel)

private def pw525 := cornerPower qLo qHi (5950555/16777216:ℚ) (1934235907997,1934235908021) (by decide +kernel)

private def pw526 := cornerPower qLo qHi (16436315/16777216:ℚ) (9679866367347,9679866367352) (by decide +kernel)

private def pw527 := cornerPower qLo qHi (14339163/16777216:ℚ) (7796716587310,7796716587326) (by decide +kernel)

private def pt123 : CornerPoint qLo qHi := ⟨pw470,pw3,![pw524,pw525,pw526,pw527]⟩

private def gap39Cap : ℚ := cornerBlendUpper qHi (7/16:ℚ) (1/2:ℚ) pw181.cert.values.hi

private theorem gap39 : MomentBlendGap criticalQ ((7/16:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_separated pw181 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110011101 : Fin 3 → ℚ := ![(1418035/1048576:ℚ), (-1391967/1048576:ℚ), (-1476189/1048576:ℚ)]

private def mixed_110011101 : ℚ := (477959/131072:ℚ)

private def form_110011101 : CornerBilinear := cornerBilinearOf 0 shift_110011101 mixed_110011101

private theorem check_110011101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110011101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110011101) (cross:=mixed_110011101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110011101) (ps:=profiles) box_110011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt120 pt118 pt122 pt123 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw114,pw52,pw27,pw53] (by decide +kernel) (gx:=gap36Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel) hx hy)

private theorem check_11001110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001110 :=
  adaptiveCornerCheck_split box_11001110 true check_110011100 check_110011101

private def box_11001111 : RayRectangle := box_1100111.half false true

private def pw528 := cornerPower qLo qHi (19277451/33554432:ℚ) (4154311677724,4154311677751) (by decide +kernel)

private def pw529 := cornerPower qLo qHi (14276981/33554432:ℚ) (2581065364739,2581065364765) (by decide +kernel)

private def pw530 := cornerPower qLo qHi (31054197/33554432:ℚ) (8845010734496,8845010734506) (by decide +kernel)

private def pt124 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw528,pw529,pw530,pw530]⟩

private def shift_11001111 : Fin 3 → ℚ := ![(17386241/16777216:ℚ), (-1011565/2097152:ℚ), (-528017/1048576:ℚ)]

private def mixed_11001111 : ℚ := (322571/262144:ℚ)

private def form_11001111 : CornerBilinear := cornerBilinearOf 0 shift_11001111 mixed_11001111

private theorem check_11001111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11001111) (cross:=mixed_11001111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11001111) (ps:=profiles) box_11001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt121 pt123 pt119 pt124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw181,pw18,pw18] (by decide +kernel) (gx:=gap37Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

private theorem check_1100111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100111 :=
  adaptiveCornerCheck_split box_1100111 false check_11001110 check_11001111

private theorem check_110011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110011 :=
  adaptiveCornerCheck_split box_110011 true check_1100110 check_1100111

private theorem check_11001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001 :=
  adaptiveCornerCheck_split box_11001 false check_110010 check_110011

private theorem check_1100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100 :=
  adaptiveCornerCheck_split box_1100 true check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half false true

private def box_11010 : RayRectangle := box_1101.half true false

private def pw531 := cornerPower qLo qHi (11124445/16777216:ℚ) (5214069865569,5214069865595) (by decide +kernel)

private def pw532 := cornerPower qLo qHi (9847075/16777216:ℚ) (4297537027255,4297537027282) (by decide +kernel)

private def pw533 := cornerPower qLo qHi (22429987/16777216:ℚ) (15844488936968,15844488937020) (by decide +kernel)

private def pt125 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw531,pw532,pw532,pw533]⟩

private def shift_11010 : Fin 3 → ℚ := ![(3235463/4194304:ℚ), (80361/524288:ℚ), (-142015/2097152:ℚ)]

private def mixed_11010 : ℚ := (33809/524288:ℚ)

private def form_11010 : CornerBilinear := cornerBilinearOf 0 shift_11010 mixed_11010

private theorem check_11010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11010) (cross:=mixed_11010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11010) (ps:=profiles) box_11010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt109 pt43 pt125 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw103,pw115,pw182] (by decide +kernel) (gx:=gap16Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_11011 : RayRectangle := box_1101.half true true

private def pw534 := cornerPower qLo qHi (26425469/33554432:ℚ) (6848513200836,6848513200856) (by decide +kernel)

private def pw535 := cornerPower qLo qHi (23906179/33554432:ℚ) (5842928312008,5842928312032) (by decide +kernel)

private def pw536 := cornerPower qLo qHi (40683395/33554432:ℚ) (13570927371597,13570927371628) (by decide +kernel)

private def pt126 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw534,pw535,pw535,pw536]⟩

private def shift_11011 : Fin 3 → ℚ := ![(12279253/16777216:ℚ), (800717/4194304:ℚ), (378569/4194304:ℚ)]

private def mixed_11011 : ℚ := (-90211/1048576:ℚ)

private def form_11011 : CornerBilinear := cornerBilinearOf 0 shift_11011 mixed_11011

private theorem check_11011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11011) (cross:=mixed_11011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11011) (ps:=profiles) box_11011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt109 pt124 pt125 pt126 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw115,pw483,pw77,pw16] (by decide +kernel) (gx:=gap16Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_1101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1101 :=
  adaptiveCornerCheck_split box_1101 true check_11010 check_11011

private theorem check_110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110 :=
  adaptiveCornerCheck_split box_110 false check_1100 check_1101

private def box_111 : RayRectangle := box_11.half true true

private def box_1110 : RayRectangle := box_111.half false false

private def box_11100 : RayRectangle := box_1110.half false false

private def box_111000 : RayRectangle := box_11100.half false false

private def pw537 := cornerPower qLo qHi (12366095/16777216:ℚ) (6166128487177,6166128487200) (by decide +kernel)

private def pw538 := cornerPower qLo qHi (6508273/16777216:ℚ) (2229346728344,2229346728370) (by decide +kernel)

private def pw539 := cornerPower qLo qHi (21188337/16777216:ℚ) (14477004357488,14477004357527) (by decide +kernel)

private def pt127 : CornerPoint qLo qHi := ⟨pw42,pw0,![pw537,pw538,pw539,pw538]⟩

private def shift_111000 : Fin 3 → ℚ := ![(13306223/16777216:ℚ), (-226813/2097152:ℚ), (-160029/1048576:ℚ)]

private def mixed_111000 : ℚ := (6257/32768:ℚ)

private def form_111000 : CornerBilinear := cornerBilinearOf 0 shift_111000 mixed_111000

private theorem check_111000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111000) (cross:=mixed_111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111000) (ps:=profiles) box_111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt85 pt87 pt114 pt127 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw43,pw79,pw16,pw15] (by decide +kernel) (gx:=gap33Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_111001 : RayRectangle := box_11100.half false true

private def pw540 := cornerPower qLo qHi (6650353/8388608:ℚ) (6920924895151,6920924895171) (by decide +kernel)

private def pw541 := cornerPower qLo qHi (3835407/8388608:ℚ) (2892713429965,2892713429992) (by decide +kernel)

private def pw542 := cornerPower qLo qHi (10126863/8388608:ℚ) (13478023607311,13478023607341) (by decide +kernel)

private def pt128 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw540,pw541,pw542,pw541]⟩

private def shift_111001 : Fin 3 → ℚ := ![(1423637/2097152:ℚ), (845157/1048576:ℚ), (-21801/524288:ℚ)]

private def mixed_111001 : ℚ := (-91399/131072:ℚ)

private def form_111001 : CornerBilinear := cornerBilinearOf 0 shift_111001 mixed_111001

private theorem check_111001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111001) (cross:=mixed_111001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111001) (ps:=profiles) box_111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt114 pt127 pt118 pt128 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw115,pw45,pw29,pw28] (by decide +kernel) (gx:=gap30Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_11100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11100 :=
  adaptiveCornerCheck_split box_11100 false check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half false true

private def box_111010 : RayRectangle := box_11101.half true false

private def box_1110100 : RayRectangle := box_111010.half false false

private def box_11101000 : RayRectangle := box_1110100.half true false

private def pw543 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw544 := cornerPower qLo qHi (19626683/33554432:ℚ) (4274226225864,4274226225891) (by decide +kernel)

private def pw545 := cornerPower qLo qHi (9733445/33554432:ℚ) (1406400800957,1406400800978) (by decide +kernel)

private def pw546 := cornerPower qLo qHi (34899269/33554432:ℚ) (10642647193066,10642647193073) (by decide +kernel)

private def pw547 := cornerPower qLo qHi (22316357/33554432:ℚ) (5239151956473,5239151956498) (by decide +kernel)

private def pt129 : CornerPoint qLo qHi := ⟨pw13,pw543,![pw544,pw545,pw546,pw547]⟩

private def pw548 := cornerPower qLo qHi (5128769/8388608:ℚ) (4584905046931,4584905046958) (by decide +kernel)

private def pw549 := cornerPower qLo qHi (3259839/8388608:ℚ) (2235541832619,2235541832645) (by decide +kernel)

private def pw550 := cornerPower qLo qHi (8502719/8388608:ℚ) (10216460100714,10216460100718) (by decide +kernel)

private def pw551 := cornerPower qLo qHi (6405567/8388608:ℚ) (6521532482643,6521532482665) (by decide +kernel)

private def pt130 : CornerPoint qLo qHi := ⟨pw470,pw543,![pw548,pw549,pw550,pw551]⟩

private def gap40Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw14.cert.values.hi

private theorem gap40 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11101000 : Fin 3 → ℚ := ![(4185731/4194304:ℚ), (181827/1048576:ℚ), (-1465969/2097152:ℚ)]

private def mixed_11101000 : ℚ := (169021/262144:ℚ)

private def form_11101000 : CornerBilinear := cornerBilinearOf 0 shift_11101000 mixed_11101000

private theorem check_11101000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101000) (cross:=mixed_11101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101000) (ps:=profiles) box_11101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt118 pt129 pt123 pt130 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw47,pw79,pw46,pw97] (by decide +kernel) (gx:=gap36Cap) (gy:=gap40Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel) hx hy)

private def box_11101001 : RayRectangle := box_1110100.half true true

private def pw552 := cornerPower qLo qHi (2745809/4194304:ℚ) (5109558955284,5109558955311) (by decide +kernel)

private def pw553 := cornerPower qLo qHi (1448495/4194304:ℚ) (1854192465055,1854192465079) (by decide +kernel)

private def pw554 := cornerPower qLo qHi (4594223/4194304:ℚ) (11552838483152,11552838483166) (by decide +kernel)

private def pw555 := cornerPower qLo qHi (2497071/4194304:ℚ) (4395623224042,4395623224070) (by decide +kernel)

private def pt131 : CornerPoint qLo qHi := ⟨pw13,pw33,![pw552,pw553,pw554,pw555]⟩

private def pw556 := cornerPower qLo qHi (5956009/8388608:ℚ) (5811139590860,5811139590885) (by decide +kernel)

private def pw557 := cornerPower qLo qHi (3481175/8388608:ℚ) (2480854609449,2480854609476) (by decide +kernel)

private def pw558 := cornerPower qLo qHi (8724055/8388608:ℚ) (10641173528459,10641173528466) (by decide +kernel)

private def pw559 := cornerPower qLo qHi (5578327/8388608:ℚ) (5238017476705,5238017476731) (by decide +kernel)

private def pt132 : CornerPoint qLo qHi := ⟨pw470,pw33,![pw556,pw557,pw558,pw559]⟩

private def gap41Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (3/4:ℚ) pw47.cert.values.hi

private theorem gap41 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_separated pw47 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11101001 : Fin 3 → ℚ := ![(467277/8388608:ℚ), (3027307/1048576:ℚ), (1695705/2097152:ℚ)]

private def mixed_11101001 : ℚ := (-969171/262144:ℚ)

private def form_11101001 : CornerBilinear := cornerBilinearOf 0 shift_11101001 mixed_11101001

private theorem check_11101001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101001) (cross:=mixed_11101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101001) (ps:=profiles) box_11101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt129 pt131 pt130 pt132 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw483,pw181,pw242,pw28] (by decide +kernel) (gx:=gap36Cap) (gy:=gap41Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel) hx hy)

private theorem check_1110100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1110100 :=
  adaptiveCornerCheck_split box_1110100 true check_11101000 check_11101001

private def box_1110101 : RayRectangle := box_111010.half false true

private def box_11101010 : RayRectangle := box_1110101.half true false

private def box_111010100 : RayRectangle := box_11101010.half true false

private def pw560 := cornerPower qLo qHi (9/16:ℚ) (4017478628693,4017478628721) (by decide +kernel)

private def pw561 := cornerPower qLo qHi (18854051/33554432:ℚ) (4010626540325,4010626540353) (by decide +kernel)

private def pw562 := cornerPower qLo qHi (12603229/33554432:ℚ) (2118195619406,2118195619432) (by decide +kernel)

private def pw563 := cornerPower qLo qHi (33574749/33554432:ℚ) (10009598548836,10009598548839) (by decide +kernel)

private def pw564 := cornerPower qLo qHi (27283293/33554432:ℚ) (7204207259460,7204207259479) (by decide +kernel)

private def pt133 : CornerPoint qLo qHi := ⟨pw470,pw560,![pw561,pw562,pw563,pw564]⟩

private def pw565 := cornerPower qLo qHi (20356735/33554432:ℚ) (4528943845235,4528943845263) (by decide +kernel)

private def pw566 := cornerPower qLo qHi (15294849/33554432:ℚ) (2878746008444,2878746008471) (by decide +kernel)

private def pw567 := cornerPower qLo qHi (32072065/33554432:ℚ) (9308899278191,9308899278199) (by decide +kernel)

private def pw568 := cornerPower qLo qHi (29974913/33554432:ℚ) (8362758974389,8362758974402) (by decide +kernel)

private def pt134 : CornerPoint qLo qHi := ⟨pw3,pw560,![pw565,pw566,pw567,pw568]⟩

private def gap42Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (9/16:ℚ) pw14.cert.values.hi

private theorem gap42 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((9/16:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111010100 : Fin 3 → ℚ := ![(23511737/16777216:ℚ), (-2247273/2097152:ℚ), (-161713/131072:ℚ)]

private def mixed_111010100 : ℚ := (315749/131072:ℚ)

private def form_111010100 : CornerBilinear := cornerBilinearOf 0 shift_111010100 mixed_111010100

private theorem check_111010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111010100) (cross:=mixed_111010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111010100) (ps:=profiles) box_111010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt123 pt133 pt124 pt134 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw47,pw45,pw27,pw77] (by decide +kernel) (gx:=gap37Cap) (gy:=gap42Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel) hx hy)

private def box_111010101 : RayRectangle := box_11101010.half true true

private def pw569 := cornerPower qLo qHi (21688945/33554432:ℚ) (5007620813670,5007620813696) (by decide +kernel)

private def pw570 := cornerPower qLo qHi (16059791/33554432:ℚ) (3110256069271,3110256069298) (by decide +kernel)

private def pw571 := cornerPower qLo qHi (32837007/33554432:ℚ) (9663245767276,9663245767281) (by decide +kernel)

private def pw572 := cornerPower qLo qHi (28642703/33554432:ℚ) (7781372198498,7781372198514) (by decide +kernel)

private def pt135 : CornerPoint qLo qHi := ⟨pw3,pw543,![pw569,pw570,pw571,pw572]⟩

private def gap43Cap : ℚ := cornerBlendUpper qHi (9/16:ℚ) (5/8:ℚ) pw96.cert.values.hi

private theorem gap43 : MomentBlendGap criticalQ ((9/16:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_separated pw96 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw573 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def shift_111010101 : Fin 3 → ℚ := ![(26258447/16777216:ℚ), (-2364867/2097152:ℚ), (-799447/524288:ℚ)]

private def mixed_111010101 : ℚ := (328815/131072:ℚ)

private def form_111010101 : CornerBilinear := cornerBilinearOf 0 shift_111010101 mixed_111010101

private theorem check_111010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111010101) (cross:=mixed_111010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111010101) (ps:=profiles) box_111010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt133 pt130 pt134 pt135 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw573,pw14,pw27,pw53] (by decide +kernel) (gx:=gap37Cap) (gy:=gap43Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel) hx hy)

private theorem check_11101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11101010 :=
  adaptiveCornerCheck_split box_11101010 true check_111010100 check_111010101

private def box_11101011 : RayRectangle := box_1110101.half true true

private def pw574 := cornerPower qLo qHi (12320211/16777216:ℚ) (6129905151455,6129905151478) (by decide +kernel)

private def pw575 := cornerPower qLo qHi (8651309/16777216:ℚ) (3500293344966,3500293344994) (by decide +kernel)

private def pw576 := cornerPower qLo qHi (17039917/16777216:ℚ) (10249310728091,10249310728096) (by decide +kernel)

private def pw577 := cornerPower qLo qHi (12845613/16777216:ℚ) (6549373002489,6549373002511) (by decide +kernel)

private def pt136 : CornerPoint qLo qHi := ⟨pw3,pw33,![pw574,pw575,pw576,pw577]⟩

private def shift_11101011 : Fin 3 → ℚ := ![(2711349/2097152:ℚ), (-216033/524288:ℚ), (-2284257/2097152:ℚ)]

private def mixed_11101011 : ℚ := (357483/262144:ℚ)

private def form_11101011 : CornerBilinear := cornerBilinearOf 0 shift_11101011 mixed_11101011

private theorem check_11101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101011) (cross:=mixed_11101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101011) (ps:=profiles) box_11101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt130 pt132 pt135 pt136 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw43,pw114,pw46,pw97] (by decide +kernel) (gx:=gap37Cap) (gy:=gap41Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel) hx hy)

private theorem check_1110101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1110101 :=
  adaptiveCornerCheck_split box_1110101 true check_11101010 check_11101011

private theorem check_111010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111010 :=
  adaptiveCornerCheck_split box_111010 false check_1110100 check_1110101

private def box_111011 : RayRectangle := box_11101.half true true

private def pw578 := cornerPower qLo qHi (943907/1048576:ℚ) (8464740387333,8464740387346) (by decide +kernel)

private def pw579 := cornerPower qLo qHi (628957/1048576:ℚ) (4448070634589,4448070634616) (by decide +kernel)

private def pw580 := cornerPower qLo qHi (1153245/1048576:ℚ) (11627685931580,11627685931595) (by decide +kernel)

private def pt137 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw578,pw579,pw580,pw579]⟩

private def gap44Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw43.cert.values.hi

private theorem gap44 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111011 : Fin 3 → ℚ := ![(537533/1048576:ℚ), (1077335/1048576:ℚ), (244513/2097152:ℚ)]

private def mixed_111011 : ℚ := (-464831/524288:ℚ)

private def form_111011 : CornerBilinear := cornerBilinearOf 0 shift_111011 mixed_111011

private theorem check_111011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111011) (cross:=mixed_111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111011) (ps:=profiles) box_111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt131 pt128 pt136 pt137 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw53,pw47,pw190,pw28] (by decide +kernel) (gx:=gap15Cap) (gy:=gap44Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel) hx hy)

private theorem check_11101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11101 :=
  adaptiveCornerCheck_split box_11101 true check_111010 check_111011

private theorem check_1110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1110 :=
  adaptiveCornerCheck_split box_1110 false check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def box_11110 : RayRectangle := box_1111.half true false

private def box_111100 : RayRectangle := box_11110.half false false

private def box_1111000 : RayRectangle := box_111100.half true false

private def pw581 := cornerPower qLo qHi (11522275/16777216:ℚ) (5512685144495,5512685144520) (by decide +kernel)

private def pw582 := cornerPower qLo qHi (9449245/16777216:ℚ) (4025619590956,4025619590983) (by decide +kernel)

private def pw583 := cornerPower qLo qHi (13643549/16777216:ℚ) (7205799764365,7205799764383) (by decide +kernel)

private def pw584 := cornerPower qLo qHi (17837853/16777216:ℚ) (11020364444194,11020364444205) (by decide +kernel)

private def pt138 : CornerPoint qLo qHi := ⟨pw33,pw3,![pw581,pw582,pw583,pw584]⟩

private def pw585 := cornerPower qLo qHi (3140937/4194304:ℚ) (6323064815024,6323064815047) (by decide +kernel)

private def pw586 := cornerPower qLo qHi (2626231/4194304:ℚ) (4761396621522,4761396621549) (by decide +kernel)

private def pw587 := cornerPower qLo qHi (3674807/4194304:ℚ) (8109292069717,8109292069732) (by decide +kernel)

private def pw588 := cornerPower qLo qHi (4199095/4194304:ℚ) (10018110494316,10018110494319) (by decide +kernel)

private def pt139 : CornerPoint qLo qHi := ⟨pw33,pw543,![pw585,pw586,pw587,pw588]⟩

private def gap45Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw14.cert.values.hi

private theorem gap45 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1111000 : Fin 3 → ℚ := ![(17308323/16777216:ℚ), (-886987/4194304:ℚ), (-485719/1048576:ℚ)]

private def mixed_1111000 : ℚ := (82137/131072:ℚ)

private def form_1111000 : CornerBilinear := cornerBilinearOf 0 shift_1111000 mixed_1111000

private theorem check_1111000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111000) (cross:=mixed_1111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111000) (ps:=profiles) box_1111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt124 pt135 pt138 pt139 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw43,pw573,pw18,pw64] (by decide +kernel) (gx:=gap45Cap) (gy:=gap40Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel) hx hy)

private def box_1111001 : RayRectangle := box_111100.half true true

private def box_11110010 : RayRectangle := box_1111001.half false false

private def box_111100100 : RayRectangle := box_11110010.half true false

private def pw589 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (by decide +kernel)

private def pw590 := cornerPower qLo qHi (22765477/33554432:ℚ) (5407249326133,5407249326159) (by decide +kernel)

private def pw591 := cornerPower qLo qHi (17080411/33554432:ℚ) (3429313985281,3429313985309) (by decide +kernel)

private def pw592 := cornerPower qLo qHi (33857627/33554432:ℚ) (10143593890874,10143593890878) (by decide +kernel)

private def pw593 := cornerPower qLo qHi (27566171/33554432:ℚ) (7322953728169,7322953728188) (by decide +kernel)

private def pt140 : CornerPoint qLo qHi := ⟨pw3,pw589,![pw590,pw591,pw592,pw593]⟩

private def pw594 := cornerPower qLo qHi (23328833/33554432:ℚ) (5620860006614,5620860006639) (by decide +kernel)

private def pw595 := cornerPower qLo qHi (18614207/33554432:ℚ) (3930063908621,3930063908649) (by decide +kernel)

private def pw596 := cornerPower qLo qHi (31197119/33554432:ℚ) (8909617794105,8909617794115) (by decide +kernel)

private def pt141 : CornerPoint qLo qHi := ⟨pw543,pw543,![pw594,pw595,pw596,pw596]⟩

private def pw597 := cornerPower qLo qHi (24271049/33554432:ℚ) (5984902001946,5984902001970) (by decide +kernel)

private def pw598 := cornerPower qLo qHi (19769143/33554432:ℚ) (4323503040240,4323503040267) (by decide +kernel)

private def pw599 := cornerPower qLo qHi (32352055/33554432:ℚ) (9438032827793,9438032827800) (by decide +kernel)

private def pw600 := cornerPower qLo qHi (30254903/33554432:ℚ) (8486906056548,8486906056560) (by decide +kernel)

private def pt142 : CornerPoint qLo qHi := ⟨pw543,pw589,![pw597,pw598,pw599,pw600]⟩

private def gap46Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (11/16:ℚ) pw47.cert.values.hi

private theorem gap46 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((11/16:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentBlendGap_rational_separated pw47 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111100100 : Fin 3 → ℚ := ![(17785783/16777216:ℚ), (-110737/262144:ℚ), (-141305/262144:ℚ)]

private def mixed_111100100 : ℚ := (33579/32768:ℚ)

private def form_111100100 : CornerBilinear := cornerBilinearOf 0 shift_111100100 mixed_111100100

private theorem check_111100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111100100) (cross:=mixed_111100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111100100) (ps:=profiles) box_111100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt135 pt140 pt141 pt142 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw43,pw103,pw27,pw77] (by decide +kernel) (gx:=gap40Cap) (gy:=gap46Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel) hx hy)

private def box_111100101 : RayRectangle := box_11110010.half true true

private def pw601 := cornerPower qLo qHi (12768933/16777216:ℚ) (6487516344701,6487516344722) (by decide +kernel)

private def pw602 := cornerPower qLo qHi (10299739/16777216:ℚ) (4614838093770,4614838093797) (by decide +kernel)

private def pw603 := cornerPower qLo qHi (16591195/16777216:ℚ) (9824834646098,9824834646103) (by decide +kernel)

private def pw604 := cornerPower qLo qHi (14494043/16777216:ℚ) (7930613350447,7930613350462) (by decide +kernel)

private def pt143 : CornerPoint qLo qHi := ⟨pw543,pw33,![pw601,pw602,pw603,pw604]⟩

private def gap47Cap : ℚ := cornerBlendUpper qHi (11/16:ℚ) (3/4:ℚ) pw15.cert.values.hi

private theorem gap47 : MomentBlendGap criticalQ ((11/16:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap47Cap:ℝ) :=
  momentBlendGap_rational_separated pw15 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111100101 : Fin 3 → ℚ := ![(23708027/8388608:ℚ), (-1524457/524288:ℚ), (-3258881/1048576:ℚ)]

private def mixed_111100101 : ℚ := (4751/1024:ℚ)

private def form_111100101 : CornerBilinear := cornerBilinearOf 0 shift_111100101 mixed_111100101

private theorem check_111100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111100101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111100101) (cross:=mixed_111100101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111100101) (ps:=profiles) box_111100101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt140 pt136 pt142 pt143 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw28,pw47,pw27,pw53] (by decide +kernel) (gx:=gap40Cap) (gy:=gap47Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel) hx hy)

private theorem check_11110010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11110010 :=
  adaptiveCornerCheck_split box_11110010 true check_111100100 check_111100101

private def box_11110011 : RayRectangle := box_1111001.half false true

private def pw605 := cornerPower qLo qHi (27202515/33554432:ℚ) (7170429946059,7170429946078) (by decide +kernel)

private def pw606 := cornerPower qLo qHi (23129133/33554432:ℚ) (5544789412587,5544789412612) (by decide +kernel)

private def pw607 := cornerPower qLo qHi (31517741/33554432:ℚ) (9055183324009,9055183324018) (by decide +kernel)

private def pt144 : CornerPoint qLo qHi := ⟨pw33,pw33,![pw605,pw606,pw607,pw607]⟩

private def shift_11110011 : Fin 3 → ℚ := ![(16837213/16777216:ℚ), (-371581/2097152:ℚ), (-781951/2097152:ℚ)]

private def mixed_11110011 : ℚ := (67007/131072:ℚ)

private def form_11110011 : CornerBilinear := cornerBilinearOf 0 shift_11110011 mixed_11110011

private theorem check_11110011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11110011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11110011) (cross:=mixed_11110011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11110011) (ps:=profiles) box_11110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt141 pt143 pt139 pt144 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw115,pw483,pw18,pw27] (by decide +kernel) (gx:=gap41Cap) (gy:=gap41Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel) hx hy)

private theorem check_1111001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1111001 :=
  adaptiveCornerCheck_split box_1111001 false check_11110010 check_11110011

private theorem check_111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111100 :=
  adaptiveCornerCheck_split box_111100 true check_1111000 check_1111001

private def box_111101 : RayRectangle := box_11110.half false true

private def pw608 := cornerPower qLo qHi (30575439/33554432:ℚ) (8629858354722,8629858354733) (by decide +kernel)

private def pw609 := cornerPower qLo qHi (28144817/33554432:ℚ) (7568081411142,7568081411159) (by decide +kernel)

private def pw610 := cornerPower qLo qHi (36533425/33554432:ℚ) (11443247820618,11443247820632) (by decide +kernel)

private def pt145 : CornerPoint qLo qHi := ⟨pw0,pw33,![pw608,pw609,pw609,pw610]⟩

private def shift_111101 : Fin 3 → ℚ := ![(12239323/16777216:ℚ), (797395/4194304:ℚ), (6177/2097152:ℚ)]

private def mixed_111101 : ℚ := (7995/1048576:ℚ)

private def form_111101 : CornerBilinear := cornerBilinearOf 0 shift_111101 mixed_111101

private theorem check_111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111101) (cross:=mixed_111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111101) (ps:=profiles) box_111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt138 pt144 pt126 pt145 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw77,pw243,pw17,pw190] (by decide +kernel) (gx:=gap44Cap) (gy:=gap45Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel) hx hy)

private theorem check_11110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11110 :=
  adaptiveCornerCheck_split box_11110 false check_111100 check_111101

private def box_11111 : RayRectangle := box_1111.half true true

private def box_111110 : RayRectangle := box_11111.half false false

private def box_1111100 : RayRectangle := box_111110.half true false

private def box_11111000 : RayRectangle := box_1111100.half false false

private def pw611 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw612 := cornerPower qLo qHi (27920711/33554432:ℚ) (7472791678504,7472791678521) (by decide +kernel)

private def pw613 := cornerPower qLo qHi (18216633/33554432:ℚ) (3797854499419,3797854499447) (by decide +kernel)

private def pw614 := cornerPower qLo qHi (34993849/33554432:ℚ) (10688397668781,10688397668789) (by decide +kernel)

private def pw615 := cornerPower qLo qHi (22410937/33554432:ℚ) (5274388531590,5274388531616) (by decide +kernel)

private def pt146 : CornerPoint qLo qHi := ⟨pw3,pw611,![pw612,pw613,pw614,pw615]⟩

private def pw616 := cornerPower qLo qHi (7193427/8388608:ℚ) (7837856696162,7837856696178) (by decide +kernel)

private def pw617 := cornerPower qLo qHi (5389485/8388608:ℚ) (4959765374262,4959765374288) (by decide +kernel)

private def pw618 := cornerPower qLo qHi (8535213/8388608:ℚ) (10278411295757,10278411295762) (by decide +kernel)

private def pw619 := cornerPower qLo qHi (6438061/8388608:ℚ) (6574044376569,6574044376590) (by decide +kernel)

private def pt147 : CornerPoint qLo qHi := ⟨pw543,pw611,![pw616,pw617,pw618,pw619]⟩

private def gap48Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw43.cert.values.hi

private theorem gap48 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap48Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11111000 : Fin 3 → ℚ := ![(2059379/2097152:ℚ), (466513/1048576:ℚ), (-1360925/2097152:ℚ)]

private def mixed_11111000 : ℚ := (44447/262144:ℚ)

private def form_11111000 : CornerBilinear := cornerBilinearOf 0 shift_11111000 mixed_11111000

private theorem check_11111000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11111000) (cross:=mixed_11111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11111000) (ps:=profiles) box_11111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt136 pt146 pt143 pt147 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw97,pw573,pw46,pw97] (by decide +kernel) (gx:=gap40Cap) (gy:=gap48Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel) hx hy)

private def box_11111001 : RayRectangle := box_1111100.half false true

private def box_111110010 : RayRectangle := box_11111001.half true false

private def pw620 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (by decide +kernel)

private def pw621 := cornerPower qLo qHi (26842029/33554432:ℚ) (7020408326638,7020408326658) (by decide +kernel)

private def pw622 := cornerPower qLo qHi (21392467/33554432:ℚ) (4899561717031,4899561717057) (by decide +kernel)

private def pw623 := cornerPower qLo qHi (33975379/33554432:ℚ) (10199565005072,10199565005076) (by decide +kernel)

private def pw624 := cornerPower qLo qHi (27683923/33554432:ℚ) (7372594561385,7372594561403) (by decide +kernel)

private def pt148 : CornerPoint qLo qHi := ⟨pw543,pw620,![pw621,pw622,pw623,pw624]⟩

private def pw625 := cornerPower qLo qHi (14118609/16777216:ℚ) (7607499872057,7607499872074) (by decide +kernel)

private def pw626 := cornerPower qLo qHi (12095791/16777216:ℚ) (5953873698788,5953873698812) (by decide +kernel)

private def pw627 := cornerPower qLo qHi (16290095/16777216:ℚ) (9543735130825,9543735130831) (by decide +kernel)

private def pw628 := cornerPower qLo qHi (15241519/16777216:ℚ) (8588559079831,8588559079842) (by decide +kernel)

private def pt149 : CornerPoint qLo qHi := ⟨pw33,pw620,![pw625,pw626,pw627,pw628]⟩

private def gap49Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (13/16:ℚ) pw43.cert.values.hi

private theorem gap49 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((13/16:ℚ):ℝ) (gap49Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111110010 : Fin 3 → ℚ := ![(31380151/16777216:ℚ), (-2801017/2097152:ℚ), (-1602887/1048576:ℚ)]

private def mixed_111110010 : ℚ := (67365/32768:ℚ)

private def form_111110010 : CornerBilinear := cornerBilinearOf 0 shift_111110010 mixed_111110010

private theorem check_111110010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111110010) (cross:=mixed_111110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111110010) (ps:=profiles) box_111110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt143 pt148 pt144 pt149 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw243,pw43,pw27,pw17] (by decide +kernel) (gx:=gap41Cap) (gy:=gap49Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel) hx hy)

private def box_111110011 : RayRectangle := box_11111001.half true true

private def pw629 := cornerPower qLo qHi (29335207/33554432:ℚ) (8081657186997,8081657187012) (by decide +kernel)

private def pw630 := cornerPower qLo qHi (25190745/33554432:ℚ) (6348309536284,6348309536306) (by decide +kernel)

private def pw631 := cornerPower qLo qHi (33579353/33554432:ℚ) (10011774131598,10011774131601) (by decide +kernel)

private def pw632 := cornerPower qLo qHi (29385049/33554432:ℚ) (8103431348197,8103431348211) (by decide +kernel)

private def pt150 : CornerPoint qLo qHi := ⟨pw33,pw611,![pw629,pw630,pw631,pw632]⟩

private def gap50Cap : ℚ := cornerBlendUpper qHi (13/16:ℚ) (7/8:ℚ) pw115.cert.values.hi

private theorem gap50 : MomentBlendGap criticalQ ((13/16:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap50Cap:ℝ) :=
  momentBlendGap_rational_separated pw115 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111110011 : Fin 3 → ℚ := ![(76212809/16777216:ℚ), (-10136007/2097152:ℚ), (-5051553/1048576:ℚ)]

private def mixed_111110011 : ℚ := (416845/65536:ℚ)

private def form_111110011 : CornerBilinear := cornerBilinearOf 0 shift_111110011 mixed_111110011

private theorem check_111110011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111110011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111110011) (cross:=mixed_111110011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111110011) (ps:=profiles) box_111110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt148 pt147 pt149 pt150 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw97,pw28,pw27,pw77] (by decide +kernel) (gx:=gap41Cap) (gy:=gap50Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap50) hp (by decide +kernel) hx hy)

private theorem check_11111001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11111001 :=
  adaptiveCornerCheck_split box_11111001 true check_111110010 check_111110011

private theorem check_1111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1111100 :=
  adaptiveCornerCheck_split box_1111100 false check_11111000 check_11111001

private def box_1111101 : RayRectangle := box_111110.half true true

private def pw633 := cornerPower qLo qHi (32912679/33554432:ℚ) (9698564587887,9698564587892) (by decide +kernel)

private def pw634 := cornerPower qLo qHi (25807577/33554432:ℚ) (6596446723817,6596446723839) (by decide +kernel)

private def pw635 := cornerPower qLo qHi (34196185/33554432:ℚ) (10304826904330,10304826904335) (by decide +kernel)

private def pt151 : CornerPoint qLo qHi := ⟨pw33,pw0,![pw633,pw634,pw635,pw634]⟩

private def gap51Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw97.cert.values.hi

private theorem gap51 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap51Cap:ℝ) :=
  momentBlendGap_rational_separated pw97 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1111101 : Fin 3 → ℚ := ![(-5214269/8388608:ℚ), (11831921/4194304:ℚ), (2399157/2097152:ℚ)]

private def mixed_1111101 : ℚ := (-1293159/524288:ℚ)

private def form_1111101 : CornerBilinear := cornerBilinearOf 0 shift_1111101 mixed_1111101

private theorem check_1111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111101) (cross:=mixed_1111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111101) (ps:=profiles) box_1111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt146 pt137 pt150 pt151 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw28,pw242,pw53] (by decide +kernel) (gx:=gap45Cap) (gy:=gap51Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) hp (by decide +kernel) hx hy)

private theorem check_111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111110 :=
  adaptiveCornerCheck_split box_111110 true check_1111100 check_1111101

private def box_111111 : RayRectangle := box_11111.half false true

private def box_1111110 : RayRectangle := box_111111.half true false

private def pw636 := cornerPower qLo qHi (8160327/8388608:ℚ) (9572126808065,9572126808071) (by decide +kernel)

private def pw637 := cornerPower qLo qHi (7568313/8388608:ℚ) (8495065528349,8495065528361) (by decide +kernel)

private def pw638 := cornerPower qLo qHi (8616889/8388608:ℚ) (10434739487484,10434739487490) (by decide +kernel)

private def pt152 : CornerPoint qLo qHi := ⟨pw0,pw611,![pw636,pw637,pw637,pw638]⟩

private def shift_1111110 : Fin 3 → ℚ := ![(13692439/16777216:ℚ), (210221/2097152:ℚ), (-236009/2097152:ℚ)]

private def mixed_1111110 : ℚ := (66823/524288:ℚ)

private def form_1111110 : CornerBilinear := cornerBilinearOf 0 shift_1111110 mixed_1111110

private theorem check_1111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111110) (cross:=mixed_1111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111110) (ps:=profiles) box_1111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt144 pt150 pt145 pt152 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw53,pw27,pw64] (by decide +kernel) (gx:=gap44Cap) (gy:=gap48Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel) hx hy)

private def box_1111111 : RayRectangle := box_111111.half true true

private def box_11111110 : RayRectangle := box_1111111.half false false

private def box_111111100 : RayRectangle := box_11111110.half true false

private def pw639 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw640 := cornerPower qLo qHi (242097/262144:ℚ) (8815333167586,8815333167596) (by decide +kernel)

private def pw641 := cornerPower qLo qHi (200271/262144:ℚ) (6526543596191,6526543596213) (by decide +kernel)

private def pw642 := cornerPower qLo qHi (265807/262144:ℚ) (10222373941031,10222373941036) (by decide +kernel)

private def pw643 := cornerPower qLo qHi (216655/262144:ℚ) (7392830394125,7392830394143) (by decide +kernel)

private def pt153 : CornerPoint qLo qHi := ⟨pw33,pw639,![pw640,pw641,pw642,pw643]⟩

private def pw644 := cornerPower qLo qHi (241933/262144:ℚ) (8805870227319,8805870227330) (by decide +kernel)

private def pw645 := cornerPower qLo qHi (216819/262144:ℚ) (7401701974616,7401701974634) (by decide +kernel)

private def pw646 := cornerPower qLo qHi (249587/262144:ℚ) (9251493140781,9251493140789) (by decide +kernel)

private def pt154 : CornerPoint qLo qHi := ⟨pw611,pw611,![pw644,pw645,pw646,pw646]⟩

private def pw647 := cornerPower qLo qHi (31997967/33554432:ℚ) (9274834683698,9274834683706) (by decide +kernel)

private def pw648 := cornerPower qLo qHi (28819441/33554432:ℚ) (7857610556044,7857610556060) (by decide +kernel)

private def pw649 := cornerPower qLo qHi (33013745/33554432:ℚ) (9745809822539,9745809822544) (by decide +kernel)

private def pw650 := cornerPower qLo qHi (30916593/33554432:ℚ) (8782971768754,8782971768764) (by decide +kernel)

private def pt155 : CornerPoint qLo qHi := ⟨pw611,pw639,![pw647,pw648,pw649,pw650]⟩

private def gap52Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (15/16:ℚ) pw97.cert.values.hi

private theorem gap52 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap52Cap:ℝ) :=
  momentBlendGap_rational_separated pw97 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111111100 : Fin 3 → ℚ := ![(72684181/16777216:ℚ), (-8252389/2097152:ℚ), (-4340629/1048576:ℚ)]

private def mixed_111111100 : ℚ := (311333/65536:ℚ)

private def form_111111100 : CornerBilinear := cornerBilinearOf 0 shift_111111100 mixed_111111100

private theorem check_111111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111111100) (cross:=mixed_111111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111111100) (ps:=profiles) box_111111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt150 pt153 pt154 pt155 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw97,pw27,pw17] (by decide +kernel) (gx:=gap48Cap) (gy:=gap52Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) hp (by decide +kernel) hx hy)

private def box_111111101 : RayRectangle := box_11111110.half true true

private def pw651 := cornerPower qLo qHi (33220127/33554432:ℚ) (9842549939978,9842549939982) (by decide +kernel)

private def pw652 := cornerPower qLo qHi (29694433/33554432:ℚ) (8239072905263,8239072905276) (by decide +kernel)

private def pw653 := cornerPower qLo qHi (33888737/33554432:ℚ) (10158370372026,10158370372030) (by decide +kernel)

private def pt156 : CornerPoint qLo qHi := ⟨pw611,pw0,![pw651,pw652,pw653,pw652]⟩

private def gap53Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (1:ℚ) pw77.cert.values.hi

private theorem gap53 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((1:ℚ):ℝ) (gap53Cap:ℝ) :=
  momentBlendGap_rational_separated pw77 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111111101 : Fin 3 → ℚ := ![(83899321/16777216:ℚ), (-1180493/262144:ℚ), (-5088305/1048576:ℚ)]

private def mixed_111111101 : ℚ := (702103/131072:ℚ)

private def form_111111101 : CornerBilinear := cornerBilinearOf 0 shift_111111101 mixed_111111101

private theorem check_111111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111111101) (cross:=mixed_111111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111111101) (ps:=profiles) box_111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt153 pt151 pt155 pt156 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw53,pw27,pw77] (by decide +kernel) (gx:=gap48Cap) (gy:=gap53Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) hp (by decide +kernel) hx hy)

private theorem check_11111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11111110 :=
  adaptiveCornerCheck_split box_11111110 true check_111111100 check_111111101

private def box_11111111 : RayRectangle := box_1111111.half false true

private def pw654 := cornerPower qLo qHi (8675343/8388608:ℚ) (10547154512249,10547154512256) (by decide +kernel)

private def pw655 := cornerPower qLo qHi (8101873/8388608:ℚ) (9463678605749,9463678605756) (by decide +kernel)

private def pt157 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw654,pw655,pw655,pw655]⟩

private def shift_11111111 : Fin 3 → ℚ := ![(5683803/4194304:ℚ), (-925205/2097152:ℚ), (-188003/262144:ℚ)]

private def mixed_11111111 : ℚ := (192639/262144:ℚ)

private def form_11111111 : CornerBilinear := cornerBilinearOf 0 shift_11111111 mixed_11111111

private theorem check_11111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11111111) (cross:=mixed_11111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11111111) (ps:=profiles) box_11111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt154 pt156 pt152 pt157 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw46,pw17,pw27,pw27] (by decide +kernel) (gx:=gap51Cap) (gy:=gap51Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) hp (by decide +kernel) hx hy)

private theorem check_1111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1111111 :=
  adaptiveCornerCheck_split box_1111111 false check_11111110 check_11111111

private theorem check_111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111111 :=
  adaptiveCornerCheck_split box_111111 true check_1111110 check_1111111

private theorem check_11111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11111 :=
  adaptiveCornerCheck_split box_11111 false check_111110 check_111111

private theorem check_1111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1111 :=
  adaptiveCornerCheck_split box_1111 true check_11110 check_11111

private theorem check_111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111 :=
  adaptiveCornerCheck_split box_111 false check_1110 check_1111

private theorem check_11 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11 :=
  adaptiveCornerCheck_split box_11 true check_110 check_111

private theorem check_1 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_split box_1 false check_10 check_11

private theorem check_root : AdaptiveCornerCheck 0 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root true check_0 check_1

def weights : Fin 8 → Fin 4 → ℚ := ![![(47/100:ℚ), (73/200:ℚ), (27/200:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (73/200:ℚ), (31/200:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (61/160:ℚ), (19/160:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (321/800:ℚ), (19/160:ℚ), (1/100:ℚ)], ![(389/800:ℚ), (73/200:ℚ), (19/160:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (73/200:ℚ), (19/160:ℚ), (21/800:ℚ)], ![(49/100:ℚ), (73/200:ℚ), (27/200:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (61/160:ℚ), (19/160:ℚ), (1/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(162842627/1000000000:ℚ), (605963/1562500:ℚ), (449341053/1000000000:ℚ)], ![(20457649/125000000:ℚ), (36879783/100000000:ℚ), (233770489/500000000:ℚ)], ![(145931647/1000000000:ℚ), (101030409/250000000:ℚ), (449946717/1000000000:ℚ)], ![(127879251/1000000000:ℚ), (100888539/250000000:ℚ), (468566593/1000000000:ℚ)], ![(29492319/200000000:ℚ), (391526321/1000000000:ℚ), (115253021/250000000:ℚ)], ![(143222039/1000000000:ℚ), (388316229/1000000000:ℚ), (117115433/250000000:ℚ)], ![(143878479/1000000000:ℚ), (93027313/250000000:ℚ), (484012269/1000000000:ℚ)], ![(127816069/1000000000:ℚ), (193786583/500000000:ℚ), (96922153/200000000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 8, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 0 x y) h := by
  have hX : box_root.horizontal.Contains x := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hx
  have hY : box_root.vertical.Contains y := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hy
  obtain ⟨h,H⟩ := check_root x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaSeamThinStrip111101Chart0
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(47/100:ℚ), (73/200:ℚ), (27/200:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (73/200:ℚ), (31/200:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (61/160:ℚ), (19/160:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (321/800:ℚ), (19/160:ℚ), (1/100:ℚ)], ![(389/800:ℚ), (73/200:ℚ), (19/160:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (73/200:ℚ), (19/160:ℚ), (21/800:ℚ)], ![(49/100:ℚ), (73/200:ℚ), (27/200:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (61/160:ℚ), (19/160:ℚ), (1/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(162842627/1000000000:ℚ), (605963/1562500:ℚ), (449341053/1000000000:ℚ)], ![(20457649/125000000:ℚ), (36879783/100000000:ℚ), (233770489/500000000:ℚ)], ![(145931647/1000000000:ℚ), (101030409/250000000:ℚ), (449946717/1000000000:ℚ)], ![(127879251/1000000000:ℚ), (100888539/250000000:ℚ), (468566593/1000000000:ℚ)], ![(29492319/200000000:ℚ), (391526321/1000000000:ℚ), (115253021/250000000:ℚ)], ![(143222039/1000000000:ℚ), (388316229/1000000000:ℚ), (117115433/250000000:ℚ)], ![(143878479/1000000000:ℚ), (93027313/250000000:ℚ), (484012269/1000000000:ℚ)], ![(127816069/1000000000:ℚ), (193786583/500000000:ℚ), (96922153/200000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  obtain ⟨h,H⟩ := HlawkaSeamThinStrip111101Chart0.verified x y hx hy
  refine ⟨h,?_⟩
  intro j
  have Hj := H j
  fin_cases j <;> exact Hj


#print axioms solution

