-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_budget_thin_weight_interior_strip_ray95_group_31
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:11:09.037769+00:00
-- url     : https://prove2.me/submissions/bff08f50-cd5a-447e-a5dd-9b8eb1edc32c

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

private theorem PowerRowCertificate.sound {b : PowerRowCertificate} {c : ℚ} {arg : RatInterval}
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

namespace HlawkaSeamThinStrip111110Chart1

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(47/100:ℚ), (321/800:ℚ), (79/800:ℚ), (3/100:ℚ)],![(3175287/25000000:ℚ), (422966803/1000000000:ℚ), (450021717/1000000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (321/800:ℚ), (19/160:ℚ), (1/100:ℚ)],![(127877991/1000000000:ℚ), (403133553/1000000000:ℚ), (58623557/125000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (167/400:ℚ), (33/400:ℚ), (3/100:ℚ)],![(22180207/200000000:ℚ), (109083047/250000000:ℚ), (452766777/1000000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (671/1600:ℚ), (33/400:ℚ), (9/320:ℚ)],![(109143043/1000000000:ℚ), (109196929/250000000:ℚ), (454069241/1000000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (671/1600:ℚ), (161/1600:ℚ), (1/100:ℚ)],![(109927381/1000000000:ℚ), (421358783/1000000000:ℚ), (117178459/250000000:ℚ)]⟩,
  ⟨![(389/800:ℚ), (321/800:ℚ), (33/400:ℚ), (3/100:ℚ)],![(6934579/62500000:ℚ), (85639579/200000000:ℚ), (460848841/1000000000:ℚ)]⟩,
  ⟨![(781/1600:ℚ), (671/1600:ℚ), (33/400:ℚ), (1/100:ℚ)],![(92050901/1000000000:ℚ), (42550079/100000000:ℚ), (482448309/1000000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (321/800:ℚ), (33/400:ℚ), (21/800:ℚ)],![(53717079/500000000:ℚ), (425004009/1000000000:ℚ), (467561833/1000000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (321/800:ℚ), (79/800:ℚ), (1/100:ℚ)],![(10817041/100000000:ℚ), (408008231/1000000000:ℚ), (483821359/1000000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (167/400:ℚ), (33/400:ℚ), (1/100:ℚ)],![(23003049/250000000:ℚ), (423385413/1000000000:ℚ), (484602391/1000000000:ℚ)]⟩
]

private def profiles : List CornerProfile := rayProfiles.map (fun p => cornerProfileOf 1 p.weights p.coefficients)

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

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (1056301/16777216:ℚ) (124901452579,124901452586) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (32498131/16777216:ℚ) (28516993567085,28516993567289) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw2,pw1]⟩

private def pw3 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (4001751/16777216:ℚ) (1031356133293,1031356133312) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (12775465/16777216:ℚ) (6492777171381,6492777171403) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (20778967/16777216:ℚ) (14036196748184,14036196748219) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (87871/16777216:ℚ) (2426049861,2426049864) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (33466561/16777216:ℚ) (29875576322498,29875576322721) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw7,pw7,pw7,pw8]⟩

private def pw9 := cornerPower qLo qHi (4510257/8388608:ℚ) (3739991861184,3739991861212) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (3878351/8388608:ℚ) (2944216506413,2944216506441) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (12266959/8388608:ℚ) (18263891865890,18263891865967) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw9,pw10,pw10,pw11]⟩

private def gap0Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw12 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def gap1Cap : ℚ := 4*(pw12.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw12 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw13 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def pw14 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def pw15 := cornerPower (2-qHi) (2-qLo) (16/31:ℚ) (7599480737076,7599480737133) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (by decide +kernel)

private def shift_0 : Fin 3 → ℚ := ![(11758453/16777216:ℚ), (3754951/16777216:ℚ), (2786521/16777216:ℚ)]

private def mixed_0 : ℚ := (-3874591/16777216:ℚ)

private def form_0 : CornerBilinear := cornerBilinearOf 1 shift_0 mixed_0

private theorem check_0 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0) (cross:=mixed_0)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0) (ps:=profiles) box_0 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw13,pw14,pw15,pw16] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_1 : RayRectangle := box_root.half true true

private def box_10 : RayRectangle := box_1.half true false

private def box_100 : RayRectangle := box_10.half false false

private def box_1000 : RayRectangle := box_100.half true false

private def box_10000 : RayRectangle := box_1000.half false false

private def pw17 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw18 := cornerPower qLo qHi (11383973/33554432:ℚ) (1802726278304,1802726278328) (by decide +kernel)

private def pw19 := cornerPower qLo qHi (30559067/33554432:ℚ) (8622535445216,8622535445228) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (36549797/33554432:ℚ) (11451376810037,11451376810050) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw17,![pw18,pw19,pw20,pw18]⟩

private def pw21 := cornerPower qLo qHi (9777021/33554432:ℚ) (1416393362464,1416393362485) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (23777411/33554432:ℚ) (5793124557208,5793124557233) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (26554237/33554432:ℚ) (6901481819294,6901481819315) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (7000195/33554432:ℚ) (834087310642,834087310659) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw12,pw3,![pw21,pw22,pw23,pw24]⟩

private def pw25 := cornerPower qLo qHi (6714737/16777216:ℚ) (2342474404998,2342474405024) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (14256783/16777216:ℚ) (7725840820779,7725840820795) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (10909041/16777216:ℚ) (5054959664985,5054959665012) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (1673871/16777216:ℚ) (259093100560,259093100570) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw12,pw17,![pw25,pw26,pw27,pw28]⟩

private def pw29 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap2Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw29.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw29 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw30 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def gap3Cap : ℚ := 4*(pw30.cert.values.hi)

private theorem gap3 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_uniform pw30 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw31 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def pw32 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def pw33 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (by decide +kernel)

private def pw34 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def shift_10000 : Fin 3 → ℚ := ![(6615089/8388608:ℚ), (1306669/4194304:ℚ), (269869/4194304:ℚ)]

private def mixed_10000 : ℚ := (-135991/1048576:ℚ)

private def form_10000 : CornerBilinear := cornerBilinearOf 1 shift_10000 mixed_10000

private theorem check_10000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10000) (cross:=mixed_10000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10000) (ps:=profiles) box_10000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw31,pw32,pw33,pw34] (by decide +kernel) (gx:=gap2Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_10001 : RayRectangle := box_1000.half false true

private def pw35 := cornerPower qLo qHi (2946835/8388608:ℚ) (1905011137152,1905011137177) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (5441773/8388608:ℚ) (5036248187930,5036248187956) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw35,pw36,pw35,pw36]⟩

private def pw37 := cornerPower qLo qHi (7943853/16777216:ℚ) (3057599445450,3057599445477) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (13027667/16777216:ℚ) (6697099063802,6697099063823) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (3749549/16777216:ℚ) (930250977939,930250977957) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (8833363/16777216:ℚ) (3617755773731,3617755773759) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw3,pw17,![pw37,pw38,pw39,pw40]⟩

private def gap4Cap : ℚ := 4*(pw17.cert.values.hi)

private theorem gap4 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_uniform pw17 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw41 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw42 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def pw43 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def shift_10001 : Fin 3 → ℚ := ![(6378289/8388608:ℚ), (1247469/4194304:ℚ), (46969/2097152:ℚ)]

private def mixed_10001 : ℚ := (-447913/2097152:ℚ)

private def form_10001 : CornerBilinear := cornerBilinearOf 1 shift_10001 mixed_10001

private theorem check_10001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10001) (cross:=mixed_10001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10001) (ps:=profiles) box_10001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt6 pt7 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw41,pw42,pw43] (by decide +kernel) (gx:=gap4Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private theorem check_1000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1000 :=
  adaptiveCornerCheck_split box_1000 false check_10000 check_10001

private def box_1001 : RayRectangle := box_100.half true true

private def box_10010 : RayRectangle := box_1001.half false false

private def pw44 := cornerPower qLo qHi (16670295/33554432:ℚ) (3299726324146,3299726324173) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (33661353/33554432:ℚ) (10050551785933,10050551785936) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (33447511/33554432:ℚ) (9949542353908,9949542353911) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw0,pw12,![pw44,pw45,pw46,pw44]⟩

private def pw47 := cornerPower qLo qHi (4291403/8388608:ℚ) (3456466205016,3456466205044) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (8291509/8388608:ℚ) (9817161067265,9817161067270) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (97099/8388608:ℚ) (8526278508,8526278511) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw12,pw12,![pw47,pw48,pw47,pw49]⟩

private def pw50 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap5Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw50.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw50 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw51 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def pw52 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def pw53 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def shift_10010 : Fin 3 → ℚ := ![(4792923/8388608:ℚ), (3488195/16777216:ℚ), (1004175/2097152:ℚ)]

private def mixed_10010 : ℚ := (193773/262144:ℚ)

private def form_10010 : CornerBilinear := cornerBilinearOf 1 shift_10010 mixed_10010

private theorem check_10010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010) (cross:=mixed_10010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010) (ps:=profiles) box_10010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt9 pt6 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw51,pw52,pw53,pw29] (by decide +kernel) (gx:=gap2Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_10011 : RayRectangle := box_1001.half false true

private def box_100110 : RayRectangle := box_10011.half false false

private def pw54 := cornerPower qLo qHi (14564515/33554432:ℚ) (2663938635952,2663938635979) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (27378525/33554432:ℚ) (7244103708269,7244103708288) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (10601309/33554432:ℚ) (1610274749438,1610274749461) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw17,pw17,![pw54,pw55,pw54,pw56]⟩

private def pw57 := cornerPower qLo qHi (4652015/8388608:ℚ) (3928007093165,3928007093193) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (7930897/8388608:ℚ) (9149098065268,9149098065276) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (2554863/8388608:ℚ) (1519317507808,1519317507830) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (1639441/8388608:ℚ) (752091923741,752091923757) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw17,pw12,![pw57,pw58,pw59,pw60]⟩

private def gap6Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw50.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw50 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw61 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def shift_100110 : Fin 3 → ℚ := ![(1683335/2097152:ℚ), (1357153/4194304:ℚ), (-19581/524288:ℚ)]

private def mixed_100110 : ℚ := (-307407/1048576:ℚ)

private def form_100110 : CornerBilinear := cornerBilinearOf 1 shift_100110 mixed_100110

private theorem check_100110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100110) (cross:=mixed_100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100110) (ps:=profiles) box_100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt10 pt11 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw13,pw61,pw43,pw34] (by decide +kernel) (gx:=gap6Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_100111 : RayRectangle := box_10011.half false true

private def pw62 := cornerPower qLo qHi (20290829/33554432:ℚ) (4505726041524,4505726041551) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (30040819/33554432:ℚ) (8391920799820,8391920799832) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (3513613/33554432:ℚ) (279732639022,279732639031) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (13263603/33554432:ℚ) (2296783383429,2296783383455) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw3,pw12,![pw62,pw63,pw64,pw65]⟩

private def gap7Cap : ℚ := 4*(pw30.cert.values.hi)

private theorem gap7 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_uniform pw30 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw66 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def pw67 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw68 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def shift_100111 : Fin 3 → ℚ := ![(3230691/4194304:ℚ), (5292633/16777216:ℚ), (-208819/4194304:ℚ)]

private def mixed_100111 : ℚ := (-179789/524288:ℚ)

private def form_100111 : CornerBilinear := cornerBilinearOf 1 shift_100111 mixed_100111

private theorem check_100111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100111) (cross:=mixed_100111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100111) (ps:=profiles) box_100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt12 pt8 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw66,pw67,pw68,pw51] (by decide +kernel) (gx:=gap7Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private theorem check_10011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10011 :=
  adaptiveCornerCheck_split box_10011 false check_100110 check_100111

private theorem check_1001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1001 :=
  adaptiveCornerCheck_split box_1001 false check_10010 check_10011

private theorem check_100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100 :=
  adaptiveCornerCheck_split box_100 true check_1000 check_1001

private def box_101 : RayRectangle := box_10.half false true

private def box_1010 : RayRectangle := box_101.half true false

private def pw69 := cornerPower qLo qHi (11124445/16777216:ℚ) (5214069865569,5214069865595) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (9847075/16777216:ℚ) (4297537027255,4297537027282) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (22429987/16777216:ℚ) (15844488936968,15844488937020) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw0,pw17,![pw69,pw70,pw70,pw71]⟩

private def gap8Cap : ℚ := 4*(pw12.cert.values.hi)

private theorem gap8 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_uniform pw12 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw72 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def pw73 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def pw74 := cornerPower (2-qHi) (2-qLo) (32/47:ℚ) (8525313722457,8525313722495) (by decide +kernel)

private def shift_1010 : Fin 3 → ℚ := ![(1315441/2097152:ℚ), (1247469/4194304:ℚ), (46969/2097152:ℚ)]

private def mixed_1010 : ℚ := (-13437/524288:ℚ)

private def form_1010 : CornerBilinear := cornerBilinearOf 1 shift_1010 mixed_1010

private theorem check_1010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010) (cross:=mixed_1010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010) (ps:=profiles) box_1010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt8 pt3 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw72,pw14,pw73,pw74] (by decide +kernel) (gx:=gap8Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_1011 : RayRectangle := box_101.half true true

private def box_10110 : RayRectangle := box_1011.half false false

private def pw75 := cornerPower qLo qHi (19712097/33554432:ℚ) (4303745845754,4303745845781) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (22230943/33554432:ℚ) (5207405222959,5207405222985) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (5453727/33554432:ℚ) (561532686105,561532686119) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (30619551/33554432:ℚ) (8649600297589,8649600297601) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw12,pw17,![pw75,pw76,pw77,pw78]⟩

private def pw79 := cornerPower qLo qHi (24071155/33554432:ℚ) (5906965907736,5906965907760) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (26260493/33554432:ℚ) (6780870813252,6780870813272) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (9483277/33554432:ℚ) (1349541121787,1349541121808) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw12,pw12,![pw79,pw80,pw81,pw80]⟩

private def gap9Cap : ℚ := 4*(pw17.cert.values.hi)

private theorem gap9 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_uniform pw17 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw82 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def pw83 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw84 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def shift_10110 : Fin 3 → ℚ := ![(565019/1048576:ℚ), (5292633/16777216:ℚ), (-208819/4194304:ℚ)]

private def mixed_10110 : ℚ := (44065/2097152:ℚ)

private def form_10110 : CornerBilinear := cornerBilinearOf 1 shift_10110 mixed_10110

private theorem check_10110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10110) (cross:=mixed_10110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10110) (ps:=profiles) box_10110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt13 pt15 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw83,pw84,pw32] (by decide +kernel) (gx:=gap9Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_10111 : RayRectangle := box_1011.half false true

private def pw85 := cornerPower qLo qHi (26425469/33554432:ℚ) (6848513200836,6848513200856) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (23906179/33554432:ℚ) (5842928312008,5842928312032) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (40683395/33554432:ℚ) (13570927371597,13570927371628) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw0,pw12,![pw85,pw86,pw86,pw87]⟩

private def gap10Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw29.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw29 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw88 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def shift_10111 : Fin 3 → ℚ := ![(708667/1048576:ℚ), (4143449/16777216:ℚ), (-347233/4194304:ℚ)]

private def mixed_10111 : ℚ := (182479/2097152:ℚ)

private def form_10111 : CornerBilinear := cornerBilinearOf 1 shift_10111 mixed_10111

private theorem check_10111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10111) (cross:=mixed_10111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10111) (ps:=profiles) box_10111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt16 pt14 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw42,pw42,pw82,pw88] (by decide +kernel) (gx:=gap10Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private theorem check_1011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1011 :=
  adaptiveCornerCheck_split box_1011 false check_10110 check_10111

private theorem check_101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_101 :=
  adaptiveCornerCheck_split box_101 true check_1010 check_1011

private theorem check_10 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10 :=
  adaptiveCornerCheck_split box_10 false check_100 check_101

private def box_11 : RayRectangle := box_1.half true true

private def box_110 : RayRectangle := box_11.half false false

private def box_1100 : RayRectangle := box_110.half false false

private def box_11000 : RayRectangle := box_1100.half true false

private def pw89 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (20530175/33554432:ℚ) (4590254604445,4590254604472) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (38190081/33554432:ℚ) (12276539989636,12276539989656) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (28918783/33554432:ℚ) (7900583416553,7900583416568) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw0,pw89,![pw90,pw91,pw92,pw90]⟩

private def pw93 := cornerPower qLo qHi (22620045/33554432:ℚ) (5352602408232,5352602408257) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (36100211/33554432:ℚ) (11228924692264,11228924692276) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (14231437/33554432:ℚ) (2568027477870,2568027477896) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (5842829/33554432:ℚ) (626343569101,626343569116) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw12,pw89,![pw93,pw94,pw95,pw96]⟩

private def gap11Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw29.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw29 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw97 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private def shift_11000 : Fin 3 → ℚ := ![(11082397/8388608:ℚ), (13214259/16777216:ℚ), (-1427341/2097152:ℚ)]

private def mixed_11000 : ℚ := (-1594553/2097152:ℚ)

private def form_11000 : CornerBilinear := cornerBilinearOf 1 shift_11000 mixed_11000

private theorem check_11000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000) (cross:=mixed_11000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000) (ps:=profiles) box_11000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt18 pt10 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw72,pw97,pw61,pw66] (by decide +kernel) (gx:=gap2Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_11001 : RayRectangle := box_1100.half true true

private def pw98 := cornerPower qLo qHi (6114183/8388608:ℚ) (6057634633087,6057634633111) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (10663033/8388608:ℚ) (14626438685211,14626438685252) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw98,pw99,pw98,pw98]⟩

private def pw100 := cornerPower qLo qHi (13405623/16777216:ℚ) (7007651835107,7007651835126) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (20148809/16777216:ℚ) (13367532539787,13367532539816) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (5017015/16777216:ℚ) (1475858031594,1475858031616) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw12,pw0,![pw100,pw101,pw102,pw102]⟩

private def pw103 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap12Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw103.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw103 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw104 := cornerPower (2-qHi) (2-qLo) (32/41:ℚ) (9022521056363,9022521056390) (by decide +kernel)

private def shift_11001 : Fin 3 → ℚ := ![(3546335/4194304:ℚ), (1358709/4194304:ℚ), (-261541/4194304:ℚ)]

private def mixed_11001 : ℚ := (-66161/524288:ℚ)

private def form_11001 : CornerBilinear := cornerBilinearOf 1 shift_11001 mixed_11001

private theorem check_11001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11001) (cross:=mixed_11001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11001) (ps:=profiles) box_11001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt20 pt19 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw42,pw104,pw41,pw103] (by decide +kernel) (gx:=gap2Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private theorem check_1100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1100 :=
  adaptiveCornerCheck_split box_1100 true check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half false true

private def box_11010 : RayRectangle := box_1101.half true false

private def box_110100 : RayRectangle := box_11010.half false false

private def pw105 := cornerPower qLo qHi (24093517/33554432:ℚ) (5915665825394,5915665825418) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (34626739/33554432:ℚ) (10511223852262,10511223852269) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (7316301/33554432:ℚ) (894567993746,894567993764) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (1072307/33554432:ℚ) (42638148514,42638148519) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw17,pw89,![pw105,pw106,pw107,pw108]⟩

private def pw109 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def shift_110100 : Fin 3 → ℚ := ![(175869/262144:ℚ), (3879835/8388608:ℚ), (-1322177/4194304:ℚ)]

private def mixed_110100 : ℚ := (-1939/65536:ℚ)

private def form_110100 : CornerBilinear := cornerBilinearOf 1 shift_110100 mixed_110100

private theorem check_110100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110100) (cross:=mixed_110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110100) (ps:=profiles) box_110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt19 pt12 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw53,pw51,pw109] (by decide +kernel) (gx:=gap6Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_110101 : RayRectangle := box_11010.half false true

private def box_1101010 : RayRectangle := box_110101.half false false

private def box_11010100 : RayRectangle := box_1101010.half true false

private def pw110 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (20980231/33554432:ℚ) (4750762726388,4750762726414) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (33545721/33554432:ℚ) (9995885622511,9995885622514) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (8397319/33554432:ℚ) (1112940417541,1112940417560) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (4185593/33554432:ℚ) (369151943771,369151943782) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw17,pw110,![pw111,pw112,pw113,pw114]⟩

private def pw115 := cornerPower qLo qHi (19383581/33554432:ℚ) (4190619888085,4190619888112) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (30948067/33554432:ℚ) (8797147649978,8797147649989) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (6800669/33554432:ℚ) (796721912211,796721912227) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (9976547/33554432:ℚ) (1462479799507,1462479799529) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw30,pw12,![pw115,pw116,pw117,pw118]⟩

private def pw119 := cornerPower qLo qHi (21584473/33554432:ℚ) (4969444040285,4969444040312) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (32941479/33554432:ℚ) (9712019065190,9712019065195) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (4807257/33554432:ℚ) (459753824208,459753824220) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (7775655/33554432:ℚ) (985208958978,985208958996) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw30,pw110,![pw119,pw120,pw121,pw122]⟩

private def pw123 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw124 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap13Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw124.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw124 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap14Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw29.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw29 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11010100 : Fin 3 → ℚ := ![(636515/2097152:ℚ), (2368283/8388608:ℚ), (67539/2097152:ℚ)]

private def mixed_11010100 : ℚ := (171279/262144:ℚ)

private def form_11010100 : CornerBilinear := cornerBilinearOf 1 shift_11010100 mixed_11010100

private theorem check_11010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11010100) (cross:=mixed_11010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11010100) (ps:=profiles) box_11010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt23 pt24 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw43,pw61,pw84,pw84] (by decide +kernel) (gx:=gap13Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_11010101 : RayRectangle := box_1101010.half true true

private def pw125 := cornerPower qLo qHi (24944667/33554432:ℚ) (6250300850938,6250300850961) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (33775589/33554432:ℚ) (10104665952847,10104665952851) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (3973147/33554432:ℚ) (339898746826,339898746837) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (4415461/33554432:ℚ) (401796819302,401796819313) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw30,pw89,![pw125,pw126,pw127,pw128]⟩

private def gap15Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (3/4:ℚ) pw66.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw66 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw129 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def pw130 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def shift_11010101 : Fin 3 → ℚ := ![(1363725/1048576:ℚ), (12624011/16777216:ℚ), (-754975/1048576:ℚ)]

private def mixed_11010101 : ℚ := (-61727/65536:ℚ)

private def form_11010101 : CornerBilinear := cornerBilinearOf 1 shift_11010101 mixed_11010101

private theorem check_11010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11010101) (cross:=mixed_11010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11010101) (ps:=profiles) box_11010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt22 pt25 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw129,pw130,pw50] (by decide +kernel) (gx:=gap13Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_1101010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101010 :=
  adaptiveCornerCheck_split box_1101010 true check_11010100 check_11010101

private def box_1101011 : RayRectangle := box_110101.half false true

private def box_11010110 : RayRectangle := box_1101011.half true false

private def box_110101100 : RayRectangle := box_11010110.half false false

private def pw131 := cornerPower qLo qHi (9907297/16777216:ℚ) (4339268339041,4339268339068) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (15258527/16777216:ℚ) (8603754264911,8603754264922) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (2567265/16777216:ℚ) (510341159191,510341159204) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (5821343/16777216:ℚ) (1868090698556,1868090698581) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw123,pw12,![pw131,pw132,pw133,pw134]⟩

private def pw135 := cornerPower qLo qHi (11043923/16777216:ℚ) (5154378610777,5154378610803) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (16219053/16777216:ℚ) (9477851990963,9477851990969) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (1606739/16777216:ℚ) (242817802688,242817802697) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (4684717/16777216:ℚ) (1323953912987,1323953913008) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw123,pw110,![pw135,pw136,pw137,pw138]⟩

private def pw139 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw140 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap16Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw140.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw140 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw141 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def shift_110101100 : Fin 3 → ℚ := ![(907003/1048576:ℚ), (5914057/16777216:ℚ), (-62115/524288:ℚ)]

private def mixed_110101100 : ℚ := (-9045/16384:ℚ)

private def form_110101100 : CornerBilinear := cornerBilinearOf 1 shift_110101100 mixed_110101100

private theorem check_110101100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110101100) (cross:=mixed_110101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110101100) (ps:=profiles) box_110101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt25 pt27 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw72,pw61,pw109,pw141] (by decide +kernel) (gx:=gap16Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_110101101 : RayRectangle := box_11010110.half false true

private def pw142 := cornerPower qLo qHi (1416925/2097152:ℚ) (5371650618539,5371650618565) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (1990947/2097152:ℚ) (9209309393977,9209309393985) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (106205/2097152:ℚ) (88451446759,88451446765) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (680227/2097152:ℚ) (1678770420873,1678770420896) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw3,pw110,![pw142,pw143,pw144,pw145]⟩

private def gap17Cap : ℚ := 4*(pw139.cert.values.hi)

private theorem gap17 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_uniform pw139 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw146 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def shift_110101101 : Fin 3 → ℚ := ![(999217/1048576:ℚ), (6006271/16777216:ℚ), (-282819/2097152:ℚ)]

private def mixed_110101101 : ℚ := (-106719/131072:ℚ)

private def form_110101101 : CornerBilinear := cornerBilinearOf 1 shift_110101101 mixed_110101101

private theorem check_110101101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110101101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110101101) (cross:=mixed_110101101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110101101) (ps:=profiles) box_110101101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt28 pt13 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw72,pw67,pw146,pw31] (by decide +kernel) (gx:=gap17Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_11010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11010110 :=
  adaptiveCornerCheck_split box_11010110 false check_110101100 check_110101101

private def box_11010111 : RayRectangle := box_1101011.half true true

private def box_110101110 : RayRectangle := box_11010111.half false false

private def pw147 := cornerPower qLo qHi (25235663/33554432:ℚ) (6366260297369,6366260297392) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (33484593/33554432:ℚ) (9967031242941,9967031242944) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (2166991/33554432:ℚ) (130036286142,130036286149) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (6221617/33554432:ℚ) (691911505937,691911505952) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw123,pw89,![pw147,pw148,pw149,pw150]⟩

private def shift_110101110 : Fin 3 → ℚ := ![(-258341/524288:ℚ), (8863197/16777216:ℚ), (-52393/131072:ℚ)]

private def mixed_110101110 : ℚ := (212377/131072:ℚ)

private def form_110101110 : CornerBilinear := cornerBilinearOf 1 shift_110101110 mixed_110101110

private theorem check_110101110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110101110) (cross:=mixed_110101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110101110) (ps:=profiles) box_110101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt26 pt28 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw14,pw52,pw146,pw130] (by decide +kernel) (gx:=gap16Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_110101111 : RayRectangle := box_11010111.half false true

private def box_1101011110 : RayRectangle := box_110101111.half true false

private def box_11010111100 : RayRectangle := box_1101011110.half false false

private def pw151 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (5818109/8388608:ℚ) (5599338262589,5599338262614) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (8337667/8388608:ℚ) (9903922021683,9903922021687) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (575229/8388608:ℚ) (143002218939,143002218946) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (2046211/8388608:ℚ) (1068638688558,1068638688577) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw123,pw151,![pw152,pw153,pw154,pw155]⟩

private def pw156 := cornerPower qLo qHi (22366175/33554432:ℚ) (5257701206480,5257701206506) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (32159777/33554432:ℚ) (9349282087749,9349282087756) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (2443231/33554432:ℚ) (157272528179,157272528186) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (10139681/33554432:ℚ) (1500563623335,1500563623358) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw139,pw110,![pw156,pw157,pw158,pw159]⟩

private def pw160 := cornerPower qLo qHi (23587339/33554432:ℚ) (5719898150593,5719898150618) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (33035765/33554432:ℚ) (9756114731367,9756114731372) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (1567243/33554432:ℚ) (77808566786,77808566792) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (8918517/33554432:ℚ) (1224395832041,1224395832062) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw139,pw151,![pw160,pw161,pw162,pw163]⟩

private def pw164 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def pw165 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap18Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw165.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw165 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap19Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (11/16:ℚ) pw66.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((11/16:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw66 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11010111100 : Fin 3 → ℚ := ![(611699/524288:ℚ), (1677523/4194304:ℚ), (-104581/524288:ℚ)]

private def mixed_11010111100 : ℚ := (-18287/16384:ℚ)

private def form_11010111100 : CornerBilinear := cornerBilinearOf 1 shift_11010111100 mixed_11010111100

private theorem check_11010111100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11010111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11010111100) (cross:=mixed_11010111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11010111100) (ps:=profiles) box_11010111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt31 pt32 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw61,pw124,pw84] (by decide +kernel) (gx:=gap18Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_11010111101 : RayRectangle := box_1101011110.half false true

private def pw166 := cornerPower qLo qHi (23945107/33554432:ℚ) (5858015497091,5858015497115) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (32677997/33554432:ℚ) (9589185215572,9589185215578) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (876435/33554432:ℚ) (30971092744,30971092748) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (9609325/33554432:ℚ) (1378081822100,1378081822122) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw3,pw151,![pw166,pw167,pw168,pw169]⟩

private def gap20Cap : ℚ := 4*(pw164.cert.values.hi)

private theorem gap20 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_uniform pw164 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw170 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def shift_11010111101 : Fin 3 → ℚ := ![(751093/524288:ℚ), (3424743/8388608:ℚ), (-225731/1048576:ℚ)]

private def mixed_11010111101 : ℚ := (-53143/32768:ℚ)

private def form_11010111101 : CornerBilinear := cornerBilinearOf 1 shift_11010111101 mixed_11010111101

private theorem check_11010111101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11010111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11010111101) (cross:=mixed_11010111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11010111101) (ps:=profiles) box_11010111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt33 pt29 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw61,pw170,pw34] (by decide +kernel) (gx:=gap20Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private theorem check_1101011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101011110 :=
  adaptiveCornerCheck_split box_1101011110 false check_11010111100 check_11010111101

private def box_1101011111 : RayRectangle := box_110101111.half true true

private def box_11010111110 : RayRectangle := box_1101011111.half false false

private def pw171 := cornerPower qLo qHi (12620575/16777216:ℚ) (6368454371219,6368454371241) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (16739553/16777216:ℚ) (9964442708599,9964442708602) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (561951/16777216:ℚ) (45935274699,45935274704) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (3632353/16777216:ℚ) (884589825496,884589825513) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw139,pw89,![pw171,pw172,pw173,pw174]⟩

private def gap21Cap : ℚ := cornerBlendUpper qHi (11/16:ℚ) (3/4:ℚ) pw72.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((11/16:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw72 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11010111110 : Fin 3 → ℚ := ![(-3194191/524288:ℚ), (7663319/16777216:ℚ), (-295819/1048576:ℚ)]

private def mixed_11010111110 : ℚ := (38677/4096:ℚ)

private def form_11010111110 : CornerBilinear := cornerBilinearOf 1 shift_11010111110 mixed_11010111110

private theorem check_11010111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11010111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11010111110) (cross:=mixed_11010111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11010111110) (ps:=profiles) box_11010111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt30 pt33 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw14,pw61,pw170,pw130] (by decide +kernel) (gx:=gap18Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_11010111111 : RayRectangle := box_1101011111.half false true

private def box_110101111110 : RayRectangle := box_11010111111.half false false

private def pw175 := cornerPower qLo qHi (23759415/33554432:ℚ) (5786176760235,5786176760259) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (32863689/33554432:ℚ) (9675693779920,9675693779925) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (1215031/33554432:ℚ) (51977026129,51977026134) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (9270729/33554432:ℚ) (1301915746185,1301915746206) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw164,pw151,![pw175,pw176,pw177,pw178]⟩

private def pw179 := cornerPower qLo qHi (25244623/33554432:ℚ) (6369843255796,6369843255818) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (33475633/33554432:ℚ) (9962804422450,9962804422453) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (603087/33554432:ℚ) (17125928228,17125928231) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (7785521/33554432:ℚ) (987190999753,987190999772) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw164,pw89,![pw179,pw180,pw181,pw182]⟩

private def pw183 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def pw184 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (by decide +kernel)

private def gap22Cap : ℚ := cornerBlendUpper qHi (-1/32:ℚ) (-1/64:ℚ) pw184.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((-1/64:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw184 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110101111110 : Fin 3 → ℚ := ![(-1764565/262144:ℚ), (1832095/4194304:ℚ), (-268029/1048576:ℚ)]

private def mixed_110101111110 : ℚ := (168603/16384:ℚ)

private def form_110101111110 : CornerBilinear := cornerBilinearOf 1 shift_110101111110 mixed_110101111110

private theorem check_110101111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110101111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110101111110) (cross:=mixed_110101111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110101111110) (ps:=profiles) box_110101111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt35 pt36 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw14,pw61,pw140,pw130] (by decide +kernel) (gx:=gap22Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_110101111111 : RayRectangle := box_11010111111.half false true

private def pw185 := cornerPower qLo qHi (12671997/16777216:ℚ) (6409629958839,6409629958861) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (16688131/16777216:ℚ) (9915971196104,9915971196108) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (89085/16777216:ℚ) (2479388249,2479388252) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (4105219/16777216:ℚ) (1073939892250,1073939892269) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw3,pw89,![pw185,pw186,pw187,pw188]⟩

private def gap23Cap : ℚ := 4*(pw183.cert.values.hi)

private theorem gap23 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((0:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_uniform pw183 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_110101111111 : Fin 3 → ℚ := ![(-873079/262144:ℚ), (4109933/8388608:ℚ), (-350311/1048576:ℚ)]

private def mixed_110101111111 : ℚ := (86321/16384:ℚ)

private def form_110101111111 : CornerBilinear := cornerBilinearOf 1 shift_110101111111 mixed_110101111111

private theorem check_110101111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110101111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110101111111) (cross:=mixed_110101111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110101111111) (ps:=profiles) box_110101111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt37 pt34 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw14,pw61,pw140,pw84] (by decide +kernel) (gx:=gap23Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_11010111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11010111111 :=
  adaptiveCornerCheck_split box_11010111111 false check_110101111110 check_110101111111

private theorem check_1101011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101011111 :=
  adaptiveCornerCheck_split box_1101011111 false check_11010111110 check_11010111111

private theorem check_110101111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110101111 :=
  adaptiveCornerCheck_split box_110101111 true check_1101011110 check_1101011111

private theorem check_11010111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11010111 :=
  adaptiveCornerCheck_split box_11010111 false check_110101110 check_110101111

private theorem check_1101011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101011 :=
  adaptiveCornerCheck_split box_1101011 true check_11010110 check_11010111

private theorem check_110101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110101 :=
  adaptiveCornerCheck_split box_110101 false check_1101010 check_1101011

private theorem check_11010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11010 :=
  adaptiveCornerCheck_split box_11010 false check_110100 check_110101

private def box_11011 : RayRectangle := box_1101.half true true

private def box_110110 : RayRectangle := box_11011.half false false

private def pw189 := cornerPower qLo qHi (28470947/33554432:ℚ) (7707546068776,7707546068792) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (38637917/33554432:ℚ) (12505493857773,12505493857795) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (3305123/33554432:ℚ) (253884714875,253884714885) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw17,pw0,![pw189,pw190,pw191,pw191]⟩

private def pw192 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (by decide +kernel)

private def shift_110110 : Fin 3 → ℚ := ![(3279519/4194304:ℚ), (1225301/4194304:ℚ), (-369355/4194304:ℚ)]

private def mixed_110110 : ℚ := (-186229/1048576:ℚ)

private def form_110110 : CornerBilinear := cornerBilinearOf 1 shift_110110 mixed_110110

private theorem check_110110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110110) (cross:=mixed_110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110110) (ps:=profiles) box_110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt21 pt22 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw41,pw192,pw68,pw84] (by decide +kernel) (gx:=gap6Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_110111 : RayRectangle := box_11011.half false true

private def box_1101110 : RayRectangle := box_110111.half false false

private def pw193 := cornerPower qLo qHi (29762551/33554432:ℚ) (8269049022928,8269049022941) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (37346313/33554432:ℚ) (11849426584141,11849426584157) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (402423/33554432:ℚ) (9019463168,9019463171) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw30,pw0,![pw193,pw194,pw195,pw195]⟩

private def shift_1101110 : Fin 3 → ℚ := ![(641841/524288:ℚ), (6756413/16777216:ℚ), (-532017/2097152:ℚ)]

private def mixed_1101110 : ℚ := (-220227/262144:ℚ)

private def form_1101110 : CornerBilinear := cornerBilinearOf 1 shift_1101110 mixed_1101110

private theorem check_1101110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1101110) (cross:=mixed_1101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1101110) (ps:=profiles) box_1101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt39 pt26 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw83,pw97,pw109,pw146] (by decide +kernel) (gx:=gap13Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_1101111 : RayRectangle := box_110111.half false true

private def box_11011110 : RayRectangle := box_1101111.half true false

private def box_110111100 : RayRectangle := box_11011110.half false false

private def pw196 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (27279639/33554432:ℚ) (7202678074797,7202678074816) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (35634921/33554432:ℚ) (11000402741779,11000402741789) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (2113815/33554432:ℚ) (125015137409,125015137416) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (2080489/33554432:ℚ) (121905669033,121905669040) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw30,pw196,![pw197,pw198,pw199,pw200]⟩

private def pw201 := cornerPower qLo qHi (3491625/4194304:ℚ) (7478005400121,7478005400139) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (4372695/4194304:ℚ) (10682449109225,10682449109233) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (83753/4194304:ℚ) (20235007849,20235007853) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (440535/4194304:ℚ) (281079850582,281079850592) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw123,pw196,![pw201,pw202,pw203,pw204]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw103.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw103 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw205 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def pw206 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def shift_110111100 : Fin 3 → ℚ := ![(1465885/524288:ℚ), (9608769/16777216:ℚ), (-481275/1048576:ℚ)]

private def mixed_110111100 : ℚ := (-362365/131072:ℚ)

private def form_110111100 : CornerBilinear := cornerBilinearOf 1 shift_110111100 mixed_110111100

private theorem check_110111100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110111100) (cross:=mixed_110111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110111100) (ps:=profiles) box_110111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt41 pt30 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw205,pw129,pw124,pw206] (by decide +kernel) (gx:=gap16Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_110111101 : RayRectangle := box_11011110.half false true

private def box_1101111010 : RayRectangle := box_110111101.half true false

private def box_11011110100 : RayRectangle := box_1101111010.half false false

private def pw207 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (26652945/33554432:ℚ) (6942187173583,6942187173604) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (34164463/33554432:ℚ) (10289679970373,10289679970378) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (1487121/33554432:ℚ) (71598853681,71598853687) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (4804335/33554432:ℚ) (459310980997,459310981009) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw123,pw207,![pw208,pw209,pw210,pw211]⟩

private def pw212 := cornerPower qLo qHi (26987449/33554432:ℚ) (7080786124255,7080786124274) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (33829959/33554432:ℚ) (10130458945524,10130458945528) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (773049/33554432:ℚ) (25383760382,25383760386) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (5518407/33554432:ℚ) (572124541780,572124541794) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw139,pw207,![pw212,pw213,pw214,pw215]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (13/16:ℚ) pw103.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((13/16:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw103 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11011110100 : Fin 3 → ℚ := ![(4467005/524288:ℚ), (16434371/16777216:ℚ), (-256685/262144:ℚ)]

private def mixed_11011110100 : ℚ := (-329017/32768:ℚ)

private def form_11011110100 : CornerBilinear := cornerBilinearOf 1 shift_11011110100 mixed_11011110100

private theorem check_11011110100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11011110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11011110100) (cross:=mixed_11011110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11011110100) (ps:=profiles) box_11011110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt43 pt35 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw42,pw52,pw170,pw109] (by decide +kernel) (gx:=gap18Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private def box_11011110101 : RayRectangle := box_1101111010.half false true

private def pw216 := cornerPower qLo qHi (27374333/33554432:ℚ) (7242345803162,7242345803181) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (33443075/33554432:ℚ) (9947450973757,9947450973761) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (111357/33554432:ℚ) (1177136039,1177136042) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (6180099/33554432:ℚ) (684607629222,684607629237) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw3,pw207,![pw216,pw217,pw218,pw219]⟩

private def shift_11011110101 : Fin 3 → ℚ := ![(957481/131072:ℚ), (7898645/8388608:ℚ), (-981763/1048576:ℚ)]

private def mixed_11011110101 : ℚ := (-35505/4096:ℚ)

private def form_11011110101 : CornerBilinear := cornerBilinearOf 1 shift_11011110101 mixed_11011110101

private theorem check_11011110101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11011110101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11011110101) (cross:=mixed_11011110101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11011110101) (ps:=profiles) box_11011110101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt44 pt38 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw205,pw52,pw140,pw50] (by decide +kernel) (gx:=gap20Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private theorem check_1101111010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101111010 :=
  adaptiveCornerCheck_split box_1101111010 false check_11011110100 check_11011110101

private def box_1101111011 : RayRectangle := box_110111101.half true true

private def pw220 := cornerPower qLo qHi (113371/131072:ℚ) (7945747569962,7945747569978) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (132389/131072:ℚ) (10159723023124,10159723023128) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (1317/131072:ℚ) (6813419683,6813419686) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (17701/131072:ℚ) (418654621007,418654621019) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw3,pw196,![pw220,pw221,pw222,pw223]⟩

private def gap26Cap : ℚ := cornerBlendUpper qHi (13/16:ℚ) (7/8:ℚ) pw42.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((13/16:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw42 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1101111011 : Fin 3 → ℚ := ![(319927/65536:ℚ), (5417621/8388608:ℚ), (-600067/1048576:ℚ)]

private def mixed_1101111011 : ℚ := (-92147/16384:ℚ)

private def form_1101111011 : CornerBilinear := cornerBilinearOf 1 shift_1101111011 mixed_1101111011

private theorem check_1101111011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1101111011) (cross:=mixed_1101111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1101111011) (ps:=profiles) box_1101111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt42 pt45 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw41,pw129,pw140,pw206] (by decide +kernel) (gx:=gap17Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private theorem check_110111101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110111101 :=
  adaptiveCornerCheck_split box_110111101 true check_1101111010 check_1101111011

private theorem check_11011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11011110 :=
  adaptiveCornerCheck_split box_11011110 false check_110111100 check_110111101

private def box_11011111 : RayRectangle := box_1101111.half true true

private def pw224 := cornerPower qLo qHi (31631049/33554432:ℚ) (9106834226971,9106834226980) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (35477815/33554432:ℚ) (10923634104811,10923634104820) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (1923383/33554432:ℚ) (107640878746,107640878752) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw224,pw225,pw226,pw226]⟩

private def gap27Cap : ℚ := 4*(pw123.cert.values.hi)

private theorem gap27 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_uniform pw123 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap28Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw41.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw41 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw227 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def shift_11011111 : Fin 3 → ℚ := ![(614971/1048576:ℚ), (6010751/16777216:ℚ), (-510921/2097152:ℚ)]

private def mixed_11011111 : ℚ := (-125161/262144:ℚ)

private def form_11011111 : CornerBilinear := cornerBilinearOf 1 shift_11011111 mixed_11011111

private theorem check_11011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11011111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11011111) (cross:=mixed_11011111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11011111) (ps:=profiles) box_11011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt40 pt46 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw67,pw227,pw170,pw146] (by decide +kernel) (gx:=gap27Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private theorem check_1101111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101111 :=
  adaptiveCornerCheck_split box_1101111 true check_11011110 check_11011111

private theorem check_110111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110111 :=
  adaptiveCornerCheck_split box_110111 false check_1101110 check_1101111

private theorem check_11011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11011 :=
  adaptiveCornerCheck_split box_11011 false check_110110 check_110111

private theorem check_1101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101 :=
  adaptiveCornerCheck_split box_1101 true check_11010 check_11011

private theorem check_110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110 :=
  adaptiveCornerCheck_split box_110 false check_1100 check_1101

private def box_111 : RayRectangle := box_11.half false true

private def box_1110 : RayRectangle := box_111.half false false

private def box_11100 : RayRectangle := box_1110.half true false

private def box_111000 : RayRectangle := box_11100.half false false

private def box_1110000 : RayRectangle := box_111000.half false false

private def box_11100000 : RayRectangle := box_1110000.half true false

private def pw228 := cornerPower qLo qHi (21084125/33554432:ℚ) (4788104132383,4788104132410) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (29247523/33554432:ℚ) (8043403736730,8043403736745) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (112605/33554432:ℚ) (1198113927,1198113930) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (16664611/33554432:ℚ) (3297943270613,3297943270640) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw30,pw12,![pw228,pw229,pw230,pw231]⟩

private def pw232 := cornerPower qLo qHi (23861021/33554432:ℚ) (5825444585263,5825444585287) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (30664931/33554432:ℚ) (8669927091330,8669927091342) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (1304803/33554432:ℚ) (58193977764,58193977769) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (13887715/33554432:ℚ) (2470418888851,2470418888877) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw30,pw110,![pw232,pw233,pw234,pw235]⟩

private def gap29Cap : ℚ := 4*(pw123.cert.values.hi)

private theorem gap29 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_uniform pw123 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_11100000 : Fin 3 → ℚ := ![(722889/524288:ℚ), (6006271/16777216:ℚ), (-282819/2097152:ℚ)]

private def mixed_11100000 : ℚ := (-396925/262144:ℚ)

private def form_11100000 : CornerBilinear := cornerBilinearOf 1 shift_11100000 mixed_11100000

private theorem check_11100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11100000) (cross:=mixed_11100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11100000) (ps:=profiles) box_11100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt29 pt48 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw67,pw124,pw29] (by decide +kernel) (gx:=gap29Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_11100001 : RayRectangle := box_1110000.half true true

private def box_111000010 : RayRectangle := box_11100001.half false false

private def box_1110000100 : RayRectangle := box_111000010.half true false

private def pw236 := cornerPower qLo qHi (23429843/33554432:ℚ) (5659482688707,5659482688732) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (31096109/33554432:ℚ) (8863938825141,8863938825151) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (361171/33554432:ℚ) (7598626944,7598626947) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (12221741/33554432:ℚ) (2017477942208,2017477942233) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw123,pw110,![pw236,pw237,pw238,pw239]⟩

private def pw240 := cornerPower qLo qHi (12531273/16777216:ℚ) (6297179825418,6297179825441) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (15780279/16777216:ℚ) (9074688500569,9074688500578) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (51639/16777216:ℚ) (1044679333,1044679336) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (5294519/16777216:ℚ) (1607321552837,1607321552860) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw123,pw151,![pw240,pw241,pw242,pw243]⟩

private def gap30Cap : ℚ := 4*(pw139.cert.values.hi)

private theorem gap30 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_uniform pw139 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_1110000100 : Fin 3 → ℚ := ![(3873493/1048576:ℚ), (3424743/8388608:ℚ), (-225731/1048576:ℚ)]

private def mixed_1110000100 : ℚ := (-89599/16384:ℚ)

private def form_1110000100 : CornerBilinear := cornerBilinearOf 1 shift_1110000100 mixed_1110000100

private theorem check_1110000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110000100) (cross:=mixed_1110000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110000100) (ps:=profiles) box_1110000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt34 pt50 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw61,pw140,pw141] (by decide +kernel) (gx:=gap30Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_1110000101 : RayRectangle := box_111000010.half true true

private def pw244 := cornerPower qLo qHi (6626037/8388608:ℚ) (6880859849658,6880859849679) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (8054027/8388608:ℚ) (9375251018593,9375251018600) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (189707/8388608:ℚ) (24647639693,24647639697) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (2286859/8388608:ℚ) (1274580016212,1274580016233) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw123,pw89,![pw244,pw245,pw246,pw247]⟩

private def shift_1110000101 : Fin 3 → ℚ := ![(200501/524288:ℚ), (4109933/8388608:ℚ), (-350311/1048576:ℚ)]

private def mixed_1110000101 : ℚ := (-42715/65536:ℚ)

private def form_1110000101 : CornerBilinear := cornerBilinearOf 1 shift_1110000101 mixed_1110000101

private theorem check_1110000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110000101) (cross:=mixed_1110000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110000101) (ps:=profiles) box_1110000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt38 pt51 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw42,pw61,pw165,pw34] (by decide +kernel) (gx:=gap30Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_111000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111000010 :=
  adaptiveCornerCheck_split box_111000010 true check_1110000100 check_1110000101

private def box_111000011 : RayRectangle := box_11100001.half false true

private def pw248 := cornerPower qLo qHi (26683755/33554432:ℚ) (6954910732116,6954910732136) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (32036501/33554432:ℚ) (9292543918356,9292543918363) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (2676373/33554432:ℚ) (181714267578,181714267586) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (11064981/33554432:ℚ) (1723321494539,1723321494562) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw30,pw89,![pw248,pw249,pw250,pw251]⟩

private def gap31Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw140.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw140 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111000011 : Fin 3 → ℚ := ![(-640457/1048576:ℚ), (10407931/16777216:ℚ), (-307181/524288:ℚ)]

private def mixed_111000011 : ℚ := (251571/131072:ℚ)

private def form_111000011 : CornerBilinear := cornerBilinearOf 1 shift_111000011 mixed_111000011

private theorem check_111000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111000011) (cross:=mixed_111000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111000011) (ps:=profiles) box_111000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt50 pt52 pt49 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw42,pw67,pw170,pw68] (by decide +kernel) (gx:=gap31Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_11100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11100001 :=
  adaptiveCornerCheck_split box_11100001 false check_111000010 check_111000011

private theorem check_1110000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110000 :=
  adaptiveCornerCheck_split box_1110000 true check_11100000 check_11100001

private def box_1110001 : RayRectangle := box_111000.half false true

private def pw252 := cornerPower qLo qHi (22567313/33554432:ℚ) (5332838699628,5332838699654) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (27764335/33554432:ℚ) (7406565005654,7406565005672) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (2598511/33554432:ℚ) (173406954717,173406954725) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (19375727/33554432:ℚ) (4187928956411,4187928956438) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw17,pw12,![pw252,pw253,pw254,pw255]⟩

private def pw256 := cornerPower qLo qHi (27049033/33554432:ℚ) (7106413031638,7106413031658) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (31671223/33554432:ℚ) (9125173375766,9125173375775) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (6505399/33554432:ℚ) (742595531912,742595531928) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (14894007/33554432:ℚ) (2760088208590,2760088208616) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw17,pw89,![pw256,pw257,pw258,pw259]⟩

private def gap32Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw124.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw124 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1110001 : Fin 3 → ℚ := ![(-50683/65536:ℚ), (10611359/16777216:ℚ), (-630809/1048576:ℚ)]

private def mixed_1110001 : ℚ := (558955/262144:ℚ)

private def form_1110001 : CornerBilinear := cornerBilinearOf 1 shift_1110001 mixed_1110001

private theorem check_1110001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110001) (cross:=mixed_1110001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110001) (ps:=profiles) box_1110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt48 pt53 pt54 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw42,pw67,pw109,pw73] (by decide +kernel) (gx:=gap32Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private theorem check_111000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111000 :=
  adaptiveCornerCheck_split box_111000 false check_1110000 check_1110001

private def box_111001 : RayRectangle := box_11100.half false true

private def pw260 := cornerPower qLo qHi (28378015/33554432:ℚ) (7667709356373,7667709356390) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (30342241/33554432:ℚ) (8525769586557,8525769586569) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (13565025/33554432:ℚ) (2380059531272,2380059531298) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (21953633/33554432:ℚ) (5104826363573,5104826363599) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw12,pw89,![pw260,pw261,pw262,pw263]⟩

private def shift_111001 : Fin 3 → ℚ := ![(1170371/2097152:ℚ), (5026905/16777216:ℚ), (-115569/1048576:ℚ)]

private def mixed_111001 : ℚ := (43715/262144:ℚ)

private def form_111001 : CornerBilinear := cornerBilinearOf 1 shift_111001 mixed_111001

private theorem check_111001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111001) (cross:=mixed_111001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111001) (ps:=profiles) box_111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt54 pt55 pt16 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw41,pw67,pw31,pw42] (by decide +kernel) (gx:=gap5Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private theorem check_11100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11100 :=
  adaptiveCornerCheck_split box_11100 false check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half true true

private def box_111010 : RayRectangle := box_11101.half false false

private def box_1110100 : RayRectangle := box_111010.half false false

private def box_11101000 : RayRectangle := box_1110100.half true false

private def box_111010000 : RayRectangle := box_11101000.half false false

private def box_1110100000 : RayRectangle := box_111010000.half false false

private def box_11101000000 : RayRectangle := box_1110100000.half true false

private def pw264 := cornerPower qLo qHi (13017961/16777216:ℚ) (6689192556132,6689192556153) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (16342167/16777216:ℚ) (9592132714178,9592132714184) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (89239/16777216:ℚ) (2486184965,2486184968) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (4283543/16777216:ℚ) (1148812523689,1148812523709) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw139,pw89,![pw264,pw265,pw266,pw267]⟩

private def pw268 := cornerPower qLo qHi (27450679/33554432:ℚ) (7274385985022,7274385985040) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (33366729/33554432:ℚ) (9911482606889,9911482606892) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (860873/33554432:ℚ) (30104022437,30104022441) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (7152329/33554432:ℚ) (863000120382,863000120399) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw139,pw207,![pw268,pw269,pw270,pw271]⟩

private def gap33Cap : ℚ := 4*(pw164.cert.values.hi)

private theorem gap33 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_uniform pw164 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_11101000000 : Fin 3 → ℚ := ![(-118041/8192:ℚ), (7898645/8388608:ℚ), (-981763/1048576:ℚ)]

private def mixed_11101000000 : ℚ := (307791/16384:ℚ)

private def form_11101000000 : CornerBilinear := cornerBilinearOf 1 shift_11101000000 mixed_11101000000

private theorem check_11101000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101000000) (cross:=mixed_11101000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101000000) (ps:=profiles) box_11101000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt45 pt57 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw205,pw61,pw165,pw130] (by decide +kernel) (gx:=gap33Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private def box_11101000001 : RayRectangle := box_1110100000.half true true

private def pw272 := cornerPower qLo qHi (29415411/33554432:ℚ) (8116705999223,8116705999238) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (33499149/33554432:ℚ) (9973899349814,9973899349817) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (993293/33554432:ℚ) (37766904069,37766904073) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (5187597/33554432:ℚ) (518726339510,518726339523) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw139,pw196,![pw272,pw273,pw274,pw275]⟩

private def shift_11101000001 : Fin 3 → ℚ := ![(4557099/524288:ℚ), (5417621/8388608:ℚ), (-600067/1048576:ℚ)]

private def mixed_11101000001 : ℚ := (-316089/32768:ℚ)

private def form_11101000001 : CornerBilinear := cornerBilinearOf 1 shift_11101000001 mixed_11101000001

private theorem check_11101000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101000001) (cross:=mixed_11101000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101000001) (ps:=profiles) box_11101000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt45 pt46 pt58 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw83,pw52,pw165,pw109] (by decide +kernel) (gx:=gap33Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private theorem check_1110100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110100000 :=
  adaptiveCornerCheck_split box_1110100000 true check_11101000000 check_11101000001

private def box_1110100001 : RayRectangle := box_111010000.half false true

private def pw276 := cornerPower qLo qHi (29533861/33554432:ℚ) (8168570459429,8168570459444) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (33380699/33554432:ℚ) (9918060602244,9918060602247) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (1923419/33554432:ℚ) (107644072014,107644072020) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (6117723/33554432:ℚ) (673688272131,673688272146) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw123,pw196,![pw276,pw277,pw278,pw279]⟩

private def gap34Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw165.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw165 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1110100001 : Fin 3 → ℚ := ![(-1021297/262144:ℚ), (6792555/8388608:ℚ), (-1632113/2097152:ℚ)]

private def mixed_1110100001 : ℚ := (21861/4096:ℚ)

private def form_1110100001 : CornerBilinear := cornerBilinearOf 1 shift_1110100001 mixed_1110100001

private theorem check_1110100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110100001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110100001) (cross:=mixed_1110100001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110100001) (ps:=profiles) box_1110100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt57 pt59 pt52 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw83,pw61,pw140,pw130] (by decide +kernel) (gx:=gap34Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private theorem check_111010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111010000 :=
  adaptiveCornerCheck_split box_111010000 false check_1110100000 check_1110100001

private def box_111010001 : RayRectangle := box_11101000.half false true

private def pw280 := cornerPower qLo qHi (29655893/33554432:ℚ) (8222130733192,8222130733206) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (33258667/33554432:ℚ) (9860654349145,9860654349149) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (3898539/33554432:ℚ) (329838208334,329838208345) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (8092843/33554432:ℚ) (1049662908102,1049662908121) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw30,pw196,![pw280,pw281,pw282,pw283]⟩

private def shift_111010001 : Fin 3 → ℚ := ![(523519/1048576:ℚ), (8976403/16777216:ℚ), (-123767/262144:ℚ)]

private def mixed_111010001 : ℚ := (57575/131072:ℚ)

private def form_111010001 : CornerBilinear := cornerBilinearOf 1 shift_111010001 mixed_111010001

private theorem check_111010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111010001) (cross:=mixed_111010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111010001) (ps:=profiles) box_111010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt52 pt60 pt53 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw83,pw61,pw124,pw34] (by decide +kernel) (gx:=gap31Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private theorem check_11101000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101000 :=
  adaptiveCornerCheck_split box_11101000 false check_111010000 check_111010001

private def box_11101001 : RayRectangle := box_1110100.half true true

private def box_111010010 : RayRectangle := box_11101001.half false false

private def pw284 := cornerPower qLo qHi (32182151/33554432:ℚ) (9359593454035,9359593454042) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (34926713/33554432:ℚ) (10655915014042,10655915014050) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (3469433/33554432:ℚ) (274178317781,274178317791) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw123,pw0,![pw284,pw285,pw286,pw286]⟩

private def shift_111010010 : Fin 3 → ℚ := ![(409605/524288:ℚ), (6010751/16777216:ℚ), (-510921/2097152:ℚ)]

private def mixed_111010010 : ℚ := (-40217/131072:ℚ)

private def form_111010010 : CornerBilinear := cornerBilinearOf 1 shift_111010010 mixed_111010010

private theorem check_111010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111010010) (cross:=mixed_111010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111010010) (ps:=profiles) box_111010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt47 pt60 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw67,pw129,pw124,pw206] (by decide +kernel) (gx:=gap30Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private def box_111010011 : RayRectangle := box_11101001.half false true

private def pw287 := cornerPower qLo qHi (32657467/33554432:ℚ) (9579638490787,9579638490793) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (34451397/33554432:ℚ) (10426986929288,10426986929294) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (5091269/33554432:ℚ) (503542822994,503542823007) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw30,pw0,![pw287,pw288,pw289,pw289]⟩

private def shift_111010011 : Fin 3 → ℚ := ![(849883/262144:ℚ), (3430429/16777216:ℚ), (-98927/1048576:ℚ)]

private def mixed_111010011 : ℚ := (-88321/32768:ℚ)

private def form_111010011 : CornerBilinear := cornerBilinearOf 1 shift_111010011 mixed_111010011

private theorem check_111010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111010011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111010011) (cross:=mixed_111010011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111010011) (ps:=profiles) box_111010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt60 pt62 pt61 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw61,pw129,pw146,pw50] (by decide +kernel) (gx:=gap31Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private theorem check_11101001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101001 :=
  adaptiveCornerCheck_split box_11101001 false check_111010010 check_111010011

private theorem check_1110100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110100 :=
  adaptiveCornerCheck_split box_1110100 true check_11101000 check_11101001

private def box_1110101 : RayRectangle := box_111010.half false true

private def box_11101010 : RayRectangle := box_1110101.half true false

private def pw290 := cornerPower qLo qHi (935081/1048576:ℚ) (8339634873884,8339634873897) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (1030999/1048576:ℚ) (9735622586284,9735622586289) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (244567/1048576:ℚ) (995367477985,995367478004) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (375639/1048576:ℚ) (1965067064662,1965067064687) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw17,pw196,![pw290,pw291,pw292,pw293]⟩

private def pw294 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def shift_11101010 : Fin 3 → ℚ := ![(71275/131072:ℚ), (8883041/16777216:ℚ), (-973565/2097152:ℚ)]

private def mixed_11101010 : ℚ := (98579/262144:ℚ)

private def form_11101010 : CornerBilinear := cornerBilinearOf 1 shift_11101010 mixed_11101010

private theorem check_11101010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101010) (cross:=mixed_11101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101010) (ps:=profiles) box_11101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt53 pt61 pt55 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw83,pw61,pw50,pw294] (by decide +kernel) (gx:=gap32Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_11101011 : RayRectangle := box_1110101.half true true

private def box_111010110 : RayRectangle := box_11101011.half true false

private def pw295 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (31475011/33554432:ℚ) (9035733226992,9035733227002) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (33536701/33554432:ℚ) (9991625956789,9991625956792) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (4176573/33554432:ℚ) (367891858925,367891858936) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (6273725/33554432:ℚ) (701118799845,701118799861) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw30,pw295,![pw296,pw297,pw298,pw299]⟩

private def pw300 := cornerPower qLo qHi (31612055/33554432:ℚ) (9098168340946,9098168340955) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (33399657/33554432:ℚ) (9926989851994,9926989851997) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (8233833/33554432:ℚ) (1078794088595,1078794088614) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (10330985/33554432:ℚ) (1545682359110,1545682359132) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw17,pw295,![pw300,pw301,pw302,pw303]⟩

private def gap35Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (15/16:ℚ) pw41.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw41 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111010110 : Fin 3 → ℚ := ![(15283/2097152:ℚ), (3667711/4194304:ℚ), (-900197/1048576:ℚ)]

private def mixed_111010110 : ℚ := (129655/131072:ℚ)

private def form_111010110 : CornerBilinear := cornerBilinearOf 1 shift_111010110 mixed_111010110

private theorem check_111010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111010110) (cross:=mixed_111010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111010110) (ps:=profiles) box_111010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt61 pt65 pt64 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw67,pw61,pw50,pw141] (by decide +kernel) (gx:=gap32Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private def box_111010111 : RayRectangle := box_11101011.half true true

private def pw304 := cornerPower qLo qHi (8343987/8388608:ℚ) (9915823338044,9915823338047) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (8433229/8388608:ℚ) (10084438991021,10084438991025) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (2141773/8388608:ℚ) (1148813798913,1148813798933) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw17,pw0,![pw304,pw305,pw306,pw306]⟩

private def gap36Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (1:ℚ) pw32.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((1:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111010111 : Fin 3 → ℚ := ![(10681663/2097152:ℚ), (-2772733/8388608:ℚ), (447557/1048576:ℚ)]

private def mixed_111010111 : ℚ := (-581437/131072:ℚ)

private def form_111010111 : CornerBilinear := cornerBilinearOf 1 shift_111010111 mixed_111010111

private theorem check_111010111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111010111) (cross:=mixed_111010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111010111) (ps:=profiles) box_111010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt65 pt63 pt66 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw61,pw52,pw130,pw84] (by decide +kernel) (gx:=gap32Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private theorem check_11101011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101011 :=
  adaptiveCornerCheck_split box_11101011 true check_111010110 check_111010111

private theorem check_1110101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110101 :=
  adaptiveCornerCheck_split box_1110101 true check_11101010 check_11101011

private theorem check_111010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111010 :=
  adaptiveCornerCheck_split box_111010 false check_1110100 check_1110101

private def box_111011 : RayRectangle := box_11101.half false true

private def box_1110110 : RayRectangle := box_111011.half true false

private def box_11101100 : RayRectangle := box_1110110.half true false

private def pw307 := cornerPower qLo qHi (28213569/33554432:ℚ) (7597403963433,7597403963450) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (32603839/33554432:ℚ) (9554717314959,9554717314965) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (7438015/33554432:ℚ) (918269968804,918269968822) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (13729471/33554432:ℚ) (2425952284683,2425952284709) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw17,pw207,![pw307,pw308,pw309,pw310]⟩

private def pw311 := cornerPower qLo qHi (29449487/33554432:ℚ) (8131614006487,8131614006502) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (31367921/33554432:ℚ) (8987055216497,8987055216506) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (14590705/33554432:ℚ) (2671535091068,2671535091095) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (20882161/33554432:ℚ) (4715613668101,4715613668128) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw12,pw207,![pw311,pw312,pw313,pw314]⟩

private def shift_11101100 : Fin 3 → ℚ := ![(874277/2097152:ℚ), (6148365/16777216:ℚ), (-1633/8192:ℚ)]

private def mixed_11101100 : ℚ := (11633/32768:ℚ)

private def form_11101100 : CornerBilinear := cornerBilinearOf 1 shift_11101100 mixed_11101100

private theorem check_11101100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101100) (cross:=mixed_11101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101100) (ps:=profiles) box_11101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt55 pt68 pt56 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw83,pw61,pw68,pw43] (by decide +kernel) (gx:=gap5Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private def box_11101101 : RayRectangle := box_1110110.half true true

private def pw315 := cornerPower qLo qHi (3814905/4194304:ℚ) (8604731105371,8604731105383) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (4049415/4194304:ℚ) (9458045501590,9458045501597) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (1952263/4194304:ℚ) (2975772651952,2975772651979) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (2476551/4194304:ℚ) (4338509610424,4338509610451) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw12,pw196,![pw315,pw316,pw317,pw318]⟩

private def shift_11101101 : Fin 3 → ℚ := ![(-1338031/1048576:ℚ), (10163687/8388608:ℚ), (-1299717/1048576:ℚ)]

private def mixed_11101101 : ℚ := (319635/131072:ℚ)

private def form_11101101 : CornerBilinear := cornerBilinearOf 1 shift_11101101 mixed_11101101

private theorem check_11101101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101101) (cross:=mixed_11101101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101101) (ps:=profiles) box_11101101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt68 pt64 pt69 pt70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw32,pw61,pw294,pw66] (by decide +kernel) (gx:=gap5Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private theorem check_1110110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110110 :=
  adaptiveCornerCheck_split box_1110110 true check_11101100 check_11101101

private def box_1110111 : RayRectangle := box_111011.half true true

private def box_11101110 : RayRectangle := box_1110111.half false false

private def pw319 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (30016319/33554432:ℚ) (8381075762141,8381075762154) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (32898241/33554432:ℚ) (9691822187662,9691822187667) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (11926721/33554432:ℚ) (1940837378453,1940837378477) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (16121025/33554432:ℚ) (3129073125244,3129073125271) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw319,pw196,![pw320,pw321,pw322,pw323]⟩

private def pw324 := cornerPower qLo qHi (16704025/16777216:ℚ) (9930943916072,9930943916076) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (16850407/16777216:ℚ) (10069232534465,10069232534468) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (6364647/16777216:ℚ) (2151875048069,2151875048095) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw319,pw0,![pw324,pw325,pw326,pw326]⟩

private def gap37Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw50.cert.values.hi

private theorem gap37 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_separated pw50 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11101110 : Fin 3 → ℚ := ![(786025/1048576:ℚ), (754895/1048576:ℚ), (-739727/1048576:ℚ)]

private def mixed_11101110 : ℚ := (61625/262144:ℚ)

private def form_11101110 : CornerBilinear := cornerBilinearOf 1 shift_11101110 mixed_11101110

private theorem check_11101110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101110) (cross:=mixed_11101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101110) (ps:=profiles) box_11101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt64 pt67 pt71 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw61,pw52,pw31,pw29] (by decide +kernel) (gx:=gap37Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private def box_11101111 : RayRectangle := box_1110111.half false true

private def pw327 := cornerPower qLo qHi (4179793/4194304:ℚ) (9945220692811,9945220692814) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (4208815/4194304:ℚ) (10054890281418,10054890281421) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (2111663/4194304:ℚ) (3369963792701,3369963792729) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw12,pw0,![pw327,pw328,pw329,pw329]⟩

private def gap38Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw141.cert.values.hi

private theorem gap38 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_separated pw141 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11101111 : Fin 3 → ℚ := ![(-857079/1048576:ℚ), (1371059/1048576:ℚ), (-678115/524288:ℚ)]

private def mixed_11101111 : ℚ := (472627/262144:ℚ)

private def form_11101111 : CornerBilinear := cornerBilinearOf 1 shift_11101111 mixed_11101111

private theorem check_11101111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101111) (cross:=mixed_11101111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101111) (ps:=profiles) box_11101111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt71 pt72 pt70 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw61,pw52,pw51,pw73] (by decide +kernel) (gx:=gap38Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private theorem check_1110111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110111 :=
  adaptiveCornerCheck_split box_1110111 false check_11101110 check_11101111

private theorem check_111011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111011 :=
  adaptiveCornerCheck_split box_111011 true check_1110110 check_1110111

private theorem check_11101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101 :=
  adaptiveCornerCheck_split box_11101 false check_111010 check_111011

private theorem check_1110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110 :=
  adaptiveCornerCheck_split box_1110 true check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def box_11110 : RayRectangle := box_1111.half true false

private def pw330 := cornerPower qLo qHi (30575439/33554432:ℚ) (8629858354722,8629858354733) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (28144817/33554432:ℚ) (7568081411142,7568081411159) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (36533425/33554432:ℚ) (11443247820618,11443247820632) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw0,pw89,![pw330,pw331,pw331,pw332]⟩

private def shift_11110 : Fin 3 → ℚ := ![(2860257/4194304:ℚ), (3987875/16777216:ℚ), (-134723/2097152:ℚ)]

private def mixed_11110 : ℚ := (78445/1048576:ℚ)

private def form_11110 : CornerBilinear := cornerBilinearOf 1 shift_11110 mixed_11110

private theorem check_11110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11110) (cross:=mixed_11110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11110) (ps:=profiles) box_11110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt56 pt17 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw32,pw83,pw205,pw192] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_11111 : RayRectangle := box_1111.half true true

private def box_111110 : RayRectangle := box_11111.half true false

private def pw333 := cornerPower qLo qHi (16286969/16777216:ℚ) (9540832589916,9540832589922) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (15170311/16777216:ℚ) (8525048570394,8525048570406) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (17267463/16777216:ℚ) (10467084312062,10467084312069) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw0,pw196,![pw333,pw334,pw334,pw335]⟩

private def shift_111110 : Fin 3 → ℚ := ![(1333707/2097152:ℚ), (4300331/16777216:ℚ), (-186799/2097152:ℚ)]

private def mixed_111110 : ℚ := (71363/524288:ℚ)

private def form_111110 : CornerBilinear := cornerBilinearOf 1 shift_111110 mixed_111110

private theorem check_111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111110) (cross:=mixed_111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111110) (ps:=profiles) box_111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt56 pt70 pt74 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw61,pw67,pw83,pw53] (by decide +kernel) (gx:=gap10Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_111111 : RayRectangle := box_11111.half true true

private def box_1111110 : RayRectangle := box_111111.half false false

private def box_11111100 : RayRectangle := box_1111110.half true false

private def pw336 := cornerPower qLo qHi (31885693/33554432:ℚ) (9223307567606,9223307567614) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (33126019/33554432:ℚ) (9798393734562,9798393734566) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (16348803/33554432:ℚ) (3199435646511,3199435646539) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (18445955/33554432:ℚ) (3873909586698,3873909586726) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw12,pw295,![pw336,pw337,pw338,pw339]⟩

private def pw340 := cornerPower qLo qHi (15803191/16777216:ℚ) (9095580663038,9095580663047) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (15654089/16777216:ℚ) (8959941088922,8959941088932) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (11459785/16777216:ℚ) (5465373885482,5465373885507) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (13556937/16777216:ℚ) (7133432181798,7133432181818) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw89,pw196,![pw340,pw341,pw342,pw343]⟩

private def pw344 := cornerPower qLo qHi (8167517/8388608:ℚ) (9585497708474,9585497708480) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (8085411/8388608:ℚ) (9433219447570,9433219447577) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (5988259/8388608:ℚ) (5861090271098,5861090271122) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (6512547/8388608:ℚ) (6695002762216,6695002762237) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw89,pw295,![pw344,pw345,pw346,pw347]⟩

private def shift_11111100 : Fin 3 → ℚ := ![(-141447/524288:ℚ), (8020039/8388608:ℚ), (-923411/1048576:ℚ)]

private def mixed_11111100 : ℚ := (302767/262144:ℚ)

private def form_11111100 : CornerBilinear := cornerBilinearOf 1 shift_11111100 mixed_11111100

private theorem check_11111100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11111100) (cross:=mixed_11111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11111100) (ps:=profiles) box_11111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt70 pt76 pt77 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw61,pw61,pw82,pw42] (by decide +kernel) (gx:=gap11Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private def box_11111101 : RayRectangle := box_1111110.half true true

private def box_111111010 : RayRectangle := box_11111101.half false false

private def pw348 := cornerPower qLo qHi (32146113/33554432:ℚ) (9342986908454,9342986908461) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (32865599/33554432:ℚ) (9676585083281,9676585083286) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (20282687/33554432:ℚ) (4502860781074,4502860781101) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (22379839/33554432:ℚ) (5262793091821,5262793091847) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw110,pw295,![pw348,pw349,pw350,pw351]⟩

private def pw352 := cornerPower qLo qHi (16819817/16777216:ℚ) (10040275523626,10040275523629) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (16734615/16777216:ℚ) (9959784255137,9959784255141) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (10443159/16777216:ℚ) (4717101613788,4717101613815) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw110,pw0,![pw352,pw353,pw354,pw354]⟩

private def shift_111111010 : Fin 3 → ℚ := ![(474891/1048576:ℚ), (798173/1048576:ℚ), (-740595/1048576:ℚ)]

private def mixed_111111010 : ℚ := (29565/65536:ℚ)

private def form_111111010 : CornerBilinear := cornerBilinearOf 1 shift_111111010 mixed_111111010

private theorem check_111111010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111111010) (cross:=mixed_111111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111111010) (ps:=profiles) box_111111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt76 pt73 pt79 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw52,pw52,pw66,pw72] (by decide +kernel) (gx:=gap14Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private def box_111111011 : RayRectangle := box_11111101.half false true

private def pw355 := cornerPower qLo qHi (33836557/33554432:ℚ) (10133590671284,10133590671288) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (33272307/33554432:ℚ) (9867064767112,9867064767116) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (24883699/33554432:ℚ) (6226105413697,6226105413720) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw89,pw0,![pw355,pw356,pw357,pw357]⟩

private def shift_111111011 : Fin 3 → ℚ := ![(-3332283/2097152:ℚ), (34181093/16777216:ℚ), (-2080105/1048576:ℚ)]

private def mixed_111111011 : ℚ := (40879/16384:ℚ)

private def form_111111011 : CornerBilinear := cornerBilinearOf 1 shift_111111011 mixed_111111011

private theorem check_111111011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111111011) (cross:=mixed_111111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111111011) (ps:=profiles) box_111111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt79 pt80 pt78 pt81 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw52,pw61,pw103,pw14] (by decide +kernel) (gx:=gap15Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private theorem check_11111101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11111101 :=
  adaptiveCornerCheck_split box_11111101 false check_111111010 check_111111011

private theorem check_1111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1111110 :=
  adaptiveCornerCheck_split box_1111110 true check_11111100 check_11111101

private def box_1111111 : RayRectangle := box_111111.half false true

private def pw358 := cornerPower qLo qHi (8675343/8388608:ℚ) (10547154512249,10547154512256) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (8101873/8388608:ℚ) (9463678605749,9463678605756) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw358,pw359,pw359,pw359]⟩

private def shift_1111111 : Fin 3 → ℚ := ![(2507561/4194304:ℚ), (365143/1048576:ℚ), (-220623/1048576:ℚ)]

private def mixed_1111111 : ℚ := (102741/524288:ℚ)

private def form_1111111 : CornerBilinear := cornerBilinearOf 1 shift_1111111 mixed_1111111

private theorem check_1111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111111) (cross:=mixed_1111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111111) (ps:=profiles) box_1111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt77 pt81 pt75 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw129,pw61,pw67,pw52] (by decide +kernel) (gx:=gap12Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private theorem check_111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111111 :=
  adaptiveCornerCheck_split box_111111 false check_1111110 check_1111111

private theorem check_11111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11111 :=
  adaptiveCornerCheck_split box_11111 true check_111110 check_111111

private theorem check_1111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1111 :=
  adaptiveCornerCheck_split box_1111 true check_11110 check_11111

private theorem check_111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111 :=
  adaptiveCornerCheck_split box_111 false check_1110 check_1111

private theorem check_11 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11 :=
  adaptiveCornerCheck_split box_11 false check_110 check_111

private theorem check_1 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_split box_1 true check_10 check_11

private theorem check_root : AdaptiveCornerCheck 1 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root true check_0 check_1

def weights : Fin 10 → Fin 4 → ℚ := ![![(47/100:ℚ), (321/800:ℚ), (79/800:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (321/800:ℚ), (19/160:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (167/400:ℚ), (33/400:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (671/1600:ℚ), (33/400:ℚ), (9/320:ℚ)], ![(47/100:ℚ), (671/1600:ℚ), (161/1600:ℚ), (1/100:ℚ)], ![(389/800:ℚ), (321/800:ℚ), (33/400:ℚ), (3/100:ℚ)], ![(781/1600:ℚ), (671/1600:ℚ), (33/400:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (321/800:ℚ), (33/400:ℚ), (21/800:ℚ)], ![(49/100:ℚ), (321/800:ℚ), (79/800:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (167/400:ℚ), (33/400:ℚ), (1/100:ℚ)]]

def coeffs : Fin 10 → Fin 3 → ℚ := ![![(3175287/25000000:ℚ), (422966803/1000000000:ℚ), (450021717/1000000000:ℚ)], ![(127877991/1000000000:ℚ), (403133553/1000000000:ℚ), (58623557/125000000:ℚ)], ![(22180207/200000000:ℚ), (109083047/250000000:ℚ), (452766777/1000000000:ℚ)], ![(109143043/1000000000:ℚ), (109196929/250000000:ℚ), (454069241/1000000000:ℚ)], ![(109927381/1000000000:ℚ), (421358783/1000000000:ℚ), (117178459/250000000:ℚ)], ![(6934579/62500000:ℚ), (85639579/200000000:ℚ), (460848841/1000000000:ℚ)], ![(92050901/1000000000:ℚ), (42550079/100000000:ℚ), (482448309/1000000000:ℚ)], ![(53717079/500000000:ℚ), (425004009/1000000000:ℚ), (467561833/1000000000:ℚ)], ![(10817041/100000000:ℚ), (408008231/1000000000:ℚ), (483821359/1000000000:ℚ)], ![(23003049/250000000:ℚ), (423385413/1000000000:ℚ), (484602391/1000000000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 10, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 1 x y) h := by
  have hX : box_root.horizontal.Contains x := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hx
  have hY : box_root.vertical.Contains y := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hy
  obtain ⟨h,H⟩ := check_root x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaSeamThinStrip111110Chart1
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaSeamThinStrip1000Chart1

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(11/25:ℚ), (151/400:ℚ), (61/400:ℚ), (3/100:ℚ)],![(181085967/1000000000:ℚ), (78431407/200000000:ℚ), (213378499/500000000:ℚ)]⟩,
  ⟨![(11/25:ℚ), (159/400:ℚ), (61/400:ℚ), (1/100:ℚ)],![(40369399/250000000:ℚ), (199966463/500000000:ℚ), (219294739/500000000:ℚ)]⟩,
  ⟨![(11/25:ℚ), (327/800:ℚ), (97/800:ℚ), (3/100:ℚ)],![(149641923/1000000000:ℚ), (416700039/1000000000:ℚ), (216829019/500000000:ℚ)]⟩,
  ⟨![(11/25:ℚ), (327/800:ℚ), (113/800:ℚ), (1/100:ℚ)],![(74982309/500000000:ℚ), (205574813/500000000:ℚ), (109721439/250000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (139/400:ℚ), (61/400:ℚ), (3/100:ℚ)],![(36193707/200000000:ℚ), (368002479/1000000000:ℚ), (225514493/500000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (147/400:ℚ), (61/400:ℚ), (1/100:ℚ)],![(40357443/250000000:ℚ), (372811991/1000000000:ℚ), (465758237/1000000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (327/800:ℚ), (73/800:ℚ), (3/100:ℚ)],![(235301/1953125:ℚ), (211983477/500000000:ℚ), (227779467/500000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (327/800:ℚ), (89/800:ℚ), (1/100:ℚ)],![(235301/1953125:ℚ), (412297319/1000000000:ℚ), (467228569/1000000000:ℚ)]⟩
]

private def profiles : List CornerProfile := rayProfiles.map (fun p => cornerProfileOf 1 p.weights p.coefficients)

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

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (848807/8388608:ℚ) (264942118753,264942118762) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (15928409/8388608:ℚ) (27630218359911,27630218360103) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw2,pw1]⟩

private def pw3 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (5413397/33554432:ℚ) (554965375614,554965375628) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (28141035/33554432:ℚ) (7566469612400,7566469612417) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (38967829/33554432:ℚ) (12675156494764,12675156494788) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (1236375/33554432:ℚ) (53431611328,53431611333) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (32318057/33554432:ℚ) (9422317680818,9422317680825) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (34790807/33554432:ℚ) (10590270893017,10590270893024) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw7,pw8,pw9]⟩

private def pw10 := cornerPower qLo qHi (10011779/33554432:ℚ) (1470674140669,1470674140691) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (23542653/33554432:ℚ) (5702732548313,5702732548338) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw10,pw11]⟩

private def pw12 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def gap0Cap : ℚ := 4*(pw12.cert.values.hi)

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_uniform pw12 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw13 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def pw14 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def pw15 := cornerPower (2-qHi) (2-qLo) (32/61:ℚ) (7650940999994,7650941000050) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def shift_00 : Fin 3 → ℚ := ![(6089417/8388608:ℚ), (6765437/16777216:ℚ), (2764531/8388608:ℚ)]

private def mixed_00 : ℚ := (-2439529/16777216:ℚ)

private def form_00 : CornerBilinear := cornerBilinearOf 1 shift_00 mixed_00

private theorem check_00 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00) (cross:=mixed_00)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00) (ps:=profiles) box_00 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw13,pw14,pw15,pw16] (by decide +kernel) (gx:=gap0Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_01 : RayRectangle := box_0.half false true

private def pw17 := cornerPower qLo qHi (87871/16777216:ℚ) (2426049861,2426049864) (by decide +kernel)

private def pw18 := cornerPower qLo qHi (33466561/16777216:ℚ) (29875576322498,29875576322721) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw17,pw17,pw17,pw18]⟩

private def pw19 := cornerPower qLo qHi (19293089/33554432:ℚ) (4159654278058,4159654278085) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (14261343/33554432:ℚ) (2576585925537,2576585925564) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (47815775/33554432:ℚ) (17530770503661,17530770503731) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw19,pw20,pw20,pw21]⟩

private def gap1Cap : ℚ := 4*(pw12.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw12 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw22 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def pw23 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def pw24 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw25 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (by decide +kernel)

private def shift_01 : Fin 3 → ℚ := ![(3747953/8388608:ℚ), (6765437/16777216:ℚ), (2764531/8388608:ℚ)]

private def mixed_01 : ℚ := (-7869193/16777216:ℚ)

private def form_01 : CornerBilinear := cornerBilinearOf 1 shift_01 mixed_01

private theorem check_01 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01) (cross:=mixed_01)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01) (ps:=profiles) box_01 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt3 pt4 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw22,pw23,pw24,pw25] (by decide +kernel) (gx:=gap1Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private theorem check_0 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half true true

private def box_10 : RayRectangle := box_1.half true false

private def box_100 : RayRectangle := box_10.half false false

private def box_1000 : RayRectangle := box_100.half true false

private def box_10000 : RayRectangle := box_1000.half false false

private def pw26 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (150179/524288:ℚ) (1378566231688,1378566231710) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (505181/524288:ℚ) (9428569208260,9428569208267) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (543395/524288:ℚ) (10583745395107,10583745395114) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw0,pw26,![pw27,pw28,pw29,pw27]⟩

private def pw30 := cornerPower qLo qHi (1873241/8388608:ℚ) (929045248278,929045248296) (by decide +kernel)

private def pw31 := cornerPower qLo qHi (6515367/8388608:ℚ) (6699598158675,6699598158696) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (6067545/8388608:ℚ) (5984562374549,5984562374573) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (2321063/8388608:ℚ) (1304926992225,1304926992246) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw12,pw3,![pw30,pw31,pw32,pw33]⟩

private def pw34 := cornerPower qLo qHi (10941887/33554432:ℚ) (1693034656992,1693034657015) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (31001153/33554432:ℚ) (8821076681758,8821076681769) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (19330495/33554432:ℚ) (4172444022595,4172444022622) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (5835329/33554432:ℚ) (625069753417,625069753431) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw12,pw26,![pw34,pw35,pw36,pw37]⟩

private def pw38 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap2Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw38.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw38 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw39 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def gap3Cap : ℚ := 4*(pw39.cert.values.hi)

private theorem gap3 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_uniform pw39 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw40 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def pw41 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (by decide +kernel)

private def shift_10000 : Fin 3 → ℚ := ![(6309041/8388608:ℚ), (7204685/16777216:ℚ), (1494517/4194304:ℚ)]

private def mixed_10000 : ℚ := (46821/131072:ℚ)

private def form_10000 : CornerBilinear := cornerBilinearOf 1 shift_10000 mixed_10000

private theorem check_10000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10000) (cross:=mixed_10000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10000) (ps:=profiles) box_10000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt6 pt7 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw40,pw24,pw41,pw13] (by decide +kernel) (gx:=gap2Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_10001 : RayRectangle := box_1000.half false true

private def box_100010 : RayRectangle := box_10001.half true false

private def pw42 := cornerPower qLo qHi (2296139/8388608:ℚ) (1282787490775,1282787490795) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (7141045/8388608:ℚ) (7747588315594,7747588315610) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (5441867/8388608:ℚ) (5036386072523,5036386072549) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (1898165/8388608:ℚ) (948713404906,948713404924) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw12,pw39,![pw42,pw43,pw44,pw45]⟩

private def pw46 := cornerPower qLo qHi (745613/2097152:ℚ) (1941633641541,1941633641565) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (1613683/2097152:ℚ) (6601045812716,6601045812738) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (483469/2097152:ℚ) (977157958450,977157958469) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (1351539/2097152:ℚ) (4984103496929,4984103496956) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw3,pw39,![pw46,pw47,pw48,pw49]⟩

private def gap4Cap : ℚ := 4*(pw26.cert.values.hi)

private theorem gap4 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_uniform pw26 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw50 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def gap5Cap : ℚ := 4*(pw50.cert.values.hi)

private theorem gap5 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_uniform pw50 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw51 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def pw52 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw53 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def shift_100010 : Fin 3 → ℚ := ![(5869793/8388608:ℚ), (6765437/16777216:ℚ), (179123/2097152:ℚ)]

private def mixed_100010 : ℚ := (-226437/1048576:ℚ)

private def form_100010 : CornerBilinear := cornerBilinearOf 1 shift_100010 mixed_100010

private theorem check_100010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100010) (cross:=mixed_100010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100010) (ps:=profiles) box_100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt9 pt3 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw51,pw52,pw53,pw23] (by decide +kernel) (gx:=gap4Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_100011 : RayRectangle := box_10001.half true true

private def pw54 := cornerPower qLo qHi (7041925/16777216:ℚ) (2525945435158,2525945435185) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (13929595/16777216:ℚ) (7446711009988,7446711010006) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (2847621/16777216:ℚ) (601453580639,601453580653) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (9735291/16777216:ℚ) (4220470751253,4220470751280) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw3,pw26,![pw54,pw55,pw56,pw57]⟩

private def pw58 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap6Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw58.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw58 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw59 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def pw60 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def pw61 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def shift_100011 : Fin 3 → ℚ := ![(6040067/8388608:ℚ), (3500725/8388608:ℚ), (-28445/1048576:ℚ)]

private def mixed_100011 : ℚ := (-396711/1048576:ℚ)

private def form_100011 : CornerBilinear := cornerBilinearOf 1 shift_100011 mixed_100011

private theorem check_100011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100011) (cross:=mixed_100011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100011) (ps:=profiles) box_100011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt8 pt10 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw59,pw60,pw61,pw61] (by decide +kernel) (gx:=gap4Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_10001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10001 :=
  adaptiveCornerCheck_split box_10001 true check_100010 check_100011

private theorem check_1000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1000 :=
  adaptiveCornerCheck_split box_1000 false check_10000 check_10001

private def box_1001 : RayRectangle := box_100.half true true

private def box_10010 : RayRectangle := box_1001.half false false

private def pw62 := cornerPower qLo qHi (29629/65536:ℚ) (2841604774305,2841604774332) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (68675/65536:ℚ) (10769720611245,10769720611253) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (62397/65536:ℚ) (9251551890984,9251551890992) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw0,pw12,![pw62,pw63,pw64,pw62]⟩

private def pw65 := cornerPower qLo qHi (16881551/33554432:ℚ) (3366248526170,3366248526198) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (33450097/33554432:ℚ) (9950761614767,9950761614771) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (104335/33554432:ℚ) (1061676064,1061676067) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw12,pw12,![pw65,pw66,pw65,pw67]⟩

private def pw68 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap7Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw68.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw68 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw69 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def pw70 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def shift_10010 : Fin 3 → ℚ := ![(7439249/8388608:ℚ), (5412817/8388608:ℚ), (-66451/131072:ℚ)]

private def mixed_10010 : ℚ := (-23817/131072:ℚ)

private def form_10010 : CornerBilinear := cornerBilinearOf 1 shift_10010 mixed_10010

private theorem check_10010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010) (cross:=mixed_10010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010) (ps:=profiles) box_10010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt12 pt8 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw69,pw16,pw16,pw70] (by decide +kernel) (gx:=gap2Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_10011 : RayRectangle := box_1001.half false true

private def box_100110 : RayRectangle := box_10011.half false false

private def pw71 := cornerPower qLo qHi (772531/2097152:ℚ) (2053901370720,2053901370745) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (1848909/2097152:ℚ) (8189922109406,8189922109420) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (800333/2097152:ℚ) (2172282886323,2172282886349) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw26,pw26,![pw71,pw72,pw71,pw73]⟩

private def pw74 := cornerPower qLo qHi (274895/524288:ℚ) (3593946748662,3593946748690) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (511537/524288:ℚ) (9617278866717,9617278866722) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (143823/524288:ℚ) (1287243388361,1287243388382) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (118321/524288:ℚ) (944732654811,944732654829) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw26,pw12,![pw74,pw75,pw76,pw77]⟩

private def gap8Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw68.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw68 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw78 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw79 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def shift_100110 : Fin 3 → ℚ := ![(2068815/4194304:ℚ), (7524015/16777216:ℚ), (-20725/262144:ℚ)]

private def mixed_100110 : ℚ := (11045/16384:ℚ)

private def form_100110 : CornerBilinear := cornerBilinearOf 1 shift_100110 mixed_100110

private theorem check_100110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100110) (cross:=mixed_100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100110) (ps:=profiles) box_100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt13 pt14 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw69,pw78,pw22,pw79] (by decide +kernel) (gx:=gap8Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_100111 : RayRectangle := box_10011.half false true

private def box_1001110 : RayRectangle := box_100111.half false false

private def pw80 := cornerPower qLo qHi (3291961/8388608:ℚ) (2270557014794,2270557014819) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (7193799/8388608:ℚ) (7838499132323,7838499132339) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (2243385/8388608:ℚ) (1236390127814,1236390127834) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (4048071/8388608:ℚ) (3151023530602,3151023530629) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw39,pw26,![pw80,pw81,pw82,pw83]⟩

private def pw84 := cornerPower qLo qHi (2199347/4194304:ℚ) (3594431128669,3594431128697) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (4092109/4194304:ℚ) (9616582336497,9616582336502) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (626483/4194304:ℚ) (491152367615,491152367628) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (1470669/4194304:ℚ) (1899381902471,1899381902495) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw39,pw12,![pw84,pw85,pw86,pw87]⟩

private def gap9Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw58.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw58 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001110 : Fin 3 → ℚ := ![(30247/131072:ℚ), (100361/262144:ℚ), (71653/524288:ℚ)]

private def mixed_1001110 : ℚ := (201463/131072:ℚ)

private def form_1001110 : CornerBilinear := cornerBilinearOf 1 shift_1001110 mixed_1001110

private theorem check_1001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001110) (cross:=mixed_1001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001110) (ps:=profiles) box_1001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt15 pt16 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw69,pw78,pw51,pw38] (by decide +kernel) (gx:=gap9Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_1001111 : RayRectangle := box_100111.half false true

private def pw88 := cornerPower qLo qHi (9325821/16777216:ℚ) (3942598414320,3942598414348) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (15840003/16777216:ℚ) (9129184567187,9129184567196) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (937213/16777216:ℚ) (103330768406,103330768412) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (7451395/16777216:ℚ) (2762668377722,2762668377749) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw3,pw12,![pw88,pw89,pw90,pw91]⟩

private def gap10Cap : ℚ := 4*(pw50.cert.values.hi)

private theorem gap10 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_uniform pw50 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw92 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def pw93 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def shift_1001111 : Fin 3 → ℚ := ![(661003/1048576:ℚ), (3630579/8388608:ℚ), (-23343/262144:ℚ)]

private def mixed_1001111 : ℚ := (-35215/131072:ℚ)

private def form_1001111 : CornerBilinear := cornerBilinearOf 1 shift_1001111 mixed_1001111

private theorem check_1001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1001111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001111) (cross:=mixed_1001111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001111) (ps:=profiles) box_1001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt17 pt11 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw78,pw93,pw22] (by decide +kernel) (gx:=gap10Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private theorem check_100111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100111 :=
  adaptiveCornerCheck_split box_100111 false check_1001110 check_1001111

private theorem check_10011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10011 :=
  adaptiveCornerCheck_split box_10011 false check_100110 check_100111

private theorem check_1001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1001 :=
  adaptiveCornerCheck_split box_1001 false check_10010 check_10011

private theorem check_100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100 :=
  adaptiveCornerCheck_split box_100 true check_1000 check_1001

private def box_101 : RayRectangle := box_10.half false true

private def box_1010 : RayRectangle := box_101.half true false

private def pw94 := cornerPower qLo qHi (23768391/33554432:ℚ) (5789641780439,5789641780463) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (18174649/33554432:ℚ) (3783990769944,3783990769972) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (43340473/33554432:ℚ) (15002328957729,15002328957773) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw0,pw26,![pw94,pw95,pw95,pw96]⟩

private def pw97 := cornerPower (2-qHi) (2-qLo) (16/23:ℚ) (8601750288023,8601750288059) (by decide +kernel)

private def shift_1010 : Fin 3 → ℚ := ![(3747953/8388608:ℚ), (6765437/16777216:ℚ), (122233/4194304:ℚ)]

private def mixed_1010 : ℚ := (-403231/4194304:ℚ)

private def form_1010 : CornerBilinear := cornerBilinearOf 1 shift_1010 mixed_1010

private theorem check_1010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010) (cross:=mixed_1010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010) (ps:=profiles) box_1010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt3 pt11 pt5 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw14,pw92,pw97] (by decide +kernel) (gx:=gap1Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_1011 : RayRectangle := box_101.half true true

private def box_10110 : RayRectangle := box_1011.half false false

private def pw98 := cornerPower qLo qHi (10065791/16777216:ℚ) (4449807465519,4449807465546) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (10905729/16777216:ℚ) (5052527450490,5052527450516) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (2517121/16777216:ℚ) (494632723573,494632723586) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (15100033/16777216:ℚ) (8462538276768,8462538276781) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw12,pw26,![pw98,pw99,pw100,pw101]⟩

private def pw102 := cornerPower qLo qHi (24678403/33554432:ℚ) (6144887735018,6144887735041) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (25653245/33554432:ℚ) (6534033459639,6534033459661) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (8876029/33554432:ℚ) (1215163561643,1215163561664) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw12,pw12,![pw102,pw103,pw104,pw103]⟩

private def gap11Cap : ℚ := 4*(pw26.cert.values.hi)

private theorem gap11 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_uniform pw26 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw105 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def shift_10110 : Fin 3 → ℚ := ![(2319905/8388608:ℚ), (3630579/8388608:ℚ), (-23343/262144:ℚ)]

private def mixed_10110 : ℚ := (20971/2097152:ℚ)

private def form_10110 : CornerBilinear := cornerBilinearOf 1 shift_10110 mixed_10110

private theorem check_10110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10110) (cross:=mixed_10110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10110) (ps:=profiles) box_10110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt18 pt20 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw53,pw24,pw93,pw105] (by decide +kernel) (gx:=gap11Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_10111 : RayRectangle := box_1011.half false true

private def pw106 := cornerPower qLo qHi (7051579/8388608:ℚ) (7594308603166,7594308603183) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (5531333/8388608:ℚ) (5168250209391,5168250209417) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (9725637/8388608:ℚ) (12641517732154,12641517732177) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw0,pw12,![pw106,pw107,pw107,pw108]⟩

private def gap12Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw38.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw38 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw109 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def pw110 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def pw111 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (by decide +kernel)

private def shift_10111 : Fin 3 → ℚ := ![(4642903/8388608:ℚ), (308635/1048576:ℚ), (-461413/4194304:ℚ)]

private def mixed_10111 : ℚ := (3403/65536:ℚ)

private def form_10111 : CornerBilinear := cornerBilinearOf 1 shift_10111 mixed_10111

private theorem check_10111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10111) (cross:=mixed_10111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10111) (ps:=profiles) box_10111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt21 pt19 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw14,pw109,pw110,pw111] (by decide +kernel) (gx:=gap12Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private theorem check_1011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1011 :=
  adaptiveCornerCheck_split box_1011 false check_10110 check_10111

private theorem check_101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_101 :=
  adaptiveCornerCheck_split box_101 true check_1010 check_1011

private theorem check_10 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10 :=
  adaptiveCornerCheck_split box_10 false check_100 check_101

private def box_11 : RayRectangle := box_1.half true true

private def box_110 : RayRectangle := box_11.half false false

private def box_1100 : RayRectangle := box_110.half false false

private def pw112 := cornerPower qLo qHi (11652601/16777216:ℚ) (5611838436245,5611838436270) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (21901831/16777216:ℚ) (15257244125580,15257244125627) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw112,pw113,pw112,pw112]⟩

private def pw114 := cornerPower qLo qHi (13262249/16777216:ℚ) (6889235331025,6889235331045) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (20292183/16777216:ℚ) (13518607783272,13518607783302) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (4873641/16777216:ℚ) (1409570981238,1409570981260) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw12,pw0,![pw114,pw115,pw116,pw116]⟩

private def pw117 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def shift_1100 : Fin 3 → ℚ := ![(4092449/4194304:ℚ), (4667451/8388608:ℚ), (-690533/2097152:ℚ)]

private def mixed_1100 : ℚ := (-1507793/4194304:ℚ)

private def form_1100 : CornerBilinear := cornerBilinearOf 1 shift_1100 mixed_1100

private theorem check_1100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100) (cross:=mixed_1100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100) (ps:=profiles) box_1100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt23 pt13 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw117,pw111,pw24,pw23] (by decide +kernel) (gx:=gap2Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_1101 : RayRectangle := box_110.half false true

private def box_11010 : RayRectangle := box_1101.half false false

private def box_110100 : RayRectangle := box_11010.half true false

private def pw118 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (22023373/33554432:ℚ) (5130552742272,5130552742298) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (36696883/33554432:ℚ) (11524503119291,11524503119305) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (13634765/33554432:ℚ) (2399482707407,2399482707433) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (5246157/33554432:ℚ) (528037877927,528037877941) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw12,pw118,![pw119,pw120,pw121,pw122]⟩

private def pw123 := cornerPower qLo qHi (5990669/8388608:ℚ) (5864829353047,5864829353071) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (8689395/8388608:ℚ) (10574244664054,10574244664061) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (1796365/8388608:ℚ) (869344724523,869344724540) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (300787/8388608:ℚ) (51173641716,51173641721) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw26,pw118,![pw123,pw124,pw125,pw126]⟩

private def gap13Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw38.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw38 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw127 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def shift_110100 : Fin 3 → ℚ := ![(5937723/4194304:ℚ), (13666147/16777216:ℚ), (-1701333/2097152:ℚ)]

private def mixed_110100 : ℚ := (-613787/524288:ℚ)

private def form_110100 : CornerBilinear := cornerBilinearOf 1 shift_110100 mixed_110100

private theorem check_110100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110100) (cross:=mixed_110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110100) (ps:=profiles) box_110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt25 pt15 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw127,pw69,pw68] (by decide +kernel) (gx:=gap8Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_110101 : RayRectangle := box_11010.half true true

private def pw128 := cornerPower qLo qHi (14356095/16777216:ℚ) (7811313638756,7811313638772) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (19198337/16777216:ℚ) (12381965590510,12381965590531) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (1773183/16777216:ℚ) (283876834578,283876834587) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw26,pw0,![pw128,pw129,pw130,pw130]⟩

private def gap14Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw53.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw53 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw131 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (by decide +kernel)

private def shift_110101 : Fin 3 → ℚ := ![(375021/524288:ℚ), (2934473/8388608:ℚ), (-803599/4194304:ℚ)]

private def mixed_110101 : ℚ := (-248389/1048576:ℚ)

private def form_110101 : CornerBilinear := cornerBilinearOf 1 shift_110101 mixed_110101

private theorem check_110101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110101) (cross:=mixed_110101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110101) (ps:=profiles) box_110101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt24 pt26 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw52,pw131,pw59,pw13] (by decide +kernel) (gx:=gap8Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_11010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11010 :=
  adaptiveCornerCheck_split box_11010 true check_110100 check_110101

private def box_11011 : RayRectangle := box_1101.half false true

private def box_110110 : RayRectangle := box_11011.half true false

private def box_1101100 : RayRectangle := box_110110.half false false

private def box_11011000 : RayRectangle := box_1101100.half true false

private def pw132 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (5224793/8388608:ℚ) (4721703636870,4721703636896) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (8406695/8388608:ℚ) (10034195530139,10034195530143) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (2079065/8388608:ℚ) (1095961032140,1095961032159) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (1066663/8388608:ℚ) (380546958702,380546958713) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw26,pw132,![pw133,pw134,pw135,pw136]⟩

private def pw137 := cornerPower qLo qHi (21585979/33554432:ℚ) (4969993605431,4969993605457) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (32939973/33554432:ℚ) (9711315337584,9711315337589) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (4808763/33554432:ℚ) (459982127284,459982127296) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (7774149/33554432:ℚ) (984906538824,984906538843) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw39,pw132,![pw137,pw138,pw139,pw140]⟩

private def gap15Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw38.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw38 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw141 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def shift_11011000 : Fin 3 → ℚ := ![(1209225/524288:ℚ), (2235875/2097152:ℚ), (-1289681/1048576:ℚ)]

private def mixed_11011000 : ℚ := (-685311/262144:ℚ)

private def form_11011000 : CornerBilinear := cornerBilinearOf 1 shift_11011000 mixed_11011000

private theorem check_11011000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11011000) (cross:=mixed_11011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11011000) (ps:=profiles) box_11011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt28 pt17 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw61,pw141,pw93,pw51] (by decide +kernel) (gx:=gap9Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_11011001 : RayRectangle := box_1101100.half true true

private def pw142 := cornerPower qLo qHi (6238819/8388608:ℚ) (6254514619405,6254514619428) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (8441245/8388608:ℚ) (10099635899758,10099635899762) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (995939/8388608:ℚ) (341338364889,341338364900) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (1101213/8388608:ℚ) (400267780607,400267780619) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw39,pw118,![pw142,pw143,pw144,pw145]⟩

private def pw146 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def gap16Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (3/4:ℚ) pw146.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw146 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11011001 : Fin 3 → ℚ := ![(1469655/1048576:ℚ), (1609985/2097152:ℚ), (-788969/1048576:ℚ)]

private def mixed_11011001 : ℚ := (-305793/262144:ℚ)

private def form_11011001 : CornerBilinear := cornerBilinearOf 1 shift_11011001 mixed_11011001

private theorem check_11011001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11011001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11011001) (cross:=mixed_11011001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11011001) (ps:=profiles) box_11011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt26 pt29 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw53,pw16,pw68,pw68] (by decide +kernel) (gx:=gap9Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_1101100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101100 :=
  adaptiveCornerCheck_split box_1101100 true check_11011000 check_11011001

private def box_1101101 : RayRectangle := box_110110.half false true

private def box_11011010 : RayRectangle := box_1101101.half true false

private def box_110110100 : RayRectangle := box_11011010.half false false

private def pw147 := cornerPower qLo qHi (8990937/16777216:ℚ) (3720574258729,3720574258757) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (16174887/16777216:ℚ) (9436978161826,9436978161832) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (1650905/16777216:ℚ) (253481476372,253481476382) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (6737703/16777216:ℚ) (2355185536914,2355185536939) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw50,pw12,![pw147,pw148,pw149,pw150]⟩

private def pw151 := cornerPower qLo qHi (21586451/33554432:ℚ) (4970165850916,4970165850942) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (32939501/33554432:ℚ) (9711094784067,9711094784072) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (2712083/33554432:ℚ) (185572067121,185572067129) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (9870829/33554432:ℚ) (1437993257539,1437993257560) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw50,pw132,![pw151,pw152,pw153,pw154]⟩

private def pw155 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw156 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap17Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw156.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw156 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw157 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def shift_110110100 : Fin 3 → ℚ := ![(-442513/524288:ℚ), (705003/1048576:ℚ), (-1120799/2097152:ℚ)]

private def mixed_110110100 : ℚ := (193313/65536:ℚ)

private def form_110110100 : CornerBilinear := cornerBilinearOf 1 shift_110110100 mixed_110110100

private theorem check_110110100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110110100) (cross:=mixed_110110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110110100) (ps:=profiles) box_110110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt29 pt31 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw61,pw78,pw157,pw79] (by decide +kernel) (gx:=gap17Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_110110101 : RayRectangle := box_11011010.half false true

private def pw158 := cornerPower qLo qHi (5420181/8388608:ℚ) (5004612739808,5004612739834) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (8211307/8388608:ℚ) (9667080498222,9667080498228) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (177301/8388608:ℚ) (22142239649,22142239653) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (2968427/8388608:ℚ) (1927181987401,1927181987425) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw3,pw132,![pw158,pw159,pw160,pw161]⟩

private def gap18Cap : ℚ := 4*(pw155.cert.values.hi)

private theorem gap18 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_uniform pw155 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_110110101 : Fin 3 → ℚ := ![(-480793/262144:ℚ), (5120951/8388608:ℚ), (-465965/1048576:ℚ)]

private def mixed_110110101 : ℚ := (575495/131072:ℚ)

private def form_110110101 : CornerBilinear := cornerBilinearOf 1 shift_110110101 mixed_110110101

private theorem check_110110101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110110101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110110101) (cross:=mixed_110110101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110110101) (ps:=profiles) box_110110101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt32 pt18 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw61,pw78,pw58,pw70] (by decide +kernel) (gx:=gap18Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_11011010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11011010 :=
  adaptiveCornerCheck_split box_11011010 false check_110110100 check_110110101

private def box_11011011 : RayRectangle := box_1101101.half true true

private def box_110110110 : RayRectangle := box_11011011.half false false

private def pw162 := cornerPower qLo qHi (6284087/8388608:ℚ) (6326595699931,6326595699953) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (8395977/8388608:ℚ) (10013926731529,10013926731532) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (516919/8388608:ℚ) (120717865449,120717865456) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (1580233/8388608:ℚ) (709498824169,709498824185) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw50,pw118,![pw162,pw163,pw164,pw165]⟩

private def shift_110110110 : Fin 3 → ℚ := ![(15243/8192:ℚ), (6921389/8388608:ℚ), (-1633345/2097152:ℚ)]

private def mixed_110110110 : ℚ := (-22575/16384:ℚ)

private def form_110110110 : CornerBilinear := cornerBilinearOf 1 shift_110110110 mixed_110110110

private theorem check_110110110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110110110) (cross:=mixed_110110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110110110) (ps:=profiles) box_110110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt30 pt32 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw53,pw141,pw157,pw13] (by decide +kernel) (gx:=gap17Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_110110111 : RayRectangle := box_11011011.half false true

private def pw166 := cornerPower qLo qHi (25580511/33554432:ℚ) (6504695151008,6504695151030) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (33139745/33554432:ℚ) (9804829515500,9804829515504) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (414687/33554432:ℚ) (9458991574,9458991578) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (7973921/33554432:ℚ) (1025320949947,1025320949965) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw3,pw118,![pw166,pw167,pw168,pw169]⟩

private def pw170 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def shift_110110111 : Fin 3 → ℚ := ![(2703753/1048576:ℚ), (14595427/16777216:ℚ), (-1802635/2097152:ℚ)]

private def mixed_110110111 : ℚ := (-174945/65536:ℚ)

private def form_110110111 : CornerBilinear := cornerBilinearOf 1 shift_110110111 mixed_110110111

private theorem check_110110111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110110111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110110111) (cross:=mixed_110110111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110110111) (ps:=profiles) box_110110111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt34 pt33 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw109,pw141,pw170,pw51] (by decide +kernel) (gx:=gap18Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_11011011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11011011 :=
  adaptiveCornerCheck_split box_11011011 false check_110110110 check_110110111

private theorem check_1101101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101101 :=
  adaptiveCornerCheck_split box_1101101 true check_11011010 check_11011011

private theorem check_110110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110110 :=
  adaptiveCornerCheck_split box_110110 false check_1101100 check_1101101

private def box_110111 : RayRectangle := box_11011.half true true

private def box_1101110 : RayRectangle := box_110111.half false false

private def pw171 := cornerPower qLo qHi (15118149/16777216:ℚ) (8478635701192,8478635701204) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (18436283/16777216:ℚ) (11612071848480,11612071848495) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (438085/16777216:ℚ) (30956251740,30956251744) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw39,pw0,![pw171,pw172,pw173,pw173]⟩

private def pw174 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private def pw175 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def shift_1101110 : Fin 3 → ℚ := ![(674769/524288:ℚ), (4133465/8388608:ℚ), (-809113/2097152:ℚ)]

private def mixed_1101110 : ℚ := (-132877/131072:ℚ)

private def form_1101110 : CornerBilinear := cornerBilinearOf 1 shift_1101110 mixed_1101110

private theorem check_1101110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1101110) (cross:=mixed_1101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1101110) (ps:=profiles) box_1101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt27 pt30 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw105,pw174,pw175,pw157] (by decide +kernel) (gx:=gap9Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_1101111 : RayRectangle := box_110111.half false true

private def box_11011110 : RayRectangle := box_1101111.half true false

private def box_110111100 : RayRectangle := box_11011110.half false false

private def pw176 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (27600581/33554432:ℚ) (7337447185985,7337447186004) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (35313979/33554432:ℚ) (10843788457672,10843788457681) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (2434757/33554432:ℚ) (156408844341,156408844349) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (1759547/33554432:ℚ) (93474858416,93474858422) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw39,pw176,![pw177,pw178,pw179,pw180]⟩

private def pw181 := cornerPower qLo qHi (7094285/8388608:ℚ) (7667334636474,7667334636491) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (8634355/8388608:ℚ) (10468282408581,10468282408588) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (278541/8388608:ℚ) (45306053528,45306053533) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (770035/8388608:ℚ) (227043717545,227043717554) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw50,pw176,![pw181,pw182,pw183,pw184]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw53.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw53 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110111100 : Fin 3 → ℚ := ![(2220213/524288:ℚ), (7238735/8388608:ℚ), (-1739127/2097152:ℚ)]

private def mixed_110111100 : ℚ := (-595487/131072:ℚ)

private def form_110111100 : CornerBilinear := cornerBilinearOf 1 shift_110111100 mixed_110111100

private theorem check_110111100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110111100) (cross:=mixed_110111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110111100) (ps:=profiles) box_110111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt37 pt34 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw52,pw16,pw58,pw175] (by decide +kernel) (gx:=gap17Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_110111101 : RayRectangle := box_11011110.half false true

private def pw185 := cornerPower qLo qHi (29263391/33554432:ℚ) (8050321423053,8050321423067) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (33651169/33554432:ℚ) (10045732781938,10045732781941) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (96737/33554432:ℚ) (941772424,941772427) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (4291041/33554432:ℚ) (384000454469,384000454480) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw3,pw176,![pw185,pw186,pw187,pw188]⟩

private def shift_110111101 : Fin 3 → ℚ := ![(3256941/1048576:ℚ), (13293985/16777216:ℚ), (-24777/32768:ℚ)]

private def mixed_110111101 : ℚ := (-55261/16384:ℚ)

private def form_110111101 : CornerBilinear := cornerBilinearOf 1 shift_110111101 mixed_110111101

private theorem check_110111101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110111101) (cross:=mixed_110111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110111101) (ps:=profiles) box_110111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt38 pt35 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw52,pw141,pw156,pw68] (by decide +kernel) (gx:=gap18Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private theorem check_11011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11011110 :=
  adaptiveCornerCheck_split box_11011110 false check_110111100 check_110111101

private def box_11011111 : RayRectangle := box_1101111.half true true

private def pw189 := cornerPower qLo qHi (8166281/8388608:ℚ) (9583198687891,9583198687897) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (8610935/8388608:ℚ) (10423314094467,10423314094472) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (222327/8388608:ℚ) (31695184375,31695184379) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw189,pw190,pw191,pw191]⟩

private def gap20Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw52.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw52 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw192 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def shift_11011111 : Fin 3 → ℚ := ![(2898227/1048576:ℚ), (2831489/4194304:ℚ), (-1304581/2097152:ℚ)]

private def mixed_11011111 : ℚ := (-11969/4096:ℚ)

private def form_11011111 : CornerBilinear := cornerBilinearOf 1 shift_11011111 mixed_11011111

private theorem check_11011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11011111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11011111) (cross:=mixed_11011111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11011111) (ps:=profiles) box_11011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt36 pt39 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw78,pw192,pw170,pw157] (by decide +kernel) (gx:=gap10Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_1101111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101111 :=
  adaptiveCornerCheck_split box_1101111 true check_11011110 check_11011111

private theorem check_110111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110111 :=
  adaptiveCornerCheck_split box_110111 false check_1101110 check_1101111

private theorem check_11011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11011 :=
  adaptiveCornerCheck_split box_11011 true check_110110 check_110111

private theorem check_1101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101 :=
  adaptiveCornerCheck_split box_1101 false check_11010 check_11011

private theorem check_110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110 :=
  adaptiveCornerCheck_split box_110 false check_1100 check_1101

private def box_111 : RayRectangle := box_11.half false true

private def box_1110 : RayRectangle := box_111.half false false

private def box_11100 : RayRectangle := box_1110.half false false

private def box_111000 : RayRectangle := box_11100.half true false

private def box_1110000 : RayRectangle := box_111000.half false false

private def box_11100000 : RayRectangle := box_1110000.half true false

private def pw193 := cornerPower qLo qHi (2598159/4194304:ℚ) (4680982582776,4680982582803) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (3693297/4194304:ℚ) (8174057390419,8174057390433) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (23281/4194304:ℚ) (2659905585,2659905588) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (2120433/4194304:ℚ) (3392173668462,3392173668490) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw39,pw12,![pw193,pw194,pw195,pw196]⟩

private def pw197 := cornerPower qLo qHi (1473175/2097152:ℚ) (5713542668466,5713542668491) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (1934697/2097152:ℚ) (8800339895428,8800339895439) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (99689/2097152:ℚ) (80005911943,80005911949) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (886121/2097152:ℚ) (2552742888807,2552742888833) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw39,pw132,![pw197,pw198,pw199,pw200]⟩

private def shift_11100000 : Fin 3 → ℚ := ![(-505347/1048576:ℚ), (5120951/8388608:ℚ), (-465965/1048576:ℚ)]

private def mixed_11100000 : ℚ := (121777/131072:ℚ)

private def form_11100000 : CornerBilinear := cornerBilinearOf 1 shift_11100000 mixed_11100000

private theorem check_11100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11100000) (cross:=mixed_11100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11100000) (ps:=profiles) box_11100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt33 pt41 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw78,pw156,pw69] (by decide +kernel) (gx:=gap5Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_11100001 : RayRectangle := box_1110000.half true true

private def box_111000010 : RayRectangle := box_11100001.half false false

private def pw201 := cornerPower qLo qHi (22669473/33554432:ℚ) (5371152281243,5371152281269) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (31856479/33554432:ℚ) (9209917448590,9209917448598) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (399199/33554432:ℚ) (8905203764,8905203768) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (12982111/33554432:ℚ) (2220006346079,2220006346104) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw50,pw132,![pw201,pw202,pw203,pw204]⟩

private def pw205 := cornerPower qLo qHi (25689291/33554432:ℚ) (6548591185166,6548591185188) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (33030965/33554432:ℚ) (9753868087146,9753868087151) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (1573685/33554432:ℚ) (78316085774,78316085779) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (9962293/33554432:ℚ) (1459169374064,1459169374086) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw50,pw118,![pw205,pw206,pw207,pw208]⟩

private def gap21Cap : ℚ := 4*(pw155.cert.values.hi)

private theorem gap21 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_uniform pw155 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_111000010 : Fin 3 → ℚ := ![(-2170009/524288:ℚ), (14595427/16777216:ℚ), (-1802635/2097152:ℚ)]

private def mixed_111000010 : ℚ := (879969/131072:ℚ)

private def form_111000010 : CornerBilinear := cornerBilinearOf 1 shift_111000010 mixed_111000010

private theorem check_111000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111000010) (cross:=mixed_111000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111000010) (ps:=profiles) box_111000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt35 pt43 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw109,pw78,pw156,pw79] (by decide +kernel) (gx:=gap21Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_111000011 : RayRectangle := box_11100001.half false true

private def pw209 := cornerPower qLo qHi (26104157/33554432:ℚ) (6716999904488,6716999904509) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (32616099/33554432:ℚ) (9560412480126,9560412480132) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (3255971/33554432:ℚ) (247926556370,247926556379) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (11644579/33554432:ℚ) (1868572130642,1868572130666) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw39,pw118,![pw209,pw210,pw211,pw212]⟩

private def gap22Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw156.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw156 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111000011 : Fin 3 → ℚ := ![(-4463/2048:ℚ), (12540465/16777216:ℚ), (-1409127/2097152:ℚ)]

private def mixed_111000011 : ℚ := (486461/131072:ℚ)

private def form_111000011 : CornerBilinear := cornerBilinearOf 1 shift_111000011 mixed_111000011

private theorem check_111000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111000011) (cross:=mixed_111000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111000011) (ps:=profiles) box_111000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt44 pt42 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw109,pw78,pw58,pw59] (by decide +kernel) (gx:=gap22Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_11100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11100001 :=
  adaptiveCornerCheck_split box_11100001 false check_111000010 check_111000011

private theorem check_1110000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110000 :=
  adaptiveCornerCheck_split box_1110000 true check_11100000 check_11100001

private def box_1110001 : RayRectangle := box_111000.half false true

private def pw213 := cornerPower qLo qHi (22333423/33554432:ℚ) (5245503591641,5245503591666) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (27998225/33554432:ℚ) (7505700164889,7505700164906) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (2832401/33554432:ℚ) (198788813807,198788813816) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (19609617/33554432:ℚ) (4268337099789,4268337099816) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw26,pw12,![pw213,pw214,pw215,pw216]⟩

private def pw217 := cornerPower qLo qHi (27314483/33554432:ℚ) (7217265027281,7217265027299) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (31405773/33554432:ℚ) (9004249842135,9004249842144) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (6239949/33554432:ℚ) (695145580883,695145580898) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (14628557/33554432:ℚ) (2682528229987,2682528230014) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw26,pw118,![pw217,pw218,pw219,pw220]⟩

private def pw221 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def shift_1110001 : Fin 3 → ℚ := ![(-126649/2097152:ℚ), (8853515/16777216:ℚ), (-731203/2097152:ℚ)]

private def mixed_1110001 : ℚ := (337825/524288:ℚ)

private def form_1110001 : CornerBilinear := cornerBilinearOf 1 shift_1110001 mixed_1110001

private theorem check_1110001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110001) (cross:=mixed_1110001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110001) (ps:=profiles) box_1110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt45 pt46 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw14,pw78,pw221,pw22] (by decide +kernel) (gx:=gap6Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private theorem check_111000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111000 :=
  adaptiveCornerCheck_split box_111000 false check_1110000 check_1110001

private def box_111001 : RayRectangle := box_11100.half true true

private def box_1110010 : RayRectangle := box_111001.half false false

private def box_11100100 : RayRectangle := box_1110010.half false false

private def box_111001000 : RayRectangle := box_11100100.half true false

private def pw222 := cornerPower qLo qHi (14686989/16777216:ℚ) (8098592962135,8098592962150) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (16770291/16777216:ℚ) (9993458664309,9993458664313) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (1041651/16777216:ℚ) (122167016854,122167016860) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (3138803/16777216:ℚ) (701806354668,701806354684) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw50,pw176,![pw222,pw223,pw224,pw225]⟩

private def shift_111001000 : Fin 3 → ℚ := ![(475319/524288:ℚ), (13293985/16777216:ℚ), (-24777/32768:ℚ)]

private def mixed_111001000 : ℚ := (-1807/131072:ℚ)

private def form_111001000 : CornerBilinear := cornerBilinearOf 1 shift_111001000 mixed_111001000

private theorem check_111001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111001000) (cross:=mixed_111001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111001000) (ps:=profiles) box_111001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt39 pt44 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw105,pw141,pw156,pw13] (by decide +kernel) (gx:=gap21Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_111001001 : RayRectangle := box_11100100.half true true

private def pw226 := cornerPower qLo qHi (4138249/4194304:ℚ) (9789006369179,9789006369183) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (4250359/4194304:ℚ) (10212649628478,10212649628482) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (318199/4194304:ℚ) (167843166212,167843166220) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw50,pw0,![pw226,pw227,pw228,pw228]⟩

private def shift_111001001 : Fin 3 → ℚ := ![(812489/262144:ℚ), (2831489/4194304:ℚ), (-1304581/2097152:ℚ)]

private def mixed_111001001 : ℚ := (-330281/131072:ℚ)

private def form_111001001 : CornerBilinear := cornerBilinearOf 1 shift_111001001 mixed_111001001

private theorem check_111001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111001001) (cross:=mixed_111001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111001001) (ps:=profiles) box_111001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt40 pt48 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw78,pw141,pw170,pw221] (by decide +kernel) (gx:=gap21Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_11100100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11100100 :=
  adaptiveCornerCheck_split box_11100100 true check_111001000 check_111001001

private def box_11100101 : RayRectangle := box_1110010.half false true

private def pw229 := cornerPower qLo qHi (4174073/4194304:ℚ) (9923658110331,9923658110335) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (4214535/4194304:ℚ) (10076557595753,10076557595757) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (544519/4194304:ℚ) (393276472194,393276472206) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw39,pw0,![pw229,pw230,pw231,pw231]⟩

private def shift_11100101 : Fin 3 → ℚ := ![(31111/131072:ℚ), (3534429/4194304:ℚ), (-3350671/4194304:ℚ)]

private def mixed_11100101 : ℚ := (64137/131072:ℚ)

private def form_11100101 : CornerBilinear := cornerBilinearOf 1 shift_11100101 mixed_11100101

private theorem check_11100101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11100101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11100101) (cross:=mixed_11100101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11100101) (ps:=profiles) box_11100101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt49 pt45 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw78,pw141,pw157,pw51] (by decide +kernel) (gx:=gap22Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_1110010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110010 :=
  adaptiveCornerCheck_split box_1110010 false check_11100100 check_11100101

private def box_1110011 : RayRectangle := box_111001.half false true

private def box_11100110 : RayRectangle := box_1110011.half true false

private def pw232 := cornerPower qLo qHi (14884247/16777216:ℚ) (8271666214411,8271666214425) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (16573033/16777216:ℚ) (9807793800067,9807793800071) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (1892969/16777216:ℚ) (314866856819,314866856829) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (3990121/16777216:ℚ) (1026609476445,1026609476463) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw39,pw176,![pw232,pw233,pw234,pw235]⟩

private def pw236 := cornerPower qLo qHi (7464461/8388608:ℚ) (8311051193484,8311051193497) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (8264179/8388608:ℚ) (9765923100944,9765923100949) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (1972723/8388608:ℚ) (1008451142349,1008451142368) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (3021299/8388608:ℚ) (1981870002999,1981870003023) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw26,pw176,![pw236,pw237,pw238,pw239]⟩

private def shift_11100110 : Fin 3 → ℚ := ![(-2919515/1048576:ℚ), (20595263/16777216:ℚ), (-2688161/2097152:ℚ)]

private def mixed_11100110 : ℚ := (70061/16384:ℚ)

private def form_11100110 : CornerBilinear := cornerBilinearOf 1 shift_11100110 mixed_11100110

private theorem check_11100110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11100110) (cross:=mixed_11100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11100110) (ps:=profiles) box_11100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt45 pt51 pt47 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw105,pw78,pw68,pw59] (by decide +kernel) (gx:=gap6Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_11100111 : RayRectangle := box_1110011.half true true

private def pw240 := cornerPower qLo qHi (33429453/33554432:ℚ) (9941029810275,9941029810278) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (33679411/33554432:ℚ) (10059098813606,10059098813609) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (8513587/33554432:ℚ) (1137462779973,1137462779992) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw26,pw0,![pw240,pw241,pw242,pw242]⟩

private def shift_11100111 : Fin 3 → ℚ := ![(1640435/2097152:ℚ), (12834069/16777216:ℚ), (-1579419/2097152:ℚ)]

private def mixed_11100111 : ℚ := (52481/262144:ℚ)

private def form_11100111 : CornerBilinear := cornerBilinearOf 1 shift_11100111 mixed_11100111

private theorem check_11100111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11100111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11100111) (cross:=mixed_11100111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11100111) (ps:=profiles) box_11100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt51 pt50 pt52 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw78,pw141,pw93,pw51] (by decide +kernel) (gx:=gap6Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_1110011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110011 :=
  adaptiveCornerCheck_split box_1110011 true check_11100110 check_11100111

private theorem check_111001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111001 :=
  adaptiveCornerCheck_split box_111001 false check_1110010 check_1110011

private theorem check_11100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11100 :=
  adaptiveCornerCheck_split box_11100 true check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half false true

private def box_111010 : RayRectangle := box_11101.half true false

private def pw243 := cornerPower qLo qHi (29127061/33554432:ℚ) (7990959707180,7990959707195) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (29593195/33554432:ℚ) (8194596224020,8194596224034) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (12815979/33554432:ℚ) (2175147332577,2175147332602) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (21204587/33554432:ℚ) (4831535311600,4831535311627) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw12,pw118,![pw243,pw244,pw245,pw246]⟩

private def shift_111010 : Fin 3 → ℚ := ![(98065/524288:ℚ), (7815697/16777216:ℚ), (-659579/2097152:ℚ)]

private def mixed_111010 : ℚ := (266201/524288:ℚ)

private def form_111010 : CornerBilinear := cornerBilinearOf 1 shift_111010 mixed_111010

private theorem check_111010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111010) (cross:=mixed_111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111010) (ps:=profiles) box_111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt47 pt21 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw52,pw60,pw79,pw109] (by decide +kernel) (gx:=gap7Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_111011 : RayRectangle := box_11101.half true true

private def box_1110110 : RayRectangle := box_111011.half true false

private def pw247 := cornerPower qLo qHi (1957851/2097152:ℚ) (8967852132243,8967852132252) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (1974309/2097152:ℚ) (9087628208095,9087628208104) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (925733/2097152:ℚ) (2735960471870,2735960471897) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (1187877/2097152:ℚ) (4061988006926,4061988006954) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw12,pw176,![pw247,pw248,pw249,pw250]⟩

private def shift_1110110 : Fin 3 → ℚ := ![(156445/2097152:ℚ), (8604313/16777216:ℚ), (-791015/2097152:ℚ)]

private def mixed_1110110 : ℚ := (172403/262144:ℚ)

private def form_1110110 : CornerBilinear := cornerBilinearOf 1 shift_1110110 mixed_1110110

private theorem check_1110110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110110) (cross:=mixed_1110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110110) (ps:=profiles) box_1110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt52 pt54 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw60,pw78,pw70,pw61] (by decide +kernel) (gx:=gap7Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_1110111 : RayRectangle := box_111011.half true true

private def box_11101110 : RayRectangle := box_1110111.half false false

private def pw251 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (3833997/4194304:ℚ) (8673084295175,8673084295187) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (4030323/4194304:ℚ) (9387465796146,9387465796153) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (1408883/4194304:ℚ) (1774469667525,1774469667549) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (1933171/4194304:ℚ) (2929780242767,2929780242794) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw251,pw176,![pw252,pw253,pw254,pw255]⟩

private def pw256 := cornerPower qLo qHi (33826585/33554432:ℚ) (10128857622123,10128857622126) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (33282279/33554432:ℚ) (9871752300697,9871752300701) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (12310759/33554432:ℚ) (2040817671424,2040817671449) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw251,pw0,![pw256,pw257,pw258,pw258]⟩

private def gap23Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw68.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw68 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11101110 : Fin 3 → ℚ := ![(-408995/524288:ℚ), (19386899/16777216:ℚ), (-2308457/2097152:ℚ)]

private def mixed_11101110 : ℚ := (52125/32768:ℚ)

private def form_11101110 : CornerBilinear := cornerBilinearOf 1 shift_11101110 mixed_11101110

private theorem check_11101110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101110) (cross:=mixed_11101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101110) (ps:=profiles) box_11101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt52 pt53 pt56 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw141,pw141,pw51,pw70] (by decide +kernel) (gx:=gap23Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_11101111 : RayRectangle := box_1110111.half false true

private def pw259 := cornerPower qLo qHi (33871649/33554432:ℚ) (10150253011645,10150253011649) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (33237215/33554432:ℚ) (9850575621001,9850575621005) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (16459999/33554432:ℚ) (3233994382641,3233994382668) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw12,pw0,![pw259,pw260,pw261,pw261]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw51.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw51 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11101111 : Fin 3 → ℚ := ![(-352065/262144:ℚ), (22928519/16777216:ℚ), (-2883185/2097152:ℚ)]

private def mixed_11101111 : ℚ := (9509/4096:ℚ)

private def form_11101111 : CornerBilinear := cornerBilinearOf 1 shift_11101111 mixed_11101111

private theorem check_11101111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101111) (cross:=mixed_11101111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101111) (ps:=profiles) box_11101111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt56 pt57 pt55 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw141,pw78,pw38,pw22] (by decide +kernel) (gx:=gap24Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_1110111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110111 :=
  adaptiveCornerCheck_split box_1110111 false check_11101110 check_11101111

private theorem check_111011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111011 :=
  adaptiveCornerCheck_split box_111011 true check_1110110 check_1110111

private theorem check_11101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101 :=
  adaptiveCornerCheck_split box_11101 true check_111010 check_111011

private theorem check_1110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110 :=
  adaptiveCornerCheck_split box_1110 false check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def box_11110 : RayRectangle := box_1111.half true false

private def pw262 := cornerPower qLo qHi (4076505/4194304:ℚ) (9558526805105,9558526805111) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (3263527/4194304:ℚ) (6718655382674,6718655382695) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (4312103/4194304:ℚ) (10448786727211,10448786727217) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw0,pw118,![pw262,pw263,pw263,pw264]⟩

private def shift_11110 : Fin 3 → ℚ := ![(4774827/8388608:ℚ), (2304955/8388608:ℚ), (-37161/524288:ℚ)]

private def mixed_11110 : ℚ := (21467/1048576:ℚ)

private def form_11110 : CornerBilinear := cornerBilinearOf 1 shift_11110 mixed_11110

private theorem check_11110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11110) (cross:=mixed_11110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11110) (ps:=profiles) box_11110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt54 pt22 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw78,pw105,pw109,pw41] (by decide +kernel) (gx:=gap12Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_11111 : RayRectangle := box_1111.half true true

private def box_111110 : RayRectangle := box_11111.half false false

private def pw265 := cornerPower qLo qHi (30964077/33554432:ℚ) (8804361786851,8804361786861) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (27756179/33554432:ℚ) (7403116837358,7403116837376) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (19367571/33554432:ℚ) (4185135228978,4185135229006) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw118,pw118,![pw265,pw266,pw267,pw266]⟩

private def pw268 := cornerPower qLo qHi (8832519/8388608:ℚ) (10851623768156,10851623768165) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (7944697/8388608:ℚ) (9174343041455,9174343041463) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (5847545/8388608:ℚ) (5644305309838,5644305309863) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw118,pw0,![pw268,pw269,pw270,pw270]⟩

private def shift_111110 : Fin 3 → ℚ := ![(1221521/4194304:ℚ), (7829485/16777216:ℚ), (-653731/2097152:ℚ)]

private def mixed_111110 : ℚ := (378589/1048576:ℚ)

private def form_111110 : CornerBilinear := cornerBilinearOf 1 shift_111110 mixed_111110

private theorem check_111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111110) (cross:=mixed_111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111110) (ps:=profiles) box_111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt54 pt58 pt60 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw78,pw23,pw14] (by decide +kernel) (gx:=gap13Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_111111 : RayRectangle := box_11111.half false true

private def pw271 := cornerPower qLo qHi (36988209/33554432:ℚ) (11669847216345,11669847216360) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (30120655/33554432:ℚ) (8427296470972,8427296470985) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw271,pw272,pw272,pw272]⟩

private def shift_111111 : Fin 3 → ℚ := ![(2576851/4194304:ℚ), (3763495/16777216:ℚ), (-141185/4194304:ℚ)]

private def mixed_111111 : ℚ := (-5085/524288:ℚ)

private def form_111111 : CornerBilinear := cornerBilinearOf 1 shift_111111 mixed_111111

private theorem check_111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111111) (cross:=mixed_111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111111) (ps:=profiles) box_111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt60 pt61 pt59 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw192,pw24,pw105,pw141] (by decide +kernel) (gx:=gap14Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_11111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11111 :=
  adaptiveCornerCheck_split box_11111 false check_111110 check_111111

private theorem check_1111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1111 :=
  adaptiveCornerCheck_split box_1111 true check_11110 check_11111

private theorem check_111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111 :=
  adaptiveCornerCheck_split box_111 false check_1110 check_1111

private theorem check_11 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11 :=
  adaptiveCornerCheck_split box_11 false check_110 check_111

private theorem check_1 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_split box_1 true check_10 check_11

private theorem check_root : AdaptiveCornerCheck 1 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root true check_0 check_1

def weights : Fin 8 → Fin 4 → ℚ := ![![(11/25:ℚ), (151/400:ℚ), (61/400:ℚ), (3/100:ℚ)], ![(11/25:ℚ), (159/400:ℚ), (61/400:ℚ), (1/100:ℚ)], ![(11/25:ℚ), (327/800:ℚ), (97/800:ℚ), (3/100:ℚ)], ![(11/25:ℚ), (327/800:ℚ), (113/800:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (139/400:ℚ), (61/400:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (147/400:ℚ), (61/400:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (327/800:ℚ), (73/800:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (327/800:ℚ), (89/800:ℚ), (1/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(181085967/1000000000:ℚ), (78431407/200000000:ℚ), (213378499/500000000:ℚ)], ![(40369399/250000000:ℚ), (199966463/500000000:ℚ), (219294739/500000000:ℚ)], ![(149641923/1000000000:ℚ), (416700039/1000000000:ℚ), (216829019/500000000:ℚ)], ![(74982309/500000000:ℚ), (205574813/500000000:ℚ), (109721439/250000000:ℚ)], ![(36193707/200000000:ℚ), (368002479/1000000000:ℚ), (225514493/500000000:ℚ)], ![(40357443/250000000:ℚ), (372811991/1000000000:ℚ), (465758237/1000000000:ℚ)], ![(235301/1953125:ℚ), (211983477/500000000:ℚ), (227779467/500000000:ℚ)], ![(235301/1953125:ℚ), (412297319/1000000000:ℚ), (467228569/1000000000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 8, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 1 x y) h := by
  have hX : box_root.horizontal.Contains x := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hx
  have hY : box_root.vertical.Contains y := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hy
  obtain ⟨h,H⟩ := check_root x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaSeamThinStrip1000Chart1
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    (let z : Fin 3 → ℝ := ![x, 1, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 10 → Fin 4 → ℚ := ![![(47/100:ℚ), (321/800:ℚ), (79/800:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (321/800:ℚ), (19/160:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (167/400:ℚ), (33/400:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (671/1600:ℚ), (33/400:ℚ), (9/320:ℚ)], ![(47/100:ℚ), (671/1600:ℚ), (161/1600:ℚ), (1/100:ℚ)], ![(389/800:ℚ), (321/800:ℚ), (33/400:ℚ), (3/100:ℚ)], ![(781/1600:ℚ), (671/1600:ℚ), (33/400:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (321/800:ℚ), (33/400:ℚ), (21/800:ℚ)], ![(49/100:ℚ), (321/800:ℚ), (79/800:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (167/400:ℚ), (33/400:ℚ), (1/100:ℚ)]]
      let A : Fin 10 → Fin 3 → ℚ := ![![(3175287/25000000:ℚ), (422966803/1000000000:ℚ), (450021717/1000000000:ℚ)], ![(127877991/1000000000:ℚ), (403133553/1000000000:ℚ), (58623557/125000000:ℚ)], ![(22180207/200000000:ℚ), (109083047/250000000:ℚ), (452766777/1000000000:ℚ)], ![(109143043/1000000000:ℚ), (109196929/250000000:ℚ), (454069241/1000000000:ℚ)], ![(109927381/1000000000:ℚ), (421358783/1000000000:ℚ), (117178459/250000000:ℚ)], ![(6934579/62500000:ℚ), (85639579/200000000:ℚ), (460848841/1000000000:ℚ)], ![(92050901/1000000000:ℚ), (42550079/100000000:ℚ), (482448309/1000000000:ℚ)], ![(53717079/500000000:ℚ), (425004009/1000000000:ℚ), (467561833/1000000000:ℚ)], ![(10817041/100000000:ℚ), (408008231/1000000000:ℚ), (483821359/1000000000:ℚ)], ![(23003049/250000000:ℚ), (423385413/1000000000:ℚ), (484602391/1000000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 10,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) ∧
    (let z : Fin 3 → ℝ := ![x, 1, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(11/25:ℚ), (151/400:ℚ), (61/400:ℚ), (3/100:ℚ)], ![(11/25:ℚ), (159/400:ℚ), (61/400:ℚ), (1/100:ℚ)], ![(11/25:ℚ), (327/800:ℚ), (97/800:ℚ), (3/100:ℚ)], ![(11/25:ℚ), (327/800:ℚ), (113/800:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (139/400:ℚ), (61/400:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (147/400:ℚ), (61/400:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (327/800:ℚ), (73/800:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (327/800:ℚ), (89/800:ℚ), (1/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(181085967/1000000000:ℚ), (78431407/200000000:ℚ), (213378499/500000000:ℚ)], ![(40369399/250000000:ℚ), (199966463/500000000:ℚ), (219294739/500000000:ℚ)], ![(149641923/1000000000:ℚ), (416700039/1000000000:ℚ), (216829019/500000000:ℚ)], ![(74982309/500000000:ℚ), (205574813/500000000:ℚ), (109721439/250000000:ℚ)], ![(36193707/200000000:ℚ), (368002479/1000000000:ℚ), (225514493/500000000:ℚ)], ![(40357443/250000000:ℚ), (372811991/1000000000:ℚ), (465758237/1000000000:ℚ)], ![(235301/1953125:ℚ), (211983477/500000000:ℚ), (227779467/500000000:ℚ)], ![(235301/1953125:ℚ), (412297319/1000000000:ℚ), (467228569/1000000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) := by
  intro x y hx hy
  constructor
  · obtain ⟨h,H⟩ := HlawkaSeamThinStrip111110Chart1.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj
  · obtain ⟨h,H⟩ := HlawkaSeamThinStrip1000Chart1.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj


#print axioms solution

