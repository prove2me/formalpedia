-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_budget_thin_weight_interior_strip_ray95_group_23
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T02:53:49.640306+00:00
-- url     : https://prove2.me/submissions/d5af1135-962c-4c76-9d39-c290c6aae9fb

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

namespace HlawkaSeamThinStrip111010Chart1

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(47/100:ℚ), (731/1600:ℚ), (69/1600:ℚ), (3/100:ℚ)],![(36513321/500000000:ℚ), (230244219/500000000:ℚ), (11662123/25000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (47/100:ℚ), (3/100:ℚ), (3/100:ℚ)],![(2396527/40000000:ℚ), (468791451/1000000000:ℚ), (235647687/500000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (47/100:ℚ), (69/1600:ℚ), (27/1600:ℚ)],![(14979571/250000000:ℚ), (468340697/1000000000:ℚ), (471741019/1000000000:ℚ)]⟩,
  ⟨![(303/640:ℚ), (303/640:ℚ), (69/1600:ℚ), (1/100:ℚ)],![(53057907/1000000000:ℚ), (117912803/250000000:ℚ), (475290881/1000000000:ℚ)]⟩,
  ⟨![(773/1600:ℚ), (71/160:ℚ), (69/1600:ℚ), (3/100:ℚ)],![(18271309/250000000:ℚ), (57558113/125000000:ℚ), (23322493/50000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (71/160:ℚ), (29/800:ℚ), (3/100:ℚ)],![(33076793/500000000:ℚ), (116590201/250000000:ℚ), (46748561/100000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (71/160:ℚ), (69/1600:ℚ), (37/1600:ℚ)],![(13230907/200000000:ℚ), (461680859/1000000000:ℚ), (236082303/500000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (9/20:ℚ), (3/100:ℚ), (3/100:ℚ)],![(29972379/500000000:ℚ), (234841369/500000000:ℚ), (58796563/125000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (731/1600:ℚ), (69/1600:ℚ), (1/100:ℚ)],![(26527117/500000000:ℚ), (18591521/40000000:ℚ), (482157741/1000000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (49/100:ℚ), (1/100:ℚ), (1/100:ℚ)],![(19989949/1000000000:ℚ), (489867571/1000000000:ℚ), (6126781/12500000:ℚ)]⟩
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

private def pw1 := cornerPower qLo qHi (333731/33554432:ℚ) (6704170334,6704170337) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (66775133/33554432:ℚ) (29763884590820,29763884591041) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw2,pw1]⟩

private def pw3 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (13156005/33554432:ℚ) (2267322288659,2267322288684) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (20398427/33554432:ℚ) (4543654111498,4543654111525) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (46710437/33554432:ℚ) (16892818429650,16892818429712) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (87871/16777216:ℚ) (2426049861,2426049864) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (33466561/16777216:ℚ) (29875576322498,29875576322721) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw7,pw7,pw7,pw8]⟩

private def pw9 := cornerPower qLo qHi (4535179/8388608:ℚ) (3772799277645,3772799277672) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (3853429/8388608:ℚ) (2914286502195,2914286502222) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (12242037/8388608:ℚ) (18205115858317,18205115858393) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw9,pw10,pw10,pw11]⟩

private def gap0Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw12 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def gap1Cap : ℚ := 4*(pw12.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw12 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw13 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def pw14 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def pw15 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (by decide +kernel)

private def shift_0 : Fin 3 → ℚ := ![(28569721/33554432:ℚ), (2257711/33554432:ℚ), (1049861/16777216:ℚ)]

private def mixed_0 : ℚ := (-2237619/16777216:ℚ)

private def form_0 : CornerBilinear := cornerBilinearOf 1 shift_0 mixed_0

private theorem check_0 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0) (cross:=mixed_0)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0) (ps:=profiles) box_0 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw13,pw14,pw15,pw15] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_1 : RayRectangle := box_root.half true true

private def box_10 : RayRectangle := box_1.half true false

private def box_100 : RayRectangle := box_10.half false false

private def pw16 := cornerPower qLo qHi (21701163/33554432:ℚ) (5012092626987,5012092627013) (by decide +kernel)

private def pw17 := cornerPower qLo qHi (28630485/33554432:ℚ) (7776111939702,7776111939718) (by decide +kernel)

private def pw18 := cornerPower qLo qHi (38478379/33554432:ℚ) (12423751873698,12423751873719) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw12,![pw16,pw17,pw18,pw16]⟩

private def pw19 := cornerPower qLo qHi (4006169/8388608:ℚ) (3099484226380,3099484226408) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (4382439/8388608:ℚ) (3573400973161,3573400973188) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw19,pw20,pw19,pw20]⟩

private def pw21 := cornerPower qLo qHi (12169857/16777216:ℚ) (6011760516084,6011760516108) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (12995967/16777216:ℚ) (6671289002820,6671289002841) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (3781249/16777216:ℚ) (942746968188,942746968206) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (4607359/16777216:ℚ) (1289470813454,1289470813475) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw3,pw12,![pw21,pw22,pw23,pw24]⟩

private def pw25 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def gap2Cap : ℚ := 4*(pw25.cert.values.hi)

private theorem gap2 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_uniform pw25 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw26 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def pw27 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw28 := cornerPower (2-qHi) (2-qLo) (32/45:ℚ) (8680575036273,8680575036307) (by decide +kernel)

private def pw29 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def shift_100 : Fin 3 → ℚ := ![(13908545/16777216:ℚ), (188135/4194304:ℚ), (36785/4194304:ℚ)]

private def mixed_100 : ℚ := (28765/1048576:ℚ)

private def form_100 : CornerBilinear := cornerBilinearOf 1 shift_100 mixed_100

private theorem check_100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100) (cross:=mixed_100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100) (ps:=profiles) box_100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw26,pw27,pw28,pw29] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_101 : RayRectangle := box_10.half false true

private def pw30 := cornerPower qLo qHi (13241431/16777216:ℚ) (6872103161670,6872103161690) (by decide +kernel)

private def pw31 := cornerPower qLo qHi (11924393/16777216:ℚ) (5820710916384,5820710916408) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (20313001/16777216:ℚ) (13540596073967,13540596073997) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw0,pw12,![pw30,pw31,pw31,pw32]⟩

private def gap3Cap : ℚ := 4*(pw12.cert.values.hi)

private theorem gap3 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_uniform pw12 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw33 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def pw34 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def pw35 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def pw36 := cornerPower (2-qHi) (2-qLo) (32/47:ℚ) (8525313722457,8525313722495) (by decide +kernel)

private def shift_101 : Fin 3 → ℚ := ![(1832647/2097152:ℚ), (188135/4194304:ℚ), (36785/4194304:ℚ)]

private def mixed_101 : ℚ := (-6777/2097152:ℚ)

private def form_101 : CornerBilinear := cornerBilinearOf 1 shift_101 mixed_101

private theorem check_101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101) (cross:=mixed_101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101) (ps:=profiles) box_101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt6 pt3 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw33,pw34,pw35,pw36] (by decide +kernel) (gx:=gap3Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private theorem check_10 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10 :=
  adaptiveCornerCheck_split box_10 false check_100 check_101

private def box_11 : RayRectangle := box_1.half true true

private def box_110 : RayRectangle := box_11.half false false

private def box_1100 : RayRectangle := box_110.half false false

private def box_11000 : RayRectangle := box_1100.half true false

private def pw37 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (6585925/8388608:ℚ) (6814955834088,6814955834109) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (8094139/8388608:ℚ) (9449364097848,9449364097854) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (8683077/8388608:ℚ) (10562061332827,10562061332833) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw0,pw37,![pw38,pw39,pw40,pw38]⟩

private def pw41 := cornerPower qLo qHi (21703019/33554432:ℚ) (5012772055715,5012772055742) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (28628629/33554432:ℚ) (7775312984318,7775312984334) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (4925803/33554432:ℚ) (477852404427,477852404440) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw12,pw12,![pw41,pw42,pw41,pw43]⟩

private def pw44 := cornerPower qLo qHi (13651373/16777216:ℚ) (7212350280164,7212350280183) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (15708755/16777216:ℚ) (9009583947767,9009583947777) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (9457069/16777216:ℚ) (4030903904851,4030903904878) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (5262765/16777216:ℚ) (1592069420592,1592069420615) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw12,pw37,![pw44,pw45,pw46,pw47]⟩

private def pw48 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap4Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw48.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw48 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw49 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def gap5Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw48.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw48 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw50 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def pw51 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw52 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private def shift_11000 : Fin 3 → ℚ := ![(2575283/2097152:ℚ), (8186175/16777216:ℚ), (-2362613/4194304:ℚ)]

private def mixed_11000 : ℚ := (-478595/1048576:ℚ)

private def form_11000 : CornerBilinear := cornerBilinearOf 1 shift_11000 mixed_11000

private theorem check_11000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000) (cross:=mixed_11000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000) (ps:=profiles) box_11000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt8 pt9 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw50,pw51,pw52,pw33] (by decide +kernel) (gx:=gap4Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_11001 : RayRectangle := box_1100.half true true

private def box_110010 : RayRectangle := box_11001.half true false

private def pw53 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (14579559/16777216:ℚ) (8004903595666,8004903595681) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (16877721/16777216:ℚ) (10095114429842,10095114429846) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (16676711/16777216:ℚ) (9905218293538,9905218293542) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw0,pw53,![pw54,pw55,pw56,pw54]⟩

private def pw57 := cornerPower qLo qHi (3678165/4194304:ℚ) (8121040074996,8121040075011) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (4186155/4194304:ℚ) (9969223694904,9969223694907) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (2105301/4194304:ℚ) (3353885858078,3353885858106) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (1581013/4194304:ℚ) (2130161909061,2130161909086) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw12,pw53,![pw57,pw58,pw59,pw60]⟩

private def pw61 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def gap6Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw26.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw26 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw62 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw63 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def pw64 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def shift_110010 : Fin 3 → ℚ := ![(1636249/4194304:ℚ), (-726549/4194304:ℚ), (333711/1048576:ℚ)]

private def mixed_110010 : ℚ := (173211/262144:ℚ)

private def form_110010 : CornerBilinear := cornerBilinearOf 1 shift_110010 mixed_110010

private theorem check_110010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110010) (cross:=mixed_110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110010) (ps:=profiles) box_110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt11 pt10 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw63,pw64,pw27] (by decide +kernel) (gx:=gap4Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_110011 : RayRectangle := box_11001.half true true

private def pw65 := cornerPower qLo qHi (8101873/8388608:ℚ) (9463678605749,9463678605756) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (8675343/8388608:ℚ) (10547154512249,10547154512256) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw65,pw66,pw65,pw65]⟩

private def pw67 := cornerPower qLo qHi (32794905/33554432:ℚ) (9643615859647,9643615859653) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (34313959/33554432:ℚ) (10361134697643,10361134697649) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (16017689/33554432:ℚ) (3097342546695,3097342546723) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw12,pw0,![pw67,pw68,pw69,pw69]⟩

private def gap7Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw27.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw70 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def shift_110011 : Fin 3 → ℚ := ![(8970883/8388608:ℚ), (5760633/8388608:ℚ), (-348411/524288:ℚ)]

private def mixed_110011 : ℚ := (-121211/1048576:ℚ)

private def form_110011 : CornerBilinear := cornerBilinearOf 1 shift_110011 mixed_110011

private theorem check_110011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110011) (cross:=mixed_110011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110011) (ps:=profiles) box_110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt13 pt12 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw64,pw70,pw51] (by decide +kernel) (gx:=gap4Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private theorem check_11001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11001 :=
  adaptiveCornerCheck_split box_11001 true check_110010 check_110011

private theorem check_1100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1100 :=
  adaptiveCornerCheck_split box_1100 true check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half false true

private def box_11010 : RayRectangle := box_1101.half true false

private def box_110100 : RayRectangle := box_11010.half false false

private def pw71 := cornerPower qLo qHi (22400081/33554432:ℚ) (5270339609775,5270339609801) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (27931567/33554432:ℚ) (7477397367530,7477397367547) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (14011473/33554432:ℚ) (2505402220015,2505402220041) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (2765743/33554432:ℚ) (191425066390,191425066398) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw25,pw12,![pw71,pw72,pw73,pw74]⟩

private def pw75 := cornerPower qLo qHi (27624609/33554432:ℚ) (7347574025623,7347574025641) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (31095647/33554432:ℚ) (8863730097589,8863730097599) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (10847393/33554432:ℚ) (1669919482659,1669919482682) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (2458785/33554432:ℚ) (158862379865,158862379872) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw25,pw37,![pw75,pw76,pw77,pw78]⟩

private def pw79 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap8Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw79.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw79 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw80 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def pw81 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def shift_110100 : Fin 3 → ℚ := ![(686711/1048576:ℚ), (3378731/16777216:ℚ), (-655025/4194304:ℚ)]

private def mixed_110100 : ℚ := (375199/1048576:ℚ)

private def form_110100 : CornerBilinear := cornerBilinearOf 1 shift_110100 mixed_110100

private theorem check_110100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110100) (cross:=mixed_110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110100) (ps:=profiles) box_110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt10 pt15 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw50,pw80,pw29,pw81] (by decide +kernel) (gx:=gap8Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_110101 : RayRectangle := box_11010.half false true

private def pw82 := cornerPower qLo qHi (14160069/16777216:ℚ) (7642938021069,7642938021086) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (15200059/16777216:ℚ) (8551559691107,8551559691119) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (1577157/16777216:ℚ) (235770373520,235770373529) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (2617147/16777216:ℚ) (526146623765,526146623779) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw3,pw37,![pw82,pw83,pw84,pw85]⟩

private def gap9Cap : ℚ := 4*(pw49.cert.values.hi)

private theorem gap9 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_uniform pw49 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw86 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def pw87 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def shift_110101 : Fin 3 → ℚ := ![(-233537/4194304:ℚ), (199175/8388608:ℚ), (26735/524288:ℚ)]

private def mixed_110101 : ℚ := (155513/131072:ℚ)

private def form_110101 : CornerBilinear := cornerBilinearOf 1 shift_110101 mixed_110101

private theorem check_110101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110101) (cross:=mixed_110101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110101) (ps:=profiles) box_110101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt16 pt6 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw27,pw80,pw86,pw87] (by decide +kernel) (gx:=gap9Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private theorem check_11010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11010 :=
  adaptiveCornerCheck_split box_11010 false check_110100 check_110101

private def box_11011 : RayRectangle := box_1101.half true true

private def box_110110 : RayRectangle := box_11011.half false false

private def box_1101100 : RayRectangle := box_110110.half true false

private def pw88 := cornerPower qLo qHi (30079653/33554432:ℚ) (8409121450216,8409121450228) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (32834907/33554432:ℚ) (9662266300695,9662266300700) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (9108133/33554432:ℚ) (1265911076534,1265911076554) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (4913829/33554432:ℚ) (476012624011,476012624024) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw25,pw53,![pw88,pw89,pw90,pw91]⟩

private def pw92 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def pw93 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def shift_1101100 : Fin 3 → ℚ := ![(5867261/4194304:ℚ), (1388957/4194304:ℚ), (-345181/1048576:ℚ)]

private def mixed_1101100 : ℚ := (-166235/262144:ℚ)

private def form_1101100 : CornerBilinear := cornerBilinearOf 1 shift_1101100 mixed_1101100

private theorem check_1101100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1101100) (cross:=mixed_1101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1101100) (ps:=profiles) box_1101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt12 pt16 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw70,pw92,pw93] (by decide +kernel) (gx:=gap8Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_1101101 : RayRectangle := box_110110.half true true

private def pw94 := cornerPower qLo qHi (8263149/8388608:ℚ) (9763994004373,9763994004377) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (8514067/8388608:ℚ) (10238079837380,10238079837385) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (1971693/8388608:ℚ) (1007616734004,1007616734022) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw25,pw0,![pw94,pw95,pw96,pw96]⟩

private def pw97 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def shift_1101101 : Fin 3 → ℚ := ![(763477/4194304:ℚ), (4077337/16777216:ℚ), (-479149/2097152:ℚ)]

private def mixed_1101101 : ℚ := (198321/262144:ℚ)

private def form_1101101 : CornerBilinear := cornerBilinearOf 1 shift_1101101 mixed_1101101

private theorem check_1101101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1101101) (cross:=mixed_1101101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1101101) (ps:=profiles) box_1101101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt14 pt18 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw63,pw97,pw48] (by decide +kernel) (gx:=gap8Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private theorem check_110110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110110 :=
  adaptiveCornerCheck_split box_110110 true check_1101100 check_1101101

private def box_110111 : RayRectangle := box_11011.half false true

private def box_1101110 : RayRectangle := box_110111.half false false

private def box_11011100 : RayRectangle := box_1101110.half true false

private def pw98 := cornerPower qLo qHi (27624797/33554432:ℚ) (7347653280416,7347653280434) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (31095459/33554432:ℚ) (8863645161356,8863645161366) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (6653277/33554432:ℚ) (769527611007,769527611023) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (1735331/33554432:ℚ) (91444090533,91444090538) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw49,pw37,![pw98,pw99,pw100,pw101]⟩

private def pw102 := cornerPower qLo qHi (15253693/16777216:ℚ) (8599434493363,8599434493375) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (16203587/16777216:ℚ) (9463531422148,9463531422154) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (2670781/16777216:ℚ) (543338604569,543338604583) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (573629/16777216:ℚ) (47457432018,47457432023) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw49,pw53,![pw102,pw103,pw104,pw105]⟩

private def pw106 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap10Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw106.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw106 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw107 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def shift_11011100 : Fin 3 → ℚ := ![(2331117/1048576:ℚ), (9013035/16777216:ℚ), (-606491/1048576:ℚ)]

private def mixed_11011100 : ℚ := (-427545/262144:ℚ)

private def form_11011100 : CornerBilinear := cornerBilinearOf 1 shift_11011100 mixed_11011100

private theorem check_11011100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11011100) (cross:=mixed_11011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11011100) (ps:=profiles) box_11011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt18 pt20 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw70,pw81,pw107] (by decide +kernel) (gx:=gap10Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_11011101 : RayRectangle := box_1101110.half true true

private def box_110111010 : RayRectangle := box_11011101.half true false

private def pw108 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (3912157/4194304:ℚ) (8954987451601,8954987451611) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (4214307/4194304:ℚ) (10075693604207,10075693604210) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (1028573/4194304:ℚ) (1077704277871,1077704277890) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (766429/4194304:ℚ) (676082571253,676082571268) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw25,pw108,![pw109,pw110,pw111,pw112]⟩

private def pw113 := cornerPower qLo qHi (31603645/33554432:ℚ) (9094332307093,9094332307102) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (33408067/33554432:ℚ) (9930951925608,9930951925612) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (4340669/33554432:ℚ) (391063290281,391063290292) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (2243517/33554432:ℚ) (137389492651,137389492658) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw49,pw108,![pw113,pw114,pw115,pw116]⟩

private def pw117 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def gap11Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (15/16:ℚ) pw27.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw118 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def shift_110111010 : Fin 3 → ℚ := ![(-29397/2097152:ℚ), (-509093/16777216:ℚ), (73661/1048576:ℚ)]

private def mixed_110111010 : ℚ := (237/256:ℚ)

private def form_110111010 : CornerBilinear := cornerBilinearOf 1 shift_110111010 mixed_110111010

private theorem check_110111010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110111010) (cross:=mixed_110111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110111010) (ps:=profiles) box_110111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt22 pt21 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw51,pw63,pw87,pw118] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_110111011 : RayRectangle := box_11011101.half true true

private def pw119 := cornerPower qLo qHi (33223841/33554432:ℚ) (9844294080331,9844294080335) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (33885023/33554432:ℚ) (10156605896540,10156605896544) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (3863713/33554432:ℚ) (325180373725,325180373735) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw49,pw0,![pw119,pw120,pw121,pw121]⟩

private def gap12Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (1:ℚ) pw80.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((1:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw80 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110111011 : Fin 3 → ℚ := ![(-236397/2097152:ℚ), (3571481/8388608:ℚ), (-109119/262144:ℚ)]

private def mixed_110111011 : ℚ := (16893/16384:ℚ)

private def form_110111011 : CornerBilinear := cornerBilinearOf 1 shift_110111011 mixed_110111011

private theorem check_110111011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110111011) (cross:=mixed_110111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110111011) (ps:=profiles) box_110111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt19 pt23 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw63,pw79,pw79] (by decide +kernel) (gx:=gap10Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private theorem check_11011101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11011101 :=
  adaptiveCornerCheck_split box_11011101 true check_110111010 check_110111011

private theorem check_1101110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101110 :=
  adaptiveCornerCheck_split box_1101110 true check_11011100 check_11011101

private def box_1101111 : RayRectangle := box_110111.half false true

private def box_11011110 : RayRectangle := box_1101111.half true false

private def pw122 := cornerPower qLo qHi (30723411/33554432:ℚ) (8696147648667,8696147648678) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (32191149/33554432:ℚ) (9363741489008,9363741489015) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (1363283/33554432:ℚ) (62381732173,62381732178) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (2831021/33554432:ℚ) (198635326176,198635326184) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw3,pw53,![pw122,pw123,pw124,pw125]⟩

private def gap13Cap : ℚ := 4*(pw61.cert.values.hi)

private theorem gap13 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_uniform pw61 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw126 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def shift_11011110 : Fin 3 → ℚ := ![(-1474085/2097152:ℚ), (719179/4194304:ℚ), (-306121/2097152:ℚ)]

private def mixed_11011110 : ℚ := (119829/65536:ℚ)

private def form_11011110 : CornerBilinear := cornerBilinearOf 1 shift_11011110 mixed_11011110

private theorem check_11011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11011110) (cross:=mixed_11011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11011110) (ps:=profiles) box_11011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt21 pt17 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw51,pw126,pw107] (by decide +kernel) (gx:=gap13Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_11011111 : RayRectangle := box_1101111.half true true

private def box_110111110 : RayRectangle := box_11011111.half false false

private def box_1101111100 : RayRectangle := box_110111110.half true false

private def pw127 := cornerPower qLo qHi (7647583/8388608:ℚ) (8636521725966,8636521725978) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (8081057/8388608:ℚ) (9425169429775,9425169429781) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (831839/8388608:ℚ) (256596896811,256596896820) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (216737/8388608:ℚ) (30441422606,30441422610) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw61,pw53,![pw127,pw128,pw129,pw130]⟩

private def pw131 := cornerPower qLo qHi (15945251/16777216:ℚ) (9225512441504,9225512441512) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (16560605/16777216:ℚ) (9796139282693,9796139282697) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (1265187/16777216:ℚ) (166255603915,166255603923) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (216611/16777216:ℚ) (10137792704,10137792707) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw61,pw108,![pw131,pw132,pw133,pw134]⟩

private def pw135 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap14Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw135.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw135 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw136 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def shift_1101111100 : Fin 3 → ℚ := ![(119387/32768:ℚ), (447567/1048576:ℚ), (-455505/1048576:ℚ)]

private def mixed_1101111100 : ℚ := (-203911/65536:ℚ)

private def form_1101111100 : CornerBilinear := cornerBilinearOf 1 shift_1101111100 mixed_1101111100

private theorem check_1101111100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1101111100) (cross:=mixed_1101111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1101111100) (ps:=profiles) box_1101111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt23 pt26 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw51,pw70,pw118,pw136] (by decide +kernel) (gx:=gap14Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_1101111101 : RayRectangle := box_110111110.half true true

private def pw137 := cornerPower qLo qHi (16668751/16777216:ℚ) (9897725822554,9897725822558) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (16885681/16777216:ℚ) (10102661691405,10102661691409) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (940111/16777216:ℚ) (103837643738,103837643744) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw61,pw0,![pw137,pw138,pw139,pw139]⟩

private def shift_1101111101 : Fin 3 → ℚ := ![(-1836221/1048576:ℚ), (3706917/16777216:ℚ), (-56307/262144:ℚ)]

private def mixed_1101111101 : ℚ := (43299/16384:ℚ)

private def form_1101111101 : CornerBilinear := cornerBilinearOf 1 shift_1101111101 mixed_1101111101

private theorem check_1101111101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1101111101) (cross:=mixed_1101111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1101111101) (ps:=profiles) box_1101111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt24 pt27 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw63,pw107,pw106] (by decide +kernel) (gx:=gap14Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private theorem check_110111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110111110 :=
  adaptiveCornerCheck_split box_110111110 true check_1101111100 check_1101111101

private def box_110111111 : RayRectangle := box_11011111.half false true

private def box_1101111110 : RayRectangle := box_110111111.half true false

private def box_11011111100 : RayRectangle := box_1101111110.half false false

private def pw140 := cornerPower qLo qHi (7650763/8388608:ℚ) (8642214364319,8642214364330) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (8077877/8388608:ℚ) (9419291598483,9419291598490) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (572875/8388608:ℚ) (142075800835,142075800842) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (475701/8388608:ℚ) (105821213517,105821213523) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw117,pw53,![pw140,pw141,pw142,pw143]⟩

private def pw144 := cornerPower qLo qHi (16036755/16777216:ℚ) (9309564036799,9309564036806) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (16469101/16777216:ℚ) (9710487804166,9710487804170) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (832403/16777216:ℚ) (85624232706,85624232712) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (216173/16777216:ℚ) (10105321454,10105321457) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw117,pw108,![pw144,pw145,pw146,pw147]⟩

private def pw148 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def pw149 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap15Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw149.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw149 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11011111100 : Fin 3 → ℚ := ![(180975/32768:ℚ), (570743/1048576:ℚ), (-296085/524288:ℚ)]

private def mixed_11011111100 : ℚ := (-10643/2048:ℚ)

private def form_11011111100 : CornerBilinear := cornerBilinearOf 1 shift_11011111100 mixed_11011111100

private theorem check_11011111100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11011111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11011111100) (cross:=mixed_11011111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11011111100) (ps:=profiles) box_11011111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt27 pt29 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw51,pw70,pw106,pw135] (by decide +kernel) (gx:=gap15Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_11011111101 : RayRectangle := box_1101111110.half false true

private def pw150 := cornerPower qLo qHi (16050401/16777216:ℚ) (9322122753623,9322122753630) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (16455455/16777216:ℚ) (9697738389723,9697738389728) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (321761/16777216:ℚ) (18981205973,18981205977) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (726815/16777216:ℚ) (69060058203,69060058209) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw3,pw108,![pw150,pw151,pw152,pw153]⟩

private def gap16Cap : ℚ := 4*(pw148.cert.values.hi)

private theorem gap16 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_uniform pw148 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_11011111101 : Fin 3 → ℚ := ![(-899009/524288:ℚ), (5337279/16777216:ℚ), (-328815/1048576:ℚ)]

private def mixed_11011111101 : ℚ := (93067/32768:ℚ)

private def form_11011111101 : CornerBilinear := cornerBilinearOf 1 shift_11011111101 mixed_11011111101

private theorem check_11011111101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11011111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11011111101) (cross:=mixed_11011111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11011111101) (ps:=profiles) box_11011111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt30 pt25 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw51,pw70,pw136,pw136] (by decide +kernel) (gx:=gap16Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private theorem check_1101111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101111110 :=
  adaptiveCornerCheck_split box_1101111110 false check_11011111100 check_11011111101

private def box_1101111111 : RayRectangle := box_110111111.half true true

private def box_11011111110 : RayRectangle := box_1101111111.half false false

private def box_110111111100 : RayRectangle := box_11011111110.half true false

private def pw154 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (16224473/16777216:ℚ) (9482872469922,9482872469928) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (16805671/16777216:ℚ) (10026895091056,10026895091059) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (1020121/16777216:ℚ) (118189118091,118189118098) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (495833/16777216:ℚ) (37668902643,37668902647) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw61,pw154,![pw155,pw156,pw157,pw158]⟩

private def pw159 := cornerPower qLo qHi (32639701/33554432:ℚ) (9571379895949,9571379895955) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (33420587/33554432:ℚ) (9936851361010,9936851361014) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (1182421/33554432:ℚ) (49783421370,49783421375) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (133845/33554432:ℚ) (1575581231,1575581234) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw117,pw154,![pw159,pw160,pw161,pw162]⟩

private def gap17Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (31/32:ℚ) pw80.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((31/32:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw80 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110111111100 : Fin 3 → ℚ := ![(286845/262144:ℚ), (869419/8388608:ℚ), (-24825/262144:ℚ)]

private def mixed_110111111100 : ℚ := (-7747/16384:ℚ)

private def form_110111111100 : CornerBilinear := cornerBilinearOf 1 shift_110111111100 mixed_110111111100

private theorem check_110111111100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110111111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110111111100) (cross:=mixed_110111111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110111111100) (ps:=profiles) box_110111111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt32 pt30 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw63,pw136,pw149] (by decide +kernel) (gx:=gap15Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_110111111101 : RayRectangle := box_11011111110.half true true

private def pw163 := cornerPower qLo qHi (33412817/33554432:ℚ) (9933189977708,9933189977712) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (33696047/33554432:ℚ) (10066975167554,10066975167557) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (906961/33554432:ℚ) (32698149676,32698149680) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw117,pw0,![pw163,pw164,pw165,pw165]⟩

private def gap18Cap : ℚ := cornerBlendUpper qHi (31/32:ℚ) (1:ℚ) pw51.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((31/32:ℚ):ℝ) ((1:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw51 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110111111101 : Fin 3 → ℚ := ![(-3245107/524288:ℚ), (1083679/4194304:ℚ), (-33347/131072:ℚ)]

private def mixed_110111111101 : ℚ := (7215/1024:ℚ)

private def form_110111111101 : CornerBilinear := cornerBilinearOf 1 shift_110111111101 mixed_110111111101

private theorem check_110111111101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110111111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110111111101) (cross:=mixed_110111111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110111111101) (ps:=profiles) box_110111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt28 pt33 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw63,pw135,pw135] (by decide +kernel) (gx:=gap15Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private theorem check_11011111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11011111110 :=
  adaptiveCornerCheck_split box_11011111110 true check_110111111100 check_110111111101

private def box_11011111111 : RayRectangle := box_1101111111.half false true

private def box_110111111110 : RayRectangle := box_11011111111.half true false

private def box_1101111111100 : RayRectangle := box_110111111110.half false false

private def pw166 := cornerPower qLo qHi (32073517/33554432:ℚ) (9309567257126,9309567257133) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (32938195/33554432:ℚ) (9710484533334,9710484533339) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (1140525/33554432:ℚ) (47016751321,47016751326) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (956627/33554432:ℚ) (35581269063,35581269067) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw148,pw108,![pw166,pw167,pw168,pw169]⟩

private def pw170 := cornerPower qLo qHi (4096823/4194304:ℚ) (9634146537960,9634146537966) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (4160713/4194304:ℚ) (9873362478485,9873362478489) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (99127/4194304:ℚ) (26430738846,26430738850) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (31945/4194304:ℚ) (4391795089,4391795092) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw148,pw154,![pw170,pw171,pw172,pw173]⟩

private def pw174 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def pw175 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (by decide +kernel)

private def gap19Cap : ℚ := cornerBlendUpper qHi (-1/32:ℚ) (-1/64:ℚ) pw175.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((-1/64:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw175 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1101111111100 : Fin 3 → ℚ := ![(4308417/262144:ℚ), (4890991/8388608:ℚ), (-311655/524288:ℚ)]

private def mixed_1101111111100 : ℚ := (-33719/2048:ℚ)

private def form_1101111111100 : CornerBilinear := cornerBilinearOf 1 shift_1101111111100 mixed_1101111111100

private theorem check_1101111111100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101111111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1101111111100) (cross:=mixed_1101111111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1101111111100) (ps:=profiles) box_1101111111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt33 pt35 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw70,pw135,pw149] (by decide +kernel) (gx:=gap19Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_1101111111101 : RayRectangle := box_110111111110.half false true

private def box_11011111111010 : RayRectangle := box_1101111111101.half true false

private def pw176 := cornerPower qLo qHi (61/64:ℚ) (9267301907931,9267301907939) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (16222163/16777216:ℚ) (9480732625513,9480732625519) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (16545837/16777216:ℚ) (9782297050630,9782297050635) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (493523/16777216:ℚ) (37391132253,37391132257) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (292909/16777216:ℚ) (16355214459,16355214463) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw148,pw176,![pw177,pw178,pw179,pw180]⟩

private def pw181 := cornerPower qLo qHi (32453727/33554432:ℚ) (9485087072317,9485087072323) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (33082273/33554432:ℚ) (9777892728611,9777892728615) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (472159/33554432:ℚ) (11619455296,11619455300) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (1100705/33554432:ℚ) (44441684556,44441684560) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw3,pw176,![pw181,pw182,pw183,pw184]⟩

private def gap20Cap : ℚ := 4*(pw174.cert.values.hi)

private theorem gap20 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((0:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_uniform pw174 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap21Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (61/64:ℚ) pw80.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((61/64:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw80 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11011111111010 : Fin 3 → ℚ := ![(-838181/262144:ℚ), (2925957/8388608:ℚ), (-90781/262144:ℚ)]

private def mixed_11011111111010 : ℚ := (4471/1024:ℚ)

private def form_11011111111010 : CornerBilinear := cornerBilinearOf 1 shift_11011111111010 mixed_11011111111010

private theorem check_11011111111010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11011111111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11011111111010) (cross:=mixed_11011111111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11011111111010) (ps:=profiles) box_11011111111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt37 pt31 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw51,pw70,pw135,pw135] (by decide +kernel) (gx:=gap20Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_11011111111011 : RayRectangle := box_1101111111101.half true true

private def box_110111111110110 : RayRectangle := box_11011111111011.half false false

private def pw185 := cornerPower qLo qHi (32444329/33554432:ℚ) (9480734014964,9480734014971) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (33091671/33554432:ℚ) (9782295645028,9782295645033) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (724905/33554432:ℚ) (22924211768,22924211772) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (847959/33554432:ℚ) (29391413029,29391413033) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw174,pw176,![pw185,pw186,pw187,pw188]⟩

private def pw189 := cornerPower qLo qHi (32815143/33554432:ℚ) (9653049916336,9653049916342) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (33245145/33554432:ℚ) (9854300905676,9854300905680) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (571431/33554432:ℚ) (15723179350,15723179353) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (477145/33554432:ℚ) (11814532316,11814532319) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw174,pw154,![pw189,pw190,pw191,pw192]⟩

private def pw193 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def pw194 := cornerPower (2-qHi) (2-qLo) (128:ℚ) (74915409236218,74915409240096) (by decide +kernel)

private def gap22Cap : ℚ := cornerBlendUpper qHi (-1/64:ℚ) (-1/128:ℚ) pw194.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((-1/128:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw194 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw195 := cornerPower (2-qHi) (2-qLo) (64/61:ℚ) (10201254666726,10201254666734) (by decide +kernel)

private def gap23Cap : ℚ := cornerBlendUpper qHi (61/64:ℚ) (31/32:ℚ) pw195.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((61/64:ℚ):ℝ) ((31/32:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw195 (B:=(61/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110111111110110 : Fin 3 → ℚ := ![(2604985/131072:ℚ), (4713227/8388608:ℚ), (-74613/131072:ℚ)]

private def mixed_110111111110110 : ℚ := (-10139/512:ℚ)

private def form_110111111110110 : CornerBilinear := cornerBilinearOf 1 shift_110111111110110 mixed_110111111110110

private theorem check_110111111110110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110111111110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110111111110110) (cross:=mixed_110111111110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110111111110110) (ps:=profiles) box_110111111110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt36 pt39 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw70,pw149,pw149] (by decide +kernel) (gx:=gap22Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private def box_110111111110111 : RayRectangle := box_11011111111011.half false true

private def pw196 := cornerPower qLo qHi (4101893/4194304:ℚ) (9653050382576,9653050382581) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (4155643/4194304:ℚ) (9854300435873,9854300435877) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (38661/4194304:ℚ) (5942760302,5942760305) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (92411/4194304:ℚ) (23649295171,23649295175) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw3,pw154,![pw196,pw197,pw198,pw199]⟩

private def gap24Cap : ℚ := 4*(pw193.cert.values.hi)

private theorem gap24 : MomentBlendGap criticalQ ((-1/128:ℚ):ℝ) ((0:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_uniform pw193 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_110111111110111 : Fin 3 → ℚ := ![(-451543/131072:ℚ), (3184963/8388608:ℚ), (-99273/262144:ℚ)]

private def mixed_110111111110111 : ℚ := (9397/2048:ℚ)

private def form_110111111110111 : CornerBilinear := cornerBilinearOf 1 shift_110111111110111 mixed_110111111110111

private theorem check_110111111110111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110111111110111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110111111110111) (cross:=mixed_110111111110111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110111111110111) (ps:=profiles) box_110111111110111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt40 pt38 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw70,pw149,pw135] (by decide +kernel) (gx:=gap24Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private theorem check_11011111111011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11011111111011 :=
  adaptiveCornerCheck_split box_11011111111011 false check_110111111110110 check_110111111110111

private theorem check_1101111111101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101111111101 :=
  adaptiveCornerCheck_split box_1101111111101 true check_11011111111010 check_11011111111011

private theorem check_110111111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110111111110 :=
  adaptiveCornerCheck_split box_110111111110 false check_1101111111100 check_1101111111101

private def box_110111111111 : RayRectangle := box_11011111111.half true true

private def box_1101111111110 : RayRectangle := box_110111111111.half false false

private def pw200 := cornerPower qLo qHi (33462607/33554432:ℚ) (9956660673800,9956660673803) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (33646257/33554432:ℚ) (10043408759731,10043408759734) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (432463/33554432:ℚ) (10109656143,10109656146) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw148,pw0,![pw200,pw201,pw202,pw202]⟩

private def shift_1101111111110 : Fin 3 → ℚ := ![(-1255311/131072:ℚ), (2558579/16777216:ℚ), (-39321/262144:ℚ)]

private def mixed_1101111111110 : ℚ := (85093/8192:ℚ)

private def form_1101111111110 : CornerBilinear := cornerBilinearOf 1 shift_1101111111110 mixed_1101111111110

private theorem check_1101111111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101111111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1101111111110) (cross:=mixed_1101111111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1101111111110) (ps:=profiles) box_1101111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt34 pt36 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw63,pw135,pw149] (by decide +kernel) (gx:=gap19Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_1101111111111 : RayRectangle := box_110111111111.half false true

private def box_11011111111110 : RayRectangle := box_1101111111111.half true false

private def box_110111111111100 : RayRectangle := box_11011111111110.half false false

private def pw203 := cornerPower qLo qHi (63/64:ℚ) (9753483836499,9753483836504) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (33128373/33554432:ℚ) (9799497355971,9799497355975) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (33456203/33554432:ℚ) (9953640722513,9953640722516) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (622517/33554432:ℚ) (18008644817,18008644821) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (98229/33554432:ℚ) (964897956,964897960) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw148,pw203,![pw204,pw205,pw206,pw207]⟩

private def pw208 := cornerPower qLo qHi (33165215/33554432:ℚ) (9816775898242,9816775898246) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (33419361/33554432:ℚ) (9936273611585,9936273611589) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (397215/33554432:ℚ) (8835157838,8835157842) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (127073/33554432:ℚ) (1451114517,1451114520) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw174,pw203,![pw208,pw209,pw210,pw211]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (31/32:ℚ) (63/64:ℚ) pw51.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((31/32:ℚ):ℝ) ((63/64:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw51 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110111111111100 : Fin 3 → ℚ := ![(-139941/131072:ℚ), (1348881/4194304:ℚ), (-84211/262144:ℚ)]

private def mixed_110111111111100 : ℚ := (3717/2048:ℚ)

private def form_110111111111100 : CornerBilinear := cornerBilinearOf 1 shift_110111111111100 mixed_110111111111100

private theorem check_110111111111100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110111111111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110111111111100) (cross:=mixed_110111111111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110111111111100) (ps:=profiles) box_110111111111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt43 pt40 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw70,pw149,pw149] (by decide +kernel) (gx:=gap22Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private def box_110111111111101 : RayRectangle := box_11011111111110.half false true

private def pw212 := cornerPower qLo qHi (33190529/33554432:ℚ) (9828654429882,9828654429886) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (33394047/33554432:ℚ) (9924347223659,9924347223662) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (160385/33554432:ℚ) (2098736826,2098736830) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (363903/33554432:ℚ) (7689929033,7689929036) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw3,pw203,![pw212,pw213,pw214,pw215]⟩

private def shift_110111111111101 : Fin 3 → ℚ := ![(1700477/131072:ℚ), (3617971/8388608:ℚ), (-113241/262144:ℚ)]

private def mixed_110111111111101 : ℚ := (-25313/2048:ℚ)

private def form_110111111111101 : CornerBilinear := cornerBilinearOf 1 shift_110111111111101 mixed_110111111111101

private theorem check_110111111111101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110111111111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110111111111101) (cross:=mixed_110111111111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110111111111101) (ps:=profiles) box_110111111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt44 pt41 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw70,pw149,pw149] (by decide +kernel) (gx:=gap24Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private theorem check_11011111111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11011111111110 :=
  adaptiveCornerCheck_split box_11011111111110 false check_110111111111100 check_110111111111101

private def box_11011111111111 : RayRectangle := box_1101111111111.half true true

private def pt46 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw0,pw0,pw3,pw3]⟩

private def pw216 := cornerPower (2-qHi) (2-qLo) (64/63:ℚ) (10065575659940,10065575659944) (by decide +kernel)

private def gap26Cap : ℚ := cornerBlendUpper qHi (63/64:ℚ) (1:ℚ) pw216.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((63/64:ℚ):ℝ) ((1:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw216 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11011111111111 : Fin 3 → ℚ := ![(2069135/262144:ℚ), (101759/262144:ℚ), (-101759/262144:ℚ)]

private def mixed_11011111111111 : ℚ := (-29669/4096:ℚ)

private def form_11011111111111 : CornerBilinear := cornerBilinearOf 1 shift_11011111111111 mixed_11011111111111

private theorem check_11011111111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11011111111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11011111111111) (cross:=mixed_11011111111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11011111111111) (ps:=profiles) box_11011111111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt42 pt45 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw63,pw149,pw149] (by decide +kernel) (gx:=gap20Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private theorem check_1101111111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101111111111 :=
  adaptiveCornerCheck_split box_1101111111111 true check_11011111111110 check_11011111111111

private theorem check_110111111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110111111111 :=
  adaptiveCornerCheck_split box_110111111111 false check_1101111111110 check_1101111111111

private theorem check_11011111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11011111111 :=
  adaptiveCornerCheck_split box_11011111111 true check_110111111110 check_110111111111

private theorem check_1101111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101111111 :=
  adaptiveCornerCheck_split box_1101111111 false check_11011111110 check_11011111111

private theorem check_110111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110111111 :=
  adaptiveCornerCheck_split box_110111111 true check_1101111110 check_1101111111

private theorem check_11011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11011111 :=
  adaptiveCornerCheck_split box_11011111 false check_110111110 check_110111111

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

private def pw217 := cornerPower qLo qHi (12569213/16777216:ℚ) (6327424677801,6327424677823) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (12596611/16777216:ℚ) (6349298942354,6349298942377) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (13699/16777216:ℚ) (127522439,127522442) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (8402307/16777216:ℚ) (3341965186426,3341965186454) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw25,pw12,![pw217,pw218,pw219,pw220]⟩

private def pw221 := cornerPower qLo qHi (3679799/4194304:ℚ) (8126758914544,8126758914558) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (3660233/4194304:ℚ) (8058377528892,8058377528907) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (514505/4194304:ℚ) (359476693688,359476693699) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (1563081/4194304:ℚ) (2091995656834,2091995656859) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw25,pw37,![pw221,pw222,pw223,pw224]⟩

private def gap27Cap : ℚ := 4*(pw49.cert.values.hi)

private theorem gap27 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_uniform pw49 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_111000 : Fin 3 → ℚ := ![(1008669/1048576:ℚ), (199175/8388608:ℚ), (26735/524288:ℚ)]

private def mixed_111000 : ℚ := (-159771/524288:ℚ)

private def form_111000 : CornerBilinear := cornerBilinearOf 1 shift_111000 mixed_111000

private theorem check_111000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111000) (cross:=mixed_111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111000) (ps:=profiles) box_111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt17 pt47 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw62,pw79,pw97] (by decide +kernel) (gx:=gap27Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_111001 : RayRectangle := box_11100.half false true

private def pw225 := cornerPower qLo qHi (12768973/16777216:ℚ) (6487548555629,6487548555650) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (12396851/16777216:ℚ) (6190453021446,6190453021469) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (4008243/16777216:ℚ) (1034009284912,1034009284931) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw12,pw12,![pw225,pw226,pw227,pw226]⟩

private def pw228 := cornerPower qLo qHi (29541459/33554432:ℚ) (8171901475974,8171901475988) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (29178797/33554432:ℚ) (8013467847889,8013467847904) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (12401581/33554432:ℚ) (2064732351409,2064732351434) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (20790189/33554432:ℚ) (4682737798738,4682737798765) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw12,pw37,![pw228,pw229,pw230,pw231]⟩

private def gap28Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw79.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw79 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw232 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def shift_111001 : Fin 3 → ℚ := ![(1600939/2097152:ℚ), (307787/4194304:ℚ), (-402115/4194304:ℚ)]

private def mixed_111001 : ℚ := (296453/1048576:ℚ)

private def form_111001 : CornerBilinear := cornerBilinearOf 1 shift_111001 mixed_111001

private theorem check_111001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111001) (cross:=mixed_111001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111001) (ps:=profiles) box_111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt48 pt49 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw27,pw232,pw26] (by decide +kernel) (gx:=gap28Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private theorem check_11100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11100 :=
  adaptiveCornerCheck_split box_11100 false check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half true true

private def box_111010 : RayRectangle := box_11101.half false false

private def box_1110100 : RayRectangle := box_111010.half true false

private def box_11101000 : RayRectangle := box_1110100.half false false

private def pw233 := cornerPower qLo qHi (28998167/33554432:ℚ) (7934985087289,7934985087304) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (29722089/33554432:ℚ) (8251238404581,8251238404594) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (361961/33554432:ℚ) (7624986980,7624986983) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (8750569/33554432:ℚ) (1188053056875,1188053056895) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw49,pw37,![pw233,pw234,pw235,pw236]⟩

private def pw237 := cornerPower qLo qHi (7802897/8388608:ℚ) (8916168091184,8916168091194) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (7925743/8388608:ℚ) (9139676201599,9139676201607) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (585711/8388608:ℚ) (147154319746,147154319753) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (1634287/8388608:ℚ) (748347897775,748347897791) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw49,pw53,![pw237,pw238,pw239,pw240]⟩

private def gap29Cap : ℚ := 4*(pw61.cert.values.hi)

private theorem gap29 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_uniform pw61 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_11101000 : Fin 3 → ℚ := ![(280011/2097152:ℚ), (719179/4194304:ℚ), (-306121/2097152:ℚ)]

private def mixed_11101000 : ℚ := (47463/65536:ℚ)

private def form_11101000 : CornerBilinear := cornerBilinearOf 1 shift_11101000 mixed_11101000

private theorem check_11101000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101000) (cross:=mixed_11101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101000) (ps:=profiles) box_11101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt25 pt51 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw51,pw106,pw87] (by decide +kernel) (gx:=gap29Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_11101001 : RayRectangle := box_1110100.half false true

private def pw241 := cornerPower qLo qHi (15745507/16777216:ℚ) (9043015760307,9043015760316) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (15711773/16777216:ℚ) (9012327578124,9012327578133) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (3128861/16777216:ℚ) (698286349626,698286349642) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (5226013/16777216:ℚ) (1574483740364,1574483740386) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw25,pw53,![pw241,pw242,pw243,pw244]⟩

private def gap30Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw106.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw106 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11101001 : Fin 3 → ℚ := ![(692133/2097152:ℚ), (1232297/8388608:ℚ), (-69267/524288:ℚ)]

private def mixed_11101001 : ℚ := (160799/262144:ℚ)

private def form_11101001 : CornerBilinear := cornerBilinearOf 1 shift_11101001 mixed_11101001

private theorem check_11101001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101001) (cross:=mixed_11101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101001) (ps:=profiles) box_11101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt51 pt52 pt48 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw51,pw51,pw118,pw232] (by decide +kernel) (gx:=gap30Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_1110100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110100 :=
  adaptiveCornerCheck_split box_1110100 false check_11101000 check_11101001

private def box_1110101 : RayRectangle := box_111010.half true true

private def box_11101010 : RayRectangle := box_1110101.half false false

private def box_111010100 : RayRectangle := box_11101010.half false false

private def box_1110101000 : RayRectangle := box_111010100.half true false

private def box_11101010000 : RayRectangle := box_1110101000.half false false

private def pw245 := cornerPower qLo qHi (3861313/4194304:ℚ) (8771227686938,8771227686949) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (4003007/4194304:ℚ) (9286823153608,9286823153615) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (60225/4194304:ℚ) (11997738714,11997738718) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (464063/4194304:ℚ) (305242047945,305242047956) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw117,pw53,![pw245,pw246,pw247,pw248]⟩

private def pw249 := cornerPower qLo qHi (32203023/33554432:ℚ) (9369216384353,9369216384361) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (32808689/33554432:ℚ) (9650040978472,9650040978478) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (302833/33554432:ℚ) (5747383290,5747383293) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (2399985/33554432:ℚ) (152883245866,152883245873) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw117,pw108,![pw249,pw250,pw251,pw252]⟩

private def gap31Cap : ℚ := 4*(pw148.cert.values.hi)

private theorem gap31 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_uniform pw148 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_11101010000 : Fin 3 → ℚ := ![(-551013/524288:ℚ), (5337279/16777216:ℚ), (-328815/1048576:ℚ)]

private def mixed_11101010000 : ℚ := (8109/4096:ℚ)

private def form_11101010000 : CornerBilinear := cornerBilinearOf 1 shift_11101010000 mixed_11101010000

private theorem check_11101010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101010000) (cross:=mixed_11101010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101010000) (ps:=profiles) box_11101010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt31 pt54 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw51,pw70,pw135,pw106] (by decide +kernel) (gx:=gap31Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_11101010001 : RayRectangle := box_1110101000.half false true

private def pw253 := cornerPower qLo qHi (31024225/33554432:ℚ) (8831484087826,8831484087837) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (31890335/33554432:ℚ) (9225435870571,9225435870579) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (433055/33554432:ℚ) (10131599443,10131599446) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (4627359/33554432:ℚ) (432784601076,432784601088) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw61,pw53,![pw253,pw254,pw255,pw256]⟩

private def pw257 := cornerPower qLo qHi (32266789/33554432:ℚ) (9398637976653,9398637976660) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (32744923/33554432:ℚ) (9620331061897,9620331061902) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (1287643/33554432:ℚ) (56985628299,56985628304) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (3384795/33554432:ℚ) (263652920831,263652920841) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw61,pw108,![pw257,pw258,pw259,pw260]⟩

private def gap32Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw149.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw149 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11101010001 : Fin 3 → ℚ := ![(-588803/524288:ℚ), (5375069/16777216:ℚ), (-166949/524288:ℚ)]

private def mixed_11101010001 : ℚ := (69955/32768:ℚ)

private def form_11101010001 : CornerBilinear := cornerBilinearOf 1 shift_11101010001 mixed_11101010001

private theorem check_11101010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101010001) (cross:=mixed_11101010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101010001) (ps:=profiles) box_11101010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt54 pt55 pt56 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw51,pw70,pw135,pw107] (by decide +kernel) (gx:=gap32Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private theorem check_1110101000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110101000 :=
  adaptiveCornerCheck_split box_1110101000 false check_11101010000 check_11101010001

private def box_1110101001 : RayRectangle := box_111010100.half true true

private def box_11101010010 : RayRectangle := box_1110101001.half false false

private def box_111010100100 : RayRectangle := box_11101010010.half true false

private def box_1110101001000 : RayRectangle := box_111010100100.half false false

private def box_11101010010000 : RayRectangle := box_1110101001000.half true false

private def pw261 := cornerPower qLo qHi (32158727/33554432:ℚ) (9348798283834,9348798283842) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (32852985/33554432:ℚ) (9670699308656,9670699308661) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (177159/33554432:ℚ) (2457126557,2457126560) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (1919993/33554432:ℚ) (107340336064,107340336070) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw148,pw108,![pw261,pw262,pw263,pw264]⟩

private def pw265 := cornerPower qLo qHi (32501795/33554432:ℚ) (9507363207516,9507363207522) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (33034205/33554432:ℚ) (9755384551049,9755384551054) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (4061/33554432:ℚ) (6187518,6187521) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (1576925/33554432:ℚ) (78571802149,78571802154) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw148,pw176,![pw265,pw266,pw267,pw268]⟩

private def gap33Cap : ℚ := 4*(pw174.cert.values.hi)

private theorem gap33 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_uniform pw174 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_11101010010000 : Fin 3 → ℚ := ![(-387201/262144:ℚ), (2925957/8388608:ℚ), (-90781/262144:ℚ)]

private def mixed_11101010010000 : ℚ := (9857/4096:ℚ)

private def form_11101010010000 : CornerBilinear := cornerBilinearOf 1 shift_11101010010000 mixed_11101010010000

private theorem check_11101010010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101010010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101010010000) (cross:=mixed_11101010010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101010010000) (ps:=profiles) box_11101010010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt38 pt58 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw51,pw70,pw149,pw135] (by decide +kernel) (gx:=gap33Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_11101010010001 : RayRectangle := box_1110101001000.half true true

private def pw269 := cornerPower qLo qHi (2052847/2097152:ℚ) (9667231641317,9667231641322) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (2075921/2097152:ℚ) (9840018462619,9840018462623) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (11537/2097152:ℚ) (2622518496,2622518499) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (77073/2097152:ℚ) (53212110439,53212110444) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw148,pw154,![pw269,pw270,pw271,pw272]⟩

private def shift_11101010010001 : Fin 3 → ℚ := ![(-53949/16384:ℚ), (3184963/8388608:ℚ), (-99273/262144:ℚ)]

private def mixed_11101010010001 : ℚ := (4415/1024:ℚ)

private def form_11101010010001 : CornerBilinear := cornerBilinearOf 1 shift_11101010010001 mixed_11101010010001

private theorem check_11101010010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101010010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101010010001) (cross:=mixed_11101010010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101010010001) (ps:=profiles) box_11101010010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt41 pt59 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw70,pw149,pw135] (by decide +kernel) (gx:=gap33Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private theorem check_1110101001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110101001000 :=
  adaptiveCornerCheck_split box_1110101001000 true check_11101010010000 check_11101010010001

private def box_1110101001001 : RayRectangle := box_111010100100.half false true

private def pw273 := cornerPower qLo qHi (32867189/33554432:ℚ) (9677327081441,9677327081446) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (33193099/33554432:ℚ) (9829860692423,9829860692427) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (687243/33554432:ℚ) (21065395125,21065395129) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (1735819/33554432:ℚ) (91484851816,91484851822) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw117,pw154,![pw273,pw274,pw275,pw276]⟩

private def gap34Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (1/32:ℚ) pw175.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw175 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1110101001001 : Fin 3 → ℚ := ![(-230961/131072:ℚ), (5947305/16777216:ℚ), (-46299/131072:ℚ)]

private def mixed_1110101001001 : ℚ := (22659/8192:ℚ)

private def form_1110101001001 : CornerBilinear := cornerBilinearOf 1 shift_1110101001001 mixed_1110101001001

private theorem check_1110101001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110101001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110101001001) (cross:=mixed_1110101001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110101001001) (ps:=profiles) box_1110101001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt58 pt60 pt55 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw70,pw149,pw136] (by decide +kernel) (gx:=gap34Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private theorem check_111010100100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111010100100 :=
  adaptiveCornerCheck_split box_111010100100 false check_1110101001000 check_1110101001001

private def box_111010100101 : RayRectangle := box_11101010010.half true true

private def box_1110101001010 : RayRectangle := box_111010100101.half false false

private def box_11101010010100 : RayRectangle := box_1110101001010.half true false

private def box_111010100101000 : RayRectangle := box_11101010010100.half false false

private def pw277 := cornerPower qLo qHi (16415445/16777216:ℚ) (9660392823137,9660392823143) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (16614699/16777216:ℚ) (9846903929281,9846903929285) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (31445/16777216:ℚ) (475927188,475927191) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (492843/16777216:ℚ) (37309508974,37309508979) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw174,pw154,![pw277,pw278,pw279,pw280]⟩

private def pw281 := cornerPower qLo qHi (1037591/1048576:ℚ) (9834467052689,9834467052693) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (1043177/1048576:ℚ) (9918515047221,9918515047225) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (2793/1048576:ℚ) (830745720,830745724) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (19177/1048576:ℚ) (17604417661,17604417665) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw174,pw203,![pw281,pw282,pw283,pw284]⟩

private def gap35Cap : ℚ := 4*(pw193.cert.values.hi)

private theorem gap35 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_uniform pw193 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_111010100101000 : Fin 3 → ℚ := ![(-23295/32768:ℚ), (3617971/8388608:ℚ), (-113241/262144:ℚ)]

private def mixed_111010100101000 : ℚ := (3363/2048:ℚ)

private def form_111010100101000 : CornerBilinear := cornerBilinearOf 1 shift_111010100101000 mixed_111010100101000

private theorem check_111010100101000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111010100101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111010100101000) (cross:=mixed_111010100101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111010100101000) (ps:=profiles) box_111010100101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt45 pt62 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw70,pw149,pw149] (by decide +kernel) (gx:=gap35Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private def box_111010100101001 : RayRectangle := box_11101010010100.half false true

private def pw285 := cornerPower qLo qHi (16604513/16777216:ℚ) (9837337453011,9837337453015) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (16687775/16777216:ℚ) (9915635926767,9915635926770) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (172703/16777216:ℚ) (7079682870,7079682873) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (434847/16777216:ℚ) (30594388072,30594388076) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw148,pw203,![pw285,pw286,pw287,pw288]⟩

private def gap36Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (1/64:ℚ) pw194.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw194 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111010100101001 : Fin 3 → ℚ := ![(-206783/65536:ℚ), (944541/2097152:ℚ), (-59213/131072:ℚ)]

private def mixed_111010100101001 : ℚ := (2137/512:ℚ)

private def form_111010100101001 : CornerBilinear := cornerBilinearOf 1 shift_111010100101001 mixed_111010100101001

private theorem check_111010100101001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111010100101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111010100101001) (cross:=mixed_111010100101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111010100101001) (ps:=profiles) box_111010100101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt62 pt63 pt60 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw70,pw149,pw135] (by decide +kernel) (gx:=gap36Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private theorem check_11101010010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101010010100 :=
  adaptiveCornerCheck_split box_11101010010100 false check_111010100101000 check_111010100101001

private def box_11101010010101 : RayRectangle := box_1110101001010.half true true

private def box_111010100101010 : RayRectangle := box_11101010010101.half false false

private def pw289 := cornerPower qLo qHi (1049117/1048576:ℚ) (10008178654640,10008178654643) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (1048035/1048576:ℚ) (9991823813338,9991823813341) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (7651/1048576:ℚ) (4103199366,4103199369) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw174,pw0,![pw289,pw290,pw291,pw291]⟩

private def shift_111010100101010 : Fin 3 → ℚ := ![(13413/4096:ℚ), (101759/262144:ℚ), (-101759/262144:ℚ)]

private def mixed_111010100101010 : ℚ := (-4929/2048:ℚ)

private def form_111010100101010 : CornerBilinear := cornerBilinearOf 1 shift_111010100101010 mixed_111010100101010

private theorem check_111010100101010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111010100101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111010100101010) (cross:=mixed_111010100101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111010100101010) (ps:=profiles) box_111010100101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt45 pt46 pt63 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw63,pw70,pw149,pw149] (by decide +kernel) (gx:=gap35Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private def box_111010100101011 : RayRectangle := box_11101010010101.half false true

private def pw292 := cornerPower qLo qHi (33572509/33554432:ℚ) (10008540118155,10008540118158) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (33536355/33554432:ℚ) (9991462572757,9991462572760) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (506211/33554432:ℚ) (12975385661,12975385665) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw148,pw0,![pw292,pw293,pw294,pw294]⟩

private def shift_111010100101011 : Fin 3 → ℚ := ![(-212029/131072:ℚ), (7153821/16777216:ℚ), (-112037/262144:ℚ)]

private def mixed_111010100101011 : ℚ := (5349/2048:ℚ)

private def form_111010100101011 : CornerBilinear := cornerBilinearOf 1 shift_111010100101011 mixed_111010100101011

private theorem check_111010100101011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111010100101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111010100101011) (cross:=mixed_111010100101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111010100101011) (ps:=profiles) box_111010100101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt63 pt65 pt64 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw63,pw70,pw149,pw149] (by decide +kernel) (gx:=gap36Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private theorem check_11101010010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101010010101 :=
  adaptiveCornerCheck_split box_11101010010101 false check_111010100101010 check_111010100101011

private theorem check_1110101001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110101001010 :=
  adaptiveCornerCheck_split box_1110101001010 true check_11101010010100 check_11101010010101

private def box_1110101001011 : RayRectangle := box_111010100101.half false true

private def pw295 := cornerPower qLo qHi (16786881/16777216:ℚ) (10009132172726,10009132172729) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (16767551/16777216:ℚ) (9990870904154,9990870904157) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (514623/16777216:ℚ) (39956374924,39956374929) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw117,pw0,![pw295,pw296,pw297,pw297]⟩

private def shift_1110101001011 : Fin 3 → ℚ := ![(-391397/262144:ℚ), (890109/2097152:ℚ), (-223053/524288:ℚ)]

private def mixed_1110101001011 : ℚ := (637/256:ℚ)

private def form_1110101001011 : CornerBilinear := cornerBilinearOf 1 shift_1110101001011 mixed_1110101001011

private theorem check_1110101001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110101001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110101001011) (cross:=mixed_1110101001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110101001011) (ps:=profiles) box_1110101001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt60 pt66 pt61 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw63,pw70,pw149,pw135] (by decide +kernel) (gx:=gap34Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private theorem check_111010100101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111010100101 :=
  adaptiveCornerCheck_split box_111010100101 false check_1110101001010 check_1110101001011

private theorem check_11101010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101010010 :=
  adaptiveCornerCheck_split box_11101010010 true check_111010100100 check_111010100101

private def box_11101010011 : RayRectangle := box_1110101001.half false true

private def box_111010100110 : RayRectangle := box_11101010011.half true false

private def pw298 := cornerPower qLo qHi (1028137/1048576:ℚ) (9692822837655,9692822837660) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (1036247/1048576:ℚ) (9814284397558,9814284397562) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (53207/1048576:ℚ) (88727488707,88727488713) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (85975/1048576:ℚ) (189832157051,189832157059) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw61,pw154,![pw298,pw299,pw300,pw301]⟩

private def shift_111010100110 : Fin 3 → ℚ := ![(-14269/16384:ℚ), (5480069/16777216:ℚ), (-170449/524288:ℚ)]

private def mixed_111010100110 : ℚ := (30571/16384:ℚ)

private def form_111010100110 : CornerBilinear := cornerBilinearOf 1 shift_111010100110 mixed_111010100110

private theorem check_111010100110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111010100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111010100110) (cross:=mixed_111010100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111010100110) (ps:=profiles) box_111010100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt55 pt61 pt57 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw70,pw135,pw106] (by decide +kernel) (gx:=gap32Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_111010100111 : RayRectangle := box_11101010011.half true true

private def pw302 := cornerPower qLo qHi (33575927/33554432:ℚ) (10010155186544,10010155186547) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (33532937/33554432:ℚ) (9989848618168,9989848618171) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (2075657/33554432:ℚ) (121457224034,121457224041) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw61,pw0,![pw302,pw303,pw304,pw304]⟩

private def shift_111010100111 : Fin 3 → ℚ := ![(-470837/524288:ℚ), (6808915/16777216:ℚ), (-213315/524288:ℚ)]

private def mixed_111010100111 : ℚ := (15515/8192:ℚ)

private def form_111010100111 : CornerBilinear := cornerBilinearOf 1 shift_111010100111 mixed_111010100111

private theorem check_111010100111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111010100111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111010100111) (cross:=mixed_111010100111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111010100111) (ps:=profiles) box_111010100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt61 pt67 pt68 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw63,pw70,pw135,pw136] (by decide +kernel) (gx:=gap32Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private theorem check_11101010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101010011 :=
  adaptiveCornerCheck_split box_11101010011 true check_111010100110 check_111010100111

private theorem check_1110101001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110101001 :=
  adaptiveCornerCheck_split box_1110101001 false check_11101010010 check_11101010011

private theorem check_111010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111010100 :=
  adaptiveCornerCheck_split box_111010100 true check_1110101000 check_1110101001

private def box_111010101 : RayRectangle := box_11101010.half false true

private def box_1110101010 : RayRectangle := box_111010101.half true false

private def pw305 := cornerPower qLo qHi (32363493/33554432:ℚ) (9443322071759,9443322071766) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (32648219/33554432:ℚ) (9575339193638,9575339193644) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (3288091/33554432:ℚ) (251814201549,251814201558) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (5385243/33554432:ℚ) (550397718372,550397718386) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw49,pw108,![pw305,pw306,pw307,pw308]⟩

private def gap37Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw135.cert.values.hi

private theorem gap37 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_separated pw135 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1110101010 : Fin 3 → ℚ := ![(-408013/1048576:ℚ), (1151369/4194304:ℚ), (-284647/1048576:ℚ)]

private def mixed_1110101010 : ℚ := (90659/65536:ℚ)

private def form_1110101010 : CornerBilinear := cornerBilinearOf 1 shift_1110101010 mixed_1110101010

private theorem check_1110101010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110101010) (cross:=mixed_1110101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110101010) (ps:=profiles) box_1110101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt56 pt57 pt52 pt70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw51,pw70,pw106,pw126] (by decide +kernel) (gx:=gap37Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_1110101011 : RayRectangle := box_111010101.half true true

private def box_11101010110 : RayRectangle := box_1110101011.half true false

private def pw309 := cornerPower qLo qHi (32950225/33554432:ℚ) (9716106290875,9716106290880) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (33110063/33554432:ℚ) (9790914322382,9790914322386) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (3749935/33554432:ℚ) (310134255666,310134255676) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (4798511/33554432:ℚ) (458428795592,458428795604) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw49,pw154,![pw309,pw310,pw311,pw312]⟩

private def shift_11101010110 : Fin 3 → ℚ := ![(-227009/524288:ℚ), (5020871/16777216:ℚ), (-78085/262144:ℚ)]

private def mixed_11101010110 : ℚ := (46863/32768:ℚ)

private def form_11101010110 : CornerBilinear := cornerBilinearOf 1 shift_11101010110 mixed_11101010110

private theorem check_11101010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101010110) (cross:=mixed_11101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101010110) (ps:=profiles) box_11101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt57 pt68 pt70 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw70,pw106,pw118] (by decide +kernel) (gx:=gap37Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_11101010111 : RayRectangle := box_1110101011.half true true

private def box_111010101110 : RayRectangle := box_11101010111.half false false

private def pw313 := cornerPower qLo qHi (3/32:ℚ) (234754012125,234754012134) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (32927137/33554432:ℚ) (9705318061888,9705318061893) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (33133151/33554432:ℚ) (9801737557808,9801737557812) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (2724447/33554432:ℚ) (186914726799,186914726807) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (3773023/33554432:ℚ) (313166135649,313166135660) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw313,pw154,![pw314,pw315,pw316,pw317]⟩

private def pw318 := cornerPower qLo qHi (4197247/4194304:ℚ) (10011123423155,10011123423158) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (4191361/4194304:ℚ) (9988881141495,9988881141498) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (390273/4194304:ℚ) (231975333187,231975333195) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw313,pw0,![pw318,pw319,pw320,pw320]⟩

private def gap38Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (3/32:ℚ) pw135.cert.values.hi

private theorem gap38 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((3/32:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_separated pw135 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111010101110 : Fin 3 → ℚ := ![(-268289/524288:ℚ), (6403819/16777216:ℚ), (-200663/524288:ℚ)]

private def mixed_111010101110 : ℚ := (193/128:ℚ)

private def form_111010101110 : CornerBilinear := cornerBilinearOf 1 shift_111010101110 mixed_111010101110

private theorem check_111010101110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111010101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111010101110) (cross:=mixed_111010101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111010101110) (ps:=profiles) box_111010101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt68 pt69 pt72 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw63,pw70,pw136,pw106] (by decide +kernel) (gx:=gap38Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_111010101111 : RayRectangle := box_11101010111.half false true

private def pw321 := cornerPower qLo qHi (8395011/8388608:ℚ) (10012100673090,10012100673093) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (8382205/8388608:ℚ) (9987904728654,9987904728657) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (1042173/8388608:ℚ) (366792193414,366792193425) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw49,pw0,![pw321,pw322,pw323,pw323]⟩

private def gap39Cap : ℚ := cornerBlendUpper qHi (3/32:ℚ) (1/8:ℚ) pw136.cert.values.hi

private theorem gap39 : MomentBlendGap criticalQ ((3/32:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_separated pw136 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111010101111 : Fin 3 → ℚ := ![(-37605/131072:ℚ), (1512553/4194304:ℚ), (-189611/524288:ℚ)]

private def mixed_111010101111 : ℚ := (5255/4096:ℚ)

private def form_111010101111 : CornerBilinear := cornerBilinearOf 1 shift_111010101111 mixed_111010101111

private theorem check_111010101111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111010101111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111010101111) (cross:=mixed_111010101111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111010101111) (ps:=profiles) box_111010101111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt72 pt73 pt71 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw63,pw70,pw106,pw107] (by decide +kernel) (gx:=gap39Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private theorem check_11101010111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101010111 :=
  adaptiveCornerCheck_split box_11101010111 false check_111010101110 check_111010101111

private theorem check_1110101011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110101011 :=
  adaptiveCornerCheck_split box_1110101011 true check_11101010110 check_11101010111

private theorem check_111010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111010101 :=
  adaptiveCornerCheck_split box_111010101 true check_1110101010 check_1110101011

private theorem check_11101010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101010 :=
  adaptiveCornerCheck_split box_11101010 false check_111010100 check_111010101

private def box_11101011 : RayRectangle := box_1110101.half false true

private def box_111010110 : RayRectangle := box_11101011.half true false

private def pw324 := cornerPower qLo qHi (32506551/33554432:ℚ) (9509568327183,9509568327190) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (32505161/33554432:ℚ) (9508923834085,9508923834092) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (7339337/33554432:ℚ) (899036346360,899036346377) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (9436489/33554432:ℚ) (1339003233769,1339003233790) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw25,pw108,![pw324,pw325,pw326,pw327]⟩

private def pw328 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def shift_111010110 : Fin 3 → ℚ := ![(-45713/1048576:ℚ), (970219/4194304:ℚ), (-239697/1048576:ℚ)]

private def mixed_111010110 : ℚ := (8523/8192:ℚ)

private def form_111010110 : CornerBilinear := cornerBilinearOf 1 shift_111010110 mixed_111010110

private theorem check_111010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111010110) (cross:=mixed_111010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111010110) (ps:=profiles) box_111010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt52 pt70 pt53 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw70,pw126,pw328] (by decide +kernel) (gx:=gap30Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_111010111 : RayRectangle := box_11101011.half true true

private def box_1110101110 : RayRectangle := box_111010111.half true false

private def box_11101011100 : RayRectangle := box_1110101110.half false false

private def pw329 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (32440595/33554432:ℚ) (9479004669132,9479004669139) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (32571117/33554432:ℚ) (9539523024833,9539523024839) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (5308141/33554432:ℚ) (537960310468,537960310481) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (7405293/33554432:ℚ) (911875379584,911875379602) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw329,pw108,![pw330,pw331,pw332,pw333]⟩

private def pw334 := cornerPower qLo qHi (32989623/33554432:ℚ) (9734525834582,9734525834587) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (33070665/33554432:ℚ) (9772455448043,9772455448047) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (5807689/33554432:ℚ) (620383587192,620383587206) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (6856265/33554432:ℚ) (807069846855,807069846871) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw329,pw154,![pw334,pw335,pw336,pw337]⟩

private def gap40Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (3/16:ℚ) pw106.cert.values.hi

private theorem gap40 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_separated pw106 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11101011100 : Fin 3 → ℚ := ![(-79823/524288:ℚ), (4432127/16777216:ℚ), (-34463/131072:ℚ)]

private def mixed_11101011100 : ℚ := (4713/4096:ℚ)

private def form_11101011100 : CornerBilinear := cornerBilinearOf 1 shift_11101011100 mixed_11101011100

private theorem check_11101011100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101011100) (cross:=mixed_11101011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101011100) (ps:=profiles) box_11101011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt70 pt71 pt76 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw70,pw118,pw79] (by decide +kernel) (gx:=gap40Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_11101011101 : RayRectangle := box_1110101110.half false true

private def pw338 := cornerPower qLo qHi (16511599/16777216:ℚ) (9750233140488,9750233140492) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (16518545/16777216:ℚ) (9756734932414,9756734932419) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (3935633/16777216:ℚ) (1004478647003,1004478647021) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (4459921/16777216:ℚ) (1224684157465,1224684157485) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw25,pw154,![pw338,pw339,pw340,pw341]⟩

private def gap41Cap : ℚ := cornerBlendUpper qHi (3/16:ℚ) (1/4:ℚ) pw118.cert.values.hi

private theorem gap41 : MomentBlendGap criticalQ ((3/16:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_separated pw118 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11101011101 : Fin 3 → ℚ := ![(5595/524288:ℚ), (3919619/16777216:ℚ), (-121883/524288:ℚ)]

private def mixed_11101011101 : ℚ := (32381/32768:ℚ)

private def form_11101011101 : CornerBilinear := cornerBilinearOf 1 shift_11101011101 mixed_11101011101

private theorem check_11101011101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101011101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101011101) (cross:=mixed_11101011101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101011101) (ps:=profiles) box_11101011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt76 pt77 pt75 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw70,pw79,pw87] (by decide +kernel) (gx:=gap41Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private theorem check_1110101110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110101110 :=
  adaptiveCornerCheck_split box_1110101110 false check_11101011100 check_11101011101

private def box_1110101111 : RayRectangle := box_111010111.half true true

private def box_11101011110 : RayRectangle := box_1110101111.half false false

private def pw342 := cornerPower qLo qHi (33584519/33554432:ℚ) (10014215490636,10014215490639) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (33524345/33554432:ℚ) (9985791963629,9985791963632) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (6261369/33554432:ℚ) (698931477874,698931477889) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw329,pw0,![pw342,pw343,pw344,pw344]⟩

private def shift_11101011110 : Fin 3 → ℚ := ![(-73435/1048576:ℚ), (2797701/8388608:ℚ), (-175377/524288:ℚ)]

private def mixed_11101011110 : ℚ := (34923/32768:ℚ)

private def form_11101011110 : CornerBilinear := cornerBilinearOf 1 shift_11101011110 mixed_11101011110

private theorem check_11101011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101011110) (cross:=mixed_11101011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101011110) (ps:=profiles) box_11101011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt71 pt74 pt77 pt79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw63,pw70,pw118,pw126] (by decide +kernel) (gx:=gap40Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_11101011111 : RayRectangle := box_1110101111.half false true

private def pw345 := cornerPower qLo qHi (33589873/33554432:ℚ) (10016745926925,10016745926928) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (33518991/33554432:ℚ) (9983264416374,9983264416377) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (8353167/33554432:ℚ) (1103679974522,1103679974542) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw25,pw0,![pw345,pw346,pw347,pw347]⟩

private def shift_11101011111 : Fin 3 → ℚ := ![(70075/524288:ℚ), (4954647/16777216:ℚ), (-155271/524288:ℚ)]

private def mixed_11101011111 : ℚ := (28221/32768:ℚ)

private def form_11101011111 : CornerBilinear := cornerBilinearOf 1 shift_11101011111 mixed_11101011111

private theorem check_11101011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101011111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101011111) (cross:=mixed_11101011111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101011111) (ps:=profiles) box_11101011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt77 pt79 pt78 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw63,pw70,pw79,pw87] (by decide +kernel) (gx:=gap41Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private theorem check_1110101111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110101111 :=
  adaptiveCornerCheck_split box_1110101111 false check_11101011110 check_11101011111

private theorem check_111010111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111010111 :=
  adaptiveCornerCheck_split box_111010111 true check_1110101110 check_1110101111

private theorem check_11101011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101011 :=
  adaptiveCornerCheck_split box_11101011 true check_111010110 check_111010111

private theorem check_1110101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110101 :=
  adaptiveCornerCheck_split box_1110101 false check_11101010 check_11101011

private theorem check_111010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111010 :=
  adaptiveCornerCheck_split box_111010 true check_1110100 check_1110101

private def box_111011 : RayRectangle := box_11101.half false true

private def box_1110110 : RayRectangle := box_111011.half true false

private def pw348 := cornerPower qLo qHi (7885615/8388608:ℚ) (9066442112338,9066442112347) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (7843025/8388608:ℚ) (8988952970688,8988952970697) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (3648721/8388608:ℚ) (2672747955743,2672747955770) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (4697297/8388608:ℚ) (3988779825118,3988779825145) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw12,pw53,![pw348,pw349,pw350,pw351]⟩

private def shift_1110110 : Fin 3 → ℚ := ![(3781511/4194304:ℚ), (67349/16777216:ℚ), (-7091/2097152:ℚ)]

private def mixed_1110110 : ℚ := (51621/524288:ℚ)

private def form_1110110 : CornerBilinear := cornerBilinearOf 1 shift_1110110 mixed_1110110

private theorem check_1110110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110110) (cross:=mixed_1110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110110) (ps:=profiles) box_1110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt48 pt53 pt50 pt81 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw51,pw80,pw86,pw14] (by decide +kernel) (gx:=gap28Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_1110111 : RayRectangle := box_111011.half true true

private def box_11101110 : RayRectangle := box_1110111.half true false

private def pw352 := cornerPower qLo qHi (4068211/4194304:ℚ) (9527721365081,9527721365087) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (4058253/4194304:ℚ) (9490784030517,9490784030523) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (1961101/4194304:ℚ) (2997152701826,2997152701853) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (2223245/4194304:ℚ) (3656531319776,3656531319803) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw12,pw108,![pw352,pw353,pw354,pw355]⟩

private def pw356 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def shift_11101110 : Fin 3 → ℚ := ![(992633/1048576:ℚ), (-68127/4194304:ℚ), (10365/524288:ℚ)]

private def mixed_11101110 : ℚ := (12309/262144:ℚ)

private def form_11101110 : CornerBilinear := cornerBilinearOf 1 shift_11101110 mixed_11101110

private theorem check_11101110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101110) (cross:=mixed_11101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101110) (ps:=profiles) box_11101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt53 pt75 pt81 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw51,pw356,pw13] (by decide +kernel) (gx:=gap28Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_11101111 : RayRectangle := box_1110111.half true true

private def box_111011110 : RayRectangle := box_11101111.half false false

private def box_1110111100 : RayRectangle := box_111011110.half true false

private def pw357 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (4067601/4194304:ℚ) (9525457162101,9525457162107) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (4058863/4194304:ℚ) (9493045188418,9493045188425) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (1437423/4194304:ℚ) (1831778957624,1831778957648) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (1699567/4194304:ℚ) (2388828394033,2388828394059) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw357,pw108,![pw358,pw359,pw360,pw361]⟩

private def pw362 := cornerPower qLo qHi (33046229/33554432:ℚ) (9761013077652,9761013077656) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (33014059/33554432:ℚ) (9745956739856,9745956739861) (by decide +kernel)

private def pw364 := cornerPower qLo qHi (12042539/33554432:ℚ) (1970794028078,1970794028103) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (13091115/33554432:ℚ) (2249622886784,2249622886810) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw357,pw154,![pw362,pw363,pw364,pw365]⟩

private def gap42Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw79.cert.values.hi

private theorem gap42 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_separated pw79 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1110111100 : Fin 3 → ℚ := ![(1726115/2097152:ℚ), (512149/16777216:ℚ), (-14811/524288:ℚ)]

private def mixed_1110111100 : ℚ := (5613/32768:ℚ)

private def form_1110111100 : CornerBilinear := cornerBilinearOf 1 shift_1110111100 mixed_1110111100

private theorem check_1110111100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110111100) (cross:=mixed_1110111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110111100) (ps:=profiles) box_1110111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt75 pt78 pt83 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw70,pw232,pw93] (by decide +kernel) (gx:=gap42Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_1110111101 : RayRectangle := box_111011110.half true true

private def box_11101111010 : RayRectangle := box_1110111101.half false false

private def pw366 := cornerPower qLo qHi (5/16:ℚ) (1582545579396,1582545579418) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (1032699/1048576:ℚ) (9761078151623,9761078151628) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (1031685/1048576:ℚ) (9745891703109,9745891703113) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (310789/1048576:ℚ) (1455214388012,1455214388034) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (343557/1048576:ℚ) (1705789396457,1705789396481) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw366,pw154,![pw367,pw368,pw369,pw370]⟩

private def pw371 := cornerPower qLo qHi (33595203/33554432:ℚ) (10019265254567,10019265254570) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (33513661/33554432:ℚ) (9980748433745,9980748433748) (by decide +kernel)

private def pw373 := cornerPower qLo qHi (10444989/33554432:ℚ) (1572803936002,1572803936025) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw366,pw0,![pw371,pw372,pw373,pw373]⟩

private def gap43Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (5/16:ℚ) pw79.cert.values.hi

private theorem gap43 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((5/16:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_separated pw79 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11101111010 : Fin 3 → ℚ := ![(236183/524288:ℚ), (3625783/16777216:ℚ), (-113747/524288:ℚ)]

private def mixed_11101111010 : ℚ := (1115/2048:ℚ)

private def form_11101111010 : CornerBilinear := cornerBilinearOf 1 shift_11101111010 mixed_11101111010

private theorem check_11101111010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101111010) (cross:=mixed_11101111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101111010) (ps:=profiles) box_11101111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt78 pt80 pt85 pt86 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw63,pw70,pw328,pw81] (by decide +kernel) (gx:=gap43Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_11101111011 : RayRectangle := box_1110111101.half false true

private def pw374 := cornerPower qLo qHi (16798811/16777216:ℚ) (10020408718869,10020408718872) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (16755621/16777216:ℚ) (9979606641923,9979606641926) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (6269861/16777216:ℚ) (2101303511564,2101303511589) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw357,pw0,![pw374,pw375,pw376,pw376]⟩

private def gap44Cap : ℚ := cornerBlendUpper qHi (5/16:ℚ) (3/8:ℚ) pw328.cert.values.hi

private theorem gap44 : MomentBlendGap criticalQ ((5/16:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentBlendGap_rational_separated pw328 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11101111011 : Fin 3 → ℚ := ![(1128013/1048576:ℚ), (86887/4194304:ℚ), (-11757/524288:ℚ)]

private def mixed_11101111011 : ℚ := (-1279/16384:ℚ)

private def form_11101111011 : CornerBilinear := cornerBilinearOf 1 shift_11101111011 mixed_11101111011

private theorem check_11101111011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101111011) (cross:=mixed_11101111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101111011) (ps:=profiles) box_11101111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt85 pt86 pt84 pt87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw63,pw70,pw232,pw93] (by decide +kernel) (gx:=gap44Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private theorem check_1110111101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110111101 :=
  adaptiveCornerCheck_split box_1110111101 false check_11101111010 check_11101111011

private theorem check_111011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111011110 :=
  adaptiveCornerCheck_split box_111011110 true check_1110111100 check_1110111101

private def box_111011111 : RayRectangle := box_11101111.half false true

private def pw377 := cornerPower qLo qHi (4200281/4194304:ℚ) (10022595568921,10022595568924) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (4188327/4194304:ℚ) (9977423258624,9977423258627) (by decide +kernel)

private def pw379 := cornerPower qLo qHi (2091175/4194304:ℚ) (3318288451979,3318288452007) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw12,pw0,![pw377,pw378,pw379,pw379]⟩

private def gap45Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw232.cert.values.hi

private theorem gap45 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentBlendGap_rational_separated pw232 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111011111 : Fin 3 → ℚ := ![(1044231/1048576:ℚ), (7/1024:ℚ), (-1125/131072:ℚ)]

private def mixed_111011111 : ℚ := (127/65536:ℚ)

private def form_111011111 : CornerBilinear := cornerBilinearOf 1 shift_111011111 mixed_111011111

private theorem check_111011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111011111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111011111) (cross:=mixed_111011111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111011111) (ps:=profiles) box_111011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt83 pt87 pt82 pt88 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw63,pw70,pw48,pw97] (by decide +kernel) (gx:=gap45Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private theorem check_11101111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101111 :=
  adaptiveCornerCheck_split box_11101111 false check_111011110 check_111011111

private theorem check_1110111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110111 :=
  adaptiveCornerCheck_split box_1110111 true check_11101110 check_11101111

private theorem check_111011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111011 :=
  adaptiveCornerCheck_split box_111011 true check_1110110 check_1110111

private theorem check_11101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101 :=
  adaptiveCornerCheck_split box_11101 false check_111010 check_111011

private theorem check_1110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110 :=
  adaptiveCornerCheck_split box_1110 true check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def box_11110 : RayRectangle := box_1111.half true false

private def pw380 := cornerPower qLo qHi (15302889/16777216:ℚ) (8643434523386,8643434523398) (by decide +kernel)

private def pw381 := cornerPower qLo qHi (14057239/16777216:ℚ) (7555155217676,7555155217693) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (18251543/16777216:ℚ) (11428189599950,11428189599964) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw0,pw37,![pw380,pw381,pw381,pw382]⟩

private def gap46Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw48.cert.values.hi

private theorem gap46 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentBlendGap_rational_separated pw48 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw383 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (by decide +kernel)

private def shift_11110 : Fin 3 → ℚ := ![(3841249/4194304:ℚ), (-23797/8388608:ℚ), (155097/2097152:ℚ)]

private def mixed_11110 : ℚ := (-119403/2097152:ℚ)

private def form_11110 : CornerBilinear := cornerBilinearOf 1 shift_11110 mixed_11110

private theorem check_11110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11110) (cross:=mixed_11110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11110) (ps:=profiles) box_11110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt49 pt50 pt7 pt89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw27,pw50,pw383] (by decide +kernel) (gx:=gap46Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_11111 : RayRectangle := box_1111.half true true

private def box_111110 : RayRectangle := box_11111.half true false

private def pw384 := cornerPower qLo qHi (16328435/16777216:ℚ) (9579360930311,9579360930316) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (15128845/16777216:ℚ) (8488145199157,8488145199170) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (17225997/16777216:ℚ) (10427273312474,10427273312480) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw0,pw53,![pw384,pw385,pw385,pw386]⟩

private def pw387 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def shift_111110 : Fin 3 → ℚ := ![(7624835/8388608:ℚ), (173/524288:ℚ), (73121/1048576:ℚ)]

private def mixed_111110 : ℚ := (-50091/1048576:ℚ)

private def form_111110 : CornerBilinear := cornerBilinearOf 1 shift_111110 mixed_111110

private theorem check_111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111110) (cross:=mixed_111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111110) (ps:=profiles) box_111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt50 pt81 pt89 pt90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw80,pw62,pw387] (by decide +kernel) (gx:=gap46Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_111111 : RayRectangle := box_11111.half true true

private def box_1111110 : RayRectangle := box_111111.half false false

private def box_11111100 : RayRectangle := box_1111110.half true false

private def pw388 := cornerPower qLo qHi (32131403/33554432:ℚ) (9336211572968,9336211572975) (by decide +kernel)

private def pw389 := cornerPower qLo qHi (30783157/33554432:ℚ) (8722966006290,8722966006301) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (22394549/33554432:ℚ) (5268276801794,5268276801819) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (26588853/33554432:ℚ) (6915746758338,6915746758358) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw37,pw53,![pw388,pw389,pw390,pw391]⟩

private def pw392 := cornerPower qLo qHi (16574275/16777216:ℚ) (9808958782664,9808958782668) (by decide +kernel)

private def pw393 := cornerPower qLo qHi (15931581/16777216:ℚ) (9212979941297,9212979941305) (by decide +kernel)

private def pw394 := cornerPower qLo qHi (11737277/16777216:ℚ) (5676609755751,5676609755775) (by decide +kernel)

private def pw395 := cornerPower qLo qHi (12785853/16777216:ℚ) (6501146834455,6501146834477) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw37,pw108,![pw392,pw393,pw394,pw395]⟩

private def shift_11111100 : Fin 3 → ℚ := ![(3800227/4194304:ℚ), (34051/8388608:ℚ), (36593/524288:ℚ)]

private def mixed_11111100 : ℚ := (-13919/262144:ℚ)

private def form_11111100 : CornerBilinear := cornerBilinearOf 1 shift_11111100 mixed_11111100

private theorem check_11111100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11111100) (cross:=mixed_11111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11111100) (ps:=profiles) box_11111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt81 pt82 pt91 pt92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw51,pw35,pw33] (by decide +kernel) (gx:=gap5Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_11111101 : RayRectangle := box_1111110.half true true

private def box_111111010 : RayRectangle := box_11111101.half false false

private def pw396 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (16429089/16777216:ℚ) (9673122236250,9673122236256) (by decide +kernel)

private def pw398 := cornerPower qLo qHi (16076767/16777216:ℚ) (9346405663762,9346405663769) (by decide +kernel)

private def pw399 := cornerPower qLo qHi (9785311/16777216:ℚ) (4254891976793,4254891976820) (by decide +kernel)

private def pw400 := cornerPower qLo qHi (10833887/16777216:ℚ) (4999875672322,4999875672348) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw396,pw108,![pw397,pw398,pw399,pw400]⟩

private def pw401 := cornerPower qLo qHi (8462861/8388608:ℚ) (10140658064433,10140658064437) (by decide +kernel)

private def pw402 := cornerPower qLo qHi (8314355/8388608:ℚ) (9860068370783,9860068370787) (by decide +kernel)

private def pw403 := cornerPower qLo qHi (5168627/8388608:ℚ) (4641507685773,4641507685800) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw396,pw0,![pw401,pw402,pw403,pw403]⟩

private def gap47Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw48.cert.values.hi

private theorem gap47 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap47Cap:ℝ) :=
  momentBlendGap_rational_separated pw48 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111111010 : Fin 3 → ℚ := ![(208813/524288:ℚ), (640941/2097152:ℚ), (-32645/131072:ℚ)]

private def mixed_111111010 : ℚ := (31647/65536:ℚ)

private def form_111111010 : CornerBilinear := cornerBilinearOf 1 shift_111111010 mixed_111111010

private theorem check_111111010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111111010) (cross:=mixed_111111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111111010) (ps:=profiles) box_111111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt82 pt88 pt93 pt94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw63,pw70,pw14,pw29] (by decide +kernel) (gx:=gap47Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_111111011 : RayRectangle := box_11111101.half false true

private def pw404 := cornerPower qLo qHi (34108297/33554432:ℚ) (10262881448908,10262881448912) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (33000567/33554432:ℚ) (9739644711181,9739644711186) (by decide +kernel)

private def pw406 := cornerPower qLo qHi (24611959/33554432:ℚ) (6118686039013,6118686039036) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw37,pw0,![pw404,pw405,pw406,pw406]⟩

private def gap48Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (3/4:ℚ) pw14.cert.values.hi

private theorem gap48 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap48Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111111011 : Fin 3 → ℚ := ![(1303995/2097152:ℚ), (2783813/16777216:ℚ), (-112285/1048576:ℚ)]

private def mixed_111111011 : ℚ := (33519/131072:ℚ)

private def form_111111011 : CornerBilinear := cornerBilinearOf 1 shift_111111011 mixed_111111011

private theorem check_111111011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111111011) (cross:=mixed_111111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111111011) (ps:=profiles) box_111111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt93 pt94 pt92 pt95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw63,pw70,pw26,pw34] (by decide +kernel) (gx:=gap48Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private theorem check_11111101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11111101 :=
  adaptiveCornerCheck_split box_11111101 false check_111111010 check_111111011

private theorem check_1111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1111110 :=
  adaptiveCornerCheck_split box_1111110 true check_11111100 check_11111101

private def box_1111111 : RayRectangle := box_111111.half false true

private def pt96 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw66,pw65,pw65,pw65]⟩

private def gap49Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw26.cert.values.hi

private theorem gap49 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap49Cap:ℝ) :=
  momentBlendGap_rational_separated pw26 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1111111 : Fin 3 → ℚ := ![(4142093/4194304:ℚ), (-21239/262144:ℚ), (161541/1048576:ℚ)]

private def mixed_1111111 : ℚ := (-8451/65536:ℚ)

private def form_1111111 : CornerBilinear := cornerBilinearOf 1 shift_1111111 mixed_1111111

private theorem check_1111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111111) (cross:=mixed_1111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111111) (ps:=profiles) box_1111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt91 pt95 pt90 pt96 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw64,pw70,pw51,pw63] (by decide +kernel) (gx:=gap49Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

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

def weights : Fin 10 → Fin 4 → ℚ := ![![(47/100:ℚ), (731/1600:ℚ), (69/1600:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (47/100:ℚ), (3/100:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (47/100:ℚ), (69/1600:ℚ), (27/1600:ℚ)], ![(303/640:ℚ), (303/640:ℚ), (69/1600:ℚ), (1/100:ℚ)], ![(773/1600:ℚ), (71/160:ℚ), (69/1600:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (71/160:ℚ), (29/800:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (71/160:ℚ), (69/1600:ℚ), (37/1600:ℚ)], ![(49/100:ℚ), (9/20:ℚ), (3/100:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (731/1600:ℚ), (69/1600:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (49/100:ℚ), (1/100:ℚ), (1/100:ℚ)]]

def coeffs : Fin 10 → Fin 3 → ℚ := ![![(36513321/500000000:ℚ), (230244219/500000000:ℚ), (11662123/25000000:ℚ)], ![(2396527/40000000:ℚ), (468791451/1000000000:ℚ), (235647687/500000000:ℚ)], ![(14979571/250000000:ℚ), (468340697/1000000000:ℚ), (471741019/1000000000:ℚ)], ![(53057907/1000000000:ℚ), (117912803/250000000:ℚ), (475290881/1000000000:ℚ)], ![(18271309/250000000:ℚ), (57558113/125000000:ℚ), (23322493/50000000:ℚ)], ![(33076793/500000000:ℚ), (116590201/250000000:ℚ), (46748561/100000000:ℚ)], ![(13230907/200000000:ℚ), (461680859/1000000000:ℚ), (236082303/500000000:ℚ)], ![(29972379/500000000:ℚ), (234841369/500000000:ℚ), (58796563/125000000:ℚ)], ![(26527117/500000000:ℚ), (18591521/40000000:ℚ), (482157741/1000000000:ℚ)], ![(19989949/1000000000:ℚ), (489867571/1000000000:ℚ), (6126781/12500000:ℚ)]]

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


end HlawkaSeamThinStrip111010Chart1
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaSeamThinStrip100100Chart1

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(283/640:ℚ), (283/640:ℚ), (137/1600:ℚ), (3/100:ℚ)],![(28598917/250000000:ℚ), (111201299/250000000:ℚ), (13774973/31250000:ℚ)]⟩,
  ⟨![(1479/3200:ℚ), (283/640:ℚ), (137/1600:ℚ), (1/100:ℚ)],![(2974217/31250000:ℚ), (2219657/5000000:ℚ), (57611707/125000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (663/1600:ℚ), (137/1600:ℚ), (3/100:ℚ)],![(57330811/500000000:ℚ), (213102817/500000000:ℚ), (57391593/125000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (139/320:ℚ), (137/1600:ℚ), (1/100:ℚ)],![(595177/6250000:ℚ), (438460697/1000000000:ℚ), (466310983/1000000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (283/640:ℚ), (37/640:ℚ), (3/100:ℚ)],![(87418789/1000000000:ℚ), (90151639/200000000:ℚ), (57727877/125000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (283/640:ℚ), (249/3200:ℚ), (1/100:ℚ)],![(87445589/1000000000:ℚ), (444817309/1000000000:ℚ), (233868551/500000000:ℚ)]⟩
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

private def pw1 := cornerPower qLo qHi (1150787/33554432:ℚ) (47689013685,47689013689) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (65958077/33554432:ℚ) (29188728158981,29188728159195) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw2,pw1]⟩

private def pw3 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (10714143/33554432:ℚ) (1637523547175,1637523547198) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (22840289/33554432:ℚ) (5435440095665,5435440095690) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (44268575/33554432:ℚ) (15514698615554,15514698615603) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (87871/16777216:ℚ) (2426049861,2426049864) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (33466561/16777216:ℚ) (29875576322498,29875576322721) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw7,pw7,pw7,pw8]⟩

private def pw9 := cornerPower qLo qHi (19293089/33554432:ℚ) (4159654278058,4159654278085) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (14261343/33554432:ℚ) (2576585925537,2576585925564) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (47815775/33554432:ℚ) (17530770503661,17530770503731) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw9,pw10,pw10,pw11]⟩

private def gap0Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw12 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def gap1Cap : ℚ := 4*(pw12.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw12 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw13 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def pw14 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def pw15 := cornerPower (2-qHi) (2-qLo) (32/63:ℚ) (7549181744902,7549181744960) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (by decide +kernel)

private def shift_0 : Fin 3 → ℚ := ![(12487743/16777216:ℚ), (55425/524288:ℚ), (2572155/33554432:ℚ)]

private def mixed_0 : ℚ := (-7252417/33554432:ℚ)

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

private def pw17 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw18 := cornerPower qLo qHi (7201635/16777216:ℚ) (2617345418221,2617345418247) (by decide +kernel)

private def pw19 := cornerPower qLo qHi (13769885/16777216:ℚ) (7311840825118,7311840825137) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (19784547/16777216:ℚ) (12986531264888,12986531264914) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw17,![pw18,pw19,pw20,pw18]⟩

private def pw21 := cornerPower qLo qHi (13611601/33554432:ℚ) (2393024877347,2393024877373) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (19942831/33554432:ℚ) (4383863140396,4383863140424) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw21,pw22,pw21,pw22]⟩

private def pw23 := cornerPower qLo qHi (17619875/33554432:ℚ) (3602561361066,3602561361094) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (24323165/33554432:ℚ) (6005283267473,6005283267497) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (9231267/33554432:ℚ) (1293143198609,1293143198630) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (15934557/33554432:ℚ) (3071902589579,3071902589606) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw3,pw17,![pw23,pw24,pw25,pw26]⟩

private def pw27 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def gap2Cap : ℚ := 4*(pw27.cert.values.hi)

private theorem gap2 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_uniform pw27 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw28 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def pw29 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def pw30 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def pw31 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def shift_1000 : Fin 3 → ℚ := ![(6939879/8388608:ℚ), (3165615/16777216:ℚ), (93015/2097152:ℚ)]

private def mixed_1000 : ℚ := (-319147/4194304:ℚ)

private def form_1000 : CornerBilinear := cornerBilinearOf 1 shift_1000 mixed_1000

private theorem check_1000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1000) (cross:=mixed_1000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1000) (ps:=profiles) box_1000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw28,pw29,pw30,pw31] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_1001 : RayRectangle := box_100.half true true

private def box_10010 : RayRectangle := box_1001.half false false

private def pw32 := cornerPower qLo qHi (294789/524288:ℚ) (4014823214639,4014823214667) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (491643/524288:ℚ) (9031247740259,9031247740268) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (556933/524288:ℚ) (11004704256275,11004704256285) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw0,pw12,![pw32,pw33,pw34,pw32]⟩

private def pw35 := cornerPower qLo qHi (7977053/16777216:ℚ) (3077877986588,3077877986616) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (12994467/16777216:ℚ) (6670068618149,6670068618170) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (12171357/16777216:ℚ) (6012934986557,6012934986581) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (411555/16777216:ℚ) (28038033040,28038033044) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw12,pw17,![pw35,pw36,pw37,pw38]⟩

private def pw39 := cornerPower qLo qHi (19823655/33554432:ℚ) (4342413801673,4342413801700) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (30507993/33554432:ℚ) (8599705684259,8599705684271) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (3046439/33554432:ℚ) (223119015814,223119015822) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw12,pw12,![pw39,pw40,pw39,pw41]⟩

private def pw42 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw42.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw42 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw43 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap4Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw43.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw44 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw45 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (by decide +kernel)

private def pw46 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def shift_10010 : Fin 3 → ℚ := ![(6244095/8388608:ℚ), (1274073/8388608:ℚ), (28701/131072:ℚ)]

private def mixed_10010 : ℚ := (593677/2097152:ℚ)

private def form_10010 : CornerBilinear := cornerBilinearOf 1 shift_10010 mixed_10010

private theorem check_10010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010) (cross:=mixed_10010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010) (ps:=profiles) box_10010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt7 pt8 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw13,pw44,pw45,pw46] (by decide +kernel) (gx:=gap3Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_10011 : RayRectangle := box_1001.half false true

private def pw47 := cornerPower qLo qHi (21787067/33554432:ℚ) (5043575235742,5043575235769) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (28544581/33554432:ℚ) (7739164467895,7739164467911) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (5009851/33554432:ℚ) (490839739014,490839739027) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (11767365/33554432:ℚ) (1899897002850,1899897002874) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw3,pw12,![pw47,pw48,pw49,pw50]⟩

private def gap5Cap : ℚ := 4*(pw17.cert.values.hi)

private theorem gap5 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_uniform pw17 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw51 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def pw52 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def pw53 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def shift_10011 : Fin 3 → ℚ := ![(3510241/4194304:ℚ), (3324533/16777216:ℚ), (3389/524288:ℚ)]

private def mixed_10011 : ℚ := (-297643/2097152:ℚ)

private def form_10011 : CornerBilinear := cornerBilinearOf 1 shift_10011 mixed_10011

private theorem check_10011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011) (cross:=mixed_10011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011) (ps:=profiles) box_10011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt9 pt6 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw51,pw52,pw53,pw42] (by decide +kernel) (gx:=gap5Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private theorem check_1001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1001 :=
  adaptiveCornerCheck_split box_1001 false check_10010 check_10011

private theorem check_100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100 :=
  adaptiveCornerCheck_split box_100 true check_1000 check_1001

private def box_101 : RayRectangle := box_10.half false true

private def box_1010 : RayRectangle := box_101.half true false

private def pw54 := cornerPower qLo qHi (23768391/33554432:ℚ) (5789641780439,5789641780463) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (18174649/33554432:ℚ) (3783990769944,3783990769972) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (43340473/33554432:ℚ) (15002328957729,15002328957773) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw0,pw17,![pw54,pw55,pw55,pw56]⟩

private def gap6Cap : ℚ := 4*(pw12.cert.values.hi)

private theorem gap6 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_uniform pw12 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw57 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def pw58 := cornerPower (2-qHi) (2-qLo) (16/23:ℚ) (8601750288023,8601750288059) (by decide +kernel)

private def shift_1010 : Fin 3 → ℚ := ![(693483/1048576:ℚ), (3165615/16777216:ℚ), (93015/2097152:ℚ)]

private def mixed_1010 : ℚ := (-116757/1048576:ℚ)

private def form_1010 : CornerBilinear := cornerBilinearOf 1 shift_1010 mixed_1010

private theorem check_1010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010) (cross:=mixed_1010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010) (ps:=profiles) box_1010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt6 pt3 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw57,pw53,pw46,pw58] (by decide +kernel) (gx:=gap6Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_1011 : RayRectangle := box_101.half true true

private def box_10110 : RayRectangle := box_1011.half false false

private def pw59 := cornerPower qLo qHi (10722777/16777216:ℚ) (4918846667672,4918846667699) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (10248743/16777216:ℚ) (4578675834978,4578675835005) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (1860135/16777216:ℚ) (306254697932,306254697942) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (14443047/16777216:ℚ) (7886433426077,7886433426092) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw12,pw17,![pw59,pw60,pw61,pw62]⟩

private def pw63 := cornerPower qLo qHi (25959265/33554432:ℚ) (6658003858376,6658003858398) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (24372383/33554432:ℚ) (6024554666721,6024554666745) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (7595167/33554432:ℚ) (949209947315,949209947333) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw12,pw12,![pw63,pw64,pw65,pw64]⟩

private def gap7Cap : ℚ := 4*(pw17.cert.values.hi)

private theorem gap7 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_uniform pw17 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw66 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def pw67 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw68 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def shift_10110 : Fin 3 → ℚ := ![(613681/1048576:ℚ), (3324533/16777216:ℚ), (3389/524288:ℚ)]

private def mixed_10110 : ℚ := (-346519/2097152:ℚ)

private def form_10110 : CornerBilinear := cornerBilinearOf 1 shift_10110 mixed_10110

private theorem check_10110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10110) (cross:=mixed_10110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10110) (ps:=profiles) box_10110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt10 pt12 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw66,pw67,pw68,pw67] (by decide +kernel) (gx:=gap7Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_10111 : RayRectangle := box_1011.half false true

private def pw69 := cornerPower qLo qHi (7051579/8388608:ℚ) (7594308603166,7594308603183) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (5531333/8388608:ℚ) (5168250209391,5168250209417) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (9725637/8388608:ℚ) (12641517732154,12641517732177) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw0,pw12,![pw69,pw70,pw70,pw71]⟩

private def gap8Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw42.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw42 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw72 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (by decide +kernel)

private def shift_10111 : Fin 3 → ℚ := ![(5989985/8388608:ℚ), (560999/4194304:ℚ), (-395193/4194304:ℚ)]

private def mixed_10111 : ℚ := (37893/1048576:ℚ)

private def form_10111 : CornerBilinear := cornerBilinearOf 1 shift_10111 mixed_10111

private theorem check_10111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10111) (cross:=mixed_10111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10111) (ps:=profiles) box_10111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt13 pt11 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw53,pw14,pw72] (by decide +kernel) (gx:=gap8Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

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

private def pw73 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (22878493/33554432:ℚ) (5449857042996,5449857043021) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (35841763/33554432:ℚ) (11101776743840,11101776743851) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (31267101/33554432:ℚ) (8941316000197,8941316000207) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw0,pw73,![pw74,pw75,pw76,pw74]⟩

private def pw77 := cornerPower qLo qHi (24645867/33554432:ℚ) (6132052242974,6132052242997) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (34074389/33554432:ℚ) (10246715391026,10246715391030) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (16257259/33554432:ℚ) (3171087550018,3171087550045) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (7868651/33554432:ℚ) (1003949782278,1003949782296) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw12,pw73,![pw77,pw78,pw79,pw80]⟩

private def gap9Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw42.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw42 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw81 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def pw82 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def shift_11000 : Fin 3 → ℚ := ![(9051879/8388608:ℚ), (907657/2097152:ℚ), (-1438123/4194304:ℚ)]

private def mixed_11000 : ℚ := (-810215/2097152:ℚ)

private def form_11000 : CornerBilinear := cornerBilinearOf 1 shift_11000 mixed_11000

private theorem check_11000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000) (cross:=mixed_11000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000) (ps:=profiles) box_11000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt15 pt9 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw53,pw81,pw82,pw14] (by decide +kernel) (gx:=gap3Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_11001 : RayRectangle := box_1100.half true true

private def pw83 := cornerPower qLo qHi (6744595/8388608:ℚ) (7077015134557,7077015134576) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (10032621/8388608:ℚ) (13279766152196,13279766152224) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw83,pw84,pw83,pw83]⟩

private def pw85 := cornerPower qLo qHi (29339667/33554432:ℚ) (8083604718218,8083604718233) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (37769197/33554432:ℚ) (12062791768295,12062791768313) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (12562451/33554432:ℚ) (2107343419461,2107343419486) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw12,pw0,![pw85,pw86,pw87,pw87]⟩

private def gap10Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw53.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw53 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw88 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (by decide +kernel)

private def pw89 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def shift_11001 : Fin 3 → ℚ := ![(8402973/8388608:ℚ), (3113557/8388608:ℚ), (-1093409/4194304:ℚ)]

private def mixed_11001 : ℚ := (-593913/2097152:ℚ)

private def form_11001 : CornerBilinear := cornerBilinearOf 1 shift_11001 mixed_11001

private theorem check_11001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11001) (cross:=mixed_11001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11001) (ps:=profiles) box_11001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt17 pt16 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw67,pw88,pw52,pw89] (by decide +kernel) (gx:=gap3Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_1100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1100 :=
  adaptiveCornerCheck_split box_1100 true check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half false true

private def box_11010 : RayRectangle := box_1101.half true false

private def box_110100 : RayRectangle := box_11010.half false false

private def pw90 := cornerPower qLo qHi (20944149/33554432:ℚ) (4737819453545,4737819453572) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (29387499/33554432:ℚ) (8104502221777,8104502221792) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (12555541/33554432:ℚ) (2105506508552,2105506508577) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (4221675/33554432:ℚ) (374208444626,374208444638) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw17,pw12,![pw90,pw91,pw92,pw93]⟩

private def pw94 := cornerPower qLo qHi (12906321/16777216:ℚ) (6598498765588,6598498765609) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (16453807/16777216:ℚ) (9696199086969,9696199086974) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (4517713/16777216:ℚ) (1249931960061,1249931960082) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (323409/16777216:ℚ) (19135523850,19135523854) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw17,pw73,![pw94,pw95,pw96,pw97]⟩

private def gap11Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw43.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw98 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def shift_110100 : Fin 3 → ℚ := ![(791593/1048576:ℚ), (4542121/16777216:ℚ), (-360235/2097152:ℚ)]

private def mixed_110100 : ℚ := (-46281/1048576:ℚ)

private def form_110100 : CornerBilinear := cornerBilinearOf 1 shift_110100 mixed_110100

private theorem check_110100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110100) (cross:=mixed_110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110100) (ps:=profiles) box_110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt16 pt19 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw66,pw98,pw13,pw43] (by decide +kernel) (gx:=gap11Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_110101 : RayRectangle := box_11010.half false true

private def box_1101010 : RayRectangle := box_110101.half false false

private def pw99 := cornerPower qLo qHi (21048127/33554432:ℚ) (4775153577090,4775153577116) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (29283521/33554432:ℚ) (8059100294666,8059100294681) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (8465215/33554432:ℚ) (1127236568479,1127236568498) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (8312001/33554432:ℚ) (1095071567630,1095071567650) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw27,pw12,![pw99,pw100,pw101,pw102]⟩

private def pw103 := cornerPower qLo qHi (13188793/16777216:ℚ) (6828855005215,6828855005236) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (16171335/16777216:ℚ) (9433693764064,9433693764071) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (2703033/16777216:ℚ) (553774665243,553774665257) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (1491271/16777216:ℚ) (215747389783,215747389791) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw27,pw73,![pw103,pw104,pw105,pw106]⟩

private def pw107 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw108 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap12Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw108.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw108 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw109 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw110 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def shift_1101010 : Fin 3 → ℚ := ![(1457553/1048576:ℚ), (7205961/16777216:ℚ), (-1596121/4194304:ℚ)]

private def mixed_1101010 : ℚ := (-230483/262144:ℚ)

private def form_1101010 : CornerBilinear := cornerBilinearOf 1 shift_1101010 mixed_1101010

private theorem check_1101010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1101010) (cross:=mixed_1101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1101010) (ps:=profiles) box_1101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt20 pt21 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw89,pw109,pw110,pw43] (by decide +kernel) (gx:=gap12Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_1101011 : RayRectangle := box_110101.half false true

private def pw111 := cornerPower qLo qHi (26758603/33554432:ℚ) (6985856397343,6985856397363) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (31961653/33554432:ℚ) (9258157117661,9258157117669) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (1592779/33554432:ℚ) (79827505171,79827505176) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (6795829/33554432:ℚ) (795823389503,795823389519) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw3,pw73,![pw111,pw112,pw113,pw114]⟩

private def gap13Cap : ℚ := 4*(pw107.cert.values.hi)

private theorem gap13 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_uniform pw107 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_1101011 : Fin 3 → ℚ := ![(321183/1048576:ℚ), (4933221/16777216:ℚ), (-48577/262144:ℚ)]

private def mixed_1101011 : ℚ := (357923/524288:ℚ)

private def form_1101011 : CornerBilinear := cornerBilinearOf 1 shift_1101011 mixed_1101011

private theorem check_1101011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1101011) (cross:=mixed_1101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1101011) (ps:=profiles) box_1101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt22 pt10 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw89,pw44,pw68,pw110] (by decide +kernel) (gx:=gap13Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private theorem check_110101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110101 :=
  adaptiveCornerCheck_split box_110101 false check_1101010 check_1101011

private theorem check_11010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11010 :=
  adaptiveCornerCheck_split box_11010 false check_110100 check_110101

private def box_11011 : RayRectangle := box_1101.half true true

private def box_110110 : RayRectangle := box_11011.half false false

private def pw115 := cornerPower qLo qHi (30890525/33554432:ℚ) (8771237137851,8771237137862) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (36218339/33554432:ℚ) (11287217574985,11287217574998) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (5724701/33554432:ℚ) (606391943449,606391943463) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw17,pw0,![pw115,pw116,pw117,pw117]⟩

private def pw118 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private def shift_110110 : Fin 3 → ℚ := ![(2089889/2097152:ℚ), (6183697/16777216:ℚ), (-633831/2097152:ℚ)]

private def mixed_110110 : ℚ := (-384083/1048576:ℚ)

private def form_110110 : CornerBilinear := cornerBilinearOf 1 shift_110110 mixed_110110

private theorem check_110110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110110) (cross:=mixed_110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110110) (ps:=profiles) box_110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt18 pt20 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw52,pw118,pw42,pw110] (by decide +kernel) (gx:=gap11Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_110111 : RayRectangle := box_11011.half false true

private def box_1101110 : RayRectangle := box_110111.half false false

private def pw119 := cornerPower qLo qHi (15949203/16777216:ℚ) (9229136761595,9229136761603) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (17605229/16777216:ℚ) (10793448927208,10793448927217) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (1269139/16777216:ℚ) (167079464873,167079464881) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw27,pw0,![pw119,pw120,pw121,pw121]⟩

private def pw122 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def shift_1101110 : Fin 3 → ℚ := ![(2861019/2097152:ℚ), (7725957/16777216:ℚ), (-1769453/4194304:ℚ)]

private def mixed_1101110 : ℚ := (-442937/524288:ℚ)

private def form_1101110 : CornerBilinear := cornerBilinearOf 1 shift_1101110 mixed_1101110

private theorem check_1101110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1101110) (cross:=mixed_1101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1101110) (ps:=profiles) box_1101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt24 pt22 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw44,pw81,pw68,pw122] (by decide +kernel) (gx:=gap12Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_1101111 : RayRectangle := box_110111.half false true

private def box_11011110 : RayRectangle := box_1101111.half true false

private def box_110111100 : RayRectangle := box_11011110.half false false

private def pw123 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (28866947/33554432:ℚ) (7878149669322,7878149669337) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (34047613/33554432:ℚ) (10233956249665,10233956249670) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (3701123/33554432:ℚ) (303760256432,303760256442) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (493181/33554432:ℚ) (12450024104,12450024108) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw27,pw123,![pw124,pw125,pw126,pw127]⟩

private def pw128 := cornerPower qLo qHi (26392727/33554432:ℚ) (6835068834185,6835068834205) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (32327529/33554432:ℚ) (9426695022088,9426695022094) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (3324055/33554432:ℚ) (256193538886,256193538895) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (5064553/33554432:ℚ) (499361311904,499361311917) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw107,pw73,![pw128,pw129,pw130,pw131]⟩

private def pw132 := cornerPower qLo qHi (14675171/16777216:ℚ) (8088266833144,8088266833158) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (16782109/16777216:ℚ) (10004622866520,10004622866523) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (1043683/16777216:ℚ) (122544956177,122544956184) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (1053469/16777216:ℚ) (124371116439,124371116446) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw107,pw123,![pw132,pw133,pw134,pw135]⟩

private def pw136 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw137 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap14Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw137.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw137 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap15Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw53.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw53 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw138 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def shift_110111100 : Fin 3 → ℚ := ![(3842959/1048576:ℚ), (5462281/8388608:ℚ), (-1328717/2097152:ℚ)]

private def mixed_110111100 : ℚ := (-234127/65536:ℚ)

private def form_110111100 : CornerBilinear := cornerBilinearOf 1 shift_110111100 mixed_110111100

private theorem check_110111100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110111100) (cross:=mixed_110111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110111100) (ps:=profiles) box_110111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt26 pt27 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw67,pw98,pw122,pw138] (by decide +kernel) (gx:=gap14Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_110111101 : RayRectangle := box_11011110.half false true

private def pw139 := cornerPower qLo qHi (29679227/33554432:ℚ) (8232386815071,8232386815084) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (33235333/33554432:ℚ) (9849691588156,9849691588160) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (319099/33554432:ℚ) (6244304401,6244304404) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (3875205/33554432:ℚ) (326714678250,326714678260) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw3,pw123,![pw139,pw140,pw141,pw142]⟩

private def gap16Cap : ℚ := 4*(pw136.cert.values.hi)

private theorem gap16 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_uniform pw136 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw143 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw144 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def shift_110111101 : Fin 3 → ℚ := ![(230377/524288:ℚ), (7542357/16777216:ℚ), (-51467/131072:ℚ)]

private def mixed_110111101 : ℚ := (36991/131072:ℚ)

private def form_110111101 : CornerBilinear := cornerBilinearOf 1 shift_110111101 mixed_110111101

private theorem check_110111101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110111101) (cross:=mixed_110111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110111101) (ps:=profiles) box_110111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt28 pt23 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw143,pw98,pw108,pw144] (by decide +kernel) (gx:=gap16Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_11011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11011110 :=
  adaptiveCornerCheck_split box_11011110 false check_110111100 check_110111101

private def box_11011111 : RayRectangle := box_1101111.half true true

private def box_110111110 : RayRectangle := box_11011111.half false false

private def pw145 := cornerPower qLo qHi (32545337/33554432:ℚ) (9527558502869,9527558502875) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (34563527/33554432:ℚ) (10480827028161,10480827028167) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (1088057/33554432:ℚ) (43635014329,43635014334) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw107,pw0,![pw145,pw146,pw147,pw147]⟩

private def gap17Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw67.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw67 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw148 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def shift_110111110 : Fin 3 → ℚ := ![(1709933/1048576:ℚ), (2613299/4194304:ℚ), (-1261379/2097152:ℚ)]

private def mixed_110111110 : ℚ := (-10221/8192:ℚ)

private def form_110111110 : CornerBilinear := cornerBilinearOf 1 shift_110111110 mixed_110111110

private theorem check_110111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110111110) (cross:=mixed_110111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110111110) (ps:=profiles) box_110111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt25 pt28 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw109,pw82,pw108,pw148] (by decide +kernel) (gx:=gap14Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_110111111 : RayRectangle := box_11011111.half false true

private def pw149 := cornerPower qLo qHi (16447467/16777216:ℚ) (9690278095646,9690278095651) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (17106965/16777216:ℚ) (10313303548310,10313303548315) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (329749/16777216:ℚ) (19733484821,19733484825) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw149,pw150,pw151,pw151]⟩

private def shift_110111111 : Fin 3 → ℚ := ![(864675/1048576:ℚ), (4803969/8388608:ℚ), (-1118555/2097152:ℚ)]

private def mixed_110111111 : ℚ := (-2589/16384:ℚ)

private def form_110111111 : CornerBilinear := cornerBilinearOf 1 shift_110111111 mixed_110111111

private theorem check_110111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110111111) (cross:=mixed_110111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110111111) (ps:=profiles) box_110111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt30 pt29 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw109,pw98,pw137,pw108] (by decide +kernel) (gx:=gap16Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private theorem check_11011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11011111 :=
  adaptiveCornerCheck_split box_11011111 false check_110111110 check_110111111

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

private def pw152 := cornerPower qLo qHi (24248359/33554432:ℚ) (5976036502566,5976036502589) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (26083289/33554432:ℚ) (6708491190570,6708491190591) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (917465/33554432:ℚ) (33300396565,33300396569) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (17694681/33554432:ℚ) (3626833196545,3626833196573) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw17,pw12,![pw152,pw153,pw154,pw155]⟩

private def pw156 := cornerPower qLo qHi (28913625/33554432:ℚ) (7898350066380,7898350066396) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (29806631/33554432:ℚ) (8288468343912,8288468343926) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (4640807/33554432:ℚ) (434779790554,434779790566) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (13029415/33554432:ℚ) (2232841116961,2232841116986) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw17,pw73,![pw156,pw157,pw158,pw159]⟩

private def shift_111000 : Fin 3 → ℚ := ![(140059/524288:ℚ), (4933221/16777216:ℚ), (-48577/262144:ℚ)]

private def mixed_111000 : ℚ := (153135/524288:ℚ)

private def form_111000 : CornerBilinear := cornerBilinearOf 1 shift_111000 mixed_111000

private theorem check_111000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111000) (cross:=mixed_111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111000) (ps:=profiles) box_111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt23 pt32 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw67,pw44,pw138,pw28] (by decide +kernel) (gx:=gap2Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_111001 : RayRectangle := box_11100.half false true

private def pw160 := cornerPower qLo qHi (30379405/33554432:ℚ) (8542326634558,8542326634570) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (28340851/33554432:ℚ) (7651799778394,7651799778411) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (11563635/33554432:ℚ) (1848027184223,1848027184247) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (19952243/33554432:ℚ) (4387142817054,4387142817081) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw12,pw73,![pw160,pw161,pw162,pw163]⟩

private def shift_111001 : Fin 3 → ℚ := ![(996573/2097152:ℚ), (4060547/16777216:ℚ), (-89511/524288:ℚ)]

private def mixed_111001 : ℚ := (122563/524288:ℚ)

private def form_111001 : CornerBilinear := cornerBilinearOf 1 shift_111001 mixed_111001

private theorem check_111001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111001) (cross:=mixed_111001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111001) (ps:=profiles) box_111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt33 pt13 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw143,pw143,pw110,pw53] (by decide +kernel) (gx:=gap4Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private theorem check_11100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11100 :=
  adaptiveCornerCheck_split box_11100 false check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half true true

private def box_111010 : RayRectangle := box_11101.half false false

private def box_1110100 : RayRectangle := box_111010.half false false

private def box_11101000 : RayRectangle := box_1110100.half true false

private def pw164 := cornerPower qLo qHi (6982719/8388608:ℚ) (7477104177595,7477104177613) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (7697345/8388608:ℚ) (8725761094332,8725761094343) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (357313/8388608:ℚ) (67233432104,67233432109) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (2454465/8388608:ℚ) (1425781974130,1425781974152) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw27,pw73,![pw164,pw165,pw166,pw167]⟩

private def pw168 := cornerPower qLo qHi (15242811/16777216:ℚ) (8589713022754,8589713022766) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (16214469/16777216:ℚ) (9473606654397,9473606654403) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (1534405/16777216:ℚ) (225721447370,225721447379) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (3631557/16777216:ℚ) (884282599392,884282599409) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw27,pw123,![pw168,pw169,pw170,pw171]⟩

private def gap18Cap : ℚ := 4*(pw107.cert.values.hi)

private theorem gap18 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_uniform pw107 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw172 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def shift_11101000 : Fin 3 → ℚ := ![(-1270389/2097152:ℚ), (7542357/16777216:ℚ), (-51467/131072:ℚ)]

private def mixed_11101000 : ℚ := (182939/131072:ℚ)

private def form_11101000 : CornerBilinear := cornerBilinearOf 1 shift_11101000 mixed_11101000

private theorem check_11101000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101000) (cross:=mixed_11101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101000) (ps:=profiles) box_11101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt29 pt35 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw52,pw109,pw148,pw172] (by decide +kernel) (gx:=gap18Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_11101001 : RayRectangle := box_1110100.half true true

private def box_111010010 : RayRectangle := box_11101001.half false false

private def box_1110100100 : RayRectangle := box_111010010.half true false

private def pw173 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (1965461/2097152:ℚ) (9023162383591,9023162383600) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (2097771/2097152:ℚ) (10004678614050,10004678614053) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (619/2097152:ℚ) (25420180,25420183) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (131691/2097152:ℚ) (124382156613,124382156619) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw3,pw173,![pw174,pw175,pw176,pw177]⟩

private def pw178 := cornerPower qLo qHi (7588063/8388608:ℚ) (8530228451278,8530228451290) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (8140577/8388608:ℚ) (9535434136474,9535434136480) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (276257/8388608:ℚ) (44718647791,44718647796) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (1324833/8388608:ℚ) (536546007382,536546007395) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw107,pw123,![pw178,pw179,pw180,pw181]⟩

private def pw182 := cornerPower qLo qHi (31834969/33554432:ℚ) (9200063016928,9200063016936) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (33176743/33554432:ℚ) (9822184726191,9822184726195) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (1719463/33554432:ℚ) (90122338579,90122338584) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (3816615/33554432:ℚ) (318920189176,318920189187) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw107,pw173,![pw182,pw183,pw184,pw185]⟩

private def gap19Cap : ℚ := 4*(pw136.cert.values.hi)

private theorem gap19 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_uniform pw136 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap20Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (15/16:ℚ) pw67.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw67 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1110100100 : Fin 3 → ℚ := ![(-3620497/1048576:ℚ), (11852075/16777216:ℚ), (-719573/1048576:ℚ)]

private def mixed_1110100100 : ℚ := (35679/8192:ℚ)

private def form_1110100100 : CornerBilinear := cornerBilinearOf 1 shift_1110100100 mixed_1110100100

private theorem check_1110100100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110100100) (cross:=mixed_1110100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110100100) (ps:=profiles) box_1110100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt37 pt38 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw44,pw98,pw137,pw122] (by decide +kernel) (gx:=gap19Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_1110100101 : RayRectangle := box_111010010.half true true

private def pw186 := cornerPower qLo qHi (33369141/33554432:ℚ) (9912618220178,9912618220182) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (33739723/33554432:ℚ) (10087664499819,10087664499823) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (2282443/33554432:ℚ) (141186802403,141186802410) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw107,pw0,![pw186,pw187,pw188,pw188]⟩

private def gap21Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (1:ℚ) pw52.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((1:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw52 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1110100101 : Fin 3 → ℚ := ![(1960193/1048576:ℚ), (3521605/8388608:ℚ), (-199491/524288:ℚ)]

private def mixed_1110100101 : ℚ := (-43307/32768:ℚ)

private def form_1110100101 : CornerBilinear := cornerBilinearOf 1 shift_1110100101 mixed_1110100101

private theorem check_1110100101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110100101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110100101) (cross:=mixed_1110100101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110100101) (ps:=profiles) box_1110100101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt31 pt39 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw109,pw98,pw148,pw108] (by decide +kernel) (gx:=gap19Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_111010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111010010 :=
  adaptiveCornerCheck_split box_111010010 true check_1110100100 check_1110100101

private def box_111010011 : RayRectangle := box_11101001.half false true

private def pw189 := cornerPower qLo qHi (4182813/4194304:ℚ) (9956612099141,9956612099144) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (4205795/4194304:ℚ) (10043457490244,10043457490247) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (535779/4194304:ℚ) (383318586261,383318586272) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw27,pw0,![pw189,pw190,pw191,pw191]⟩

private def gap22Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw137.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw137 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111010011 : Fin 3 → ℚ := ![(635157/1048576:ℚ), (3978303/8388608:ℚ), (-3749/8192:ℚ)]

private def mixed_111010011 : ℚ := (40007/131072:ℚ)

private def form_111010011 : CornerBilinear := cornerBilinearOf 1 shift_111010011 mixed_111010011

private theorem check_111010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111010011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111010011) (cross:=mixed_111010011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111010011) (ps:=profiles) box_111010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt40 pt36 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw109,pw98,pw138,pw144] (by decide +kernel) (gx:=gap22Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private theorem check_11101001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101001 :=
  adaptiveCornerCheck_split box_11101001 false check_111010010 check_111010011

private theorem check_1110100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110100 :=
  adaptiveCornerCheck_split box_1110100 true check_11101000 check_11101001

private def box_1110101 : RayRectangle := box_111010.half false true

private def box_11101010 : RayRectangle := box_1110101.half true false

private def pw192 := cornerPower qLo qHi (15570537/16777216:ℚ) (8884262296474,8884262296484) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (15886743/16777216:ℚ) (9171917128764,9171917128772) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (3303831/16777216:ℚ) (761182296727,761182296744) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (5400983/16777216:ℚ) (1658848896409,1658848896432) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw17,pw123,![pw192,pw193,pw194,pw195]⟩

private def gap23Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw108.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw108 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw196 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def shift_11101010 : Fin 3 → ℚ := ![(-849379/2097152:ℚ), (7121347/16777216:ℚ), (-784891/2097152:ℚ)]

private def mixed_11101010 : ℚ := (327297/262144:ℚ)

private def form_11101010 : CornerBilinear := cornerBilinearOf 1 shift_11101010 mixed_11101010

private theorem check_11101010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101010) (cross:=mixed_11101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101010) (ps:=profiles) box_11101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt36 pt33 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw52,pw44,pw144,pw196] (by decide +kernel) (gx:=gap23Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_11101011 : RayRectangle := box_1110101.half true true

private def pw197 := cornerPower qLo qHi (8480245/8388608:ℚ) (10173693376067,10173693376071) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (8296971/8388608:ℚ) (9827413022177,9827413022181) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (2005515/8388608:ℚ) (1035149048188,1035149048207) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw17,pw0,![pw197,pw198,pw199,pw199]⟩

private def pw200 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def shift_11101011 : Fin 3 → ℚ := ![(15717/524288:ℚ), (2291013/4194304:ℚ), (-538353/1048576:ℚ)]

private def mixed_11101011 : ℚ := (12311/16384:ℚ)

private def form_11101011 : CornerBilinear := cornerBilinearOf 1 shift_11101011 mixed_11101011

private theorem check_11101011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101011) (cross:=mixed_11101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101011) (ps:=profiles) box_11101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt41 pt42 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw98,pw98,pw43,pw200] (by decide +kernel) (gx:=gap23Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private theorem check_1110101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110101 :=
  adaptiveCornerCheck_split box_1110101 true check_11101010 check_11101011

private theorem check_111010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111010 :=
  adaptiveCornerCheck_split box_111010 false check_1110100 check_1110101

private def box_111011 : RayRectangle := box_11101.half false true

private def box_1110110 : RayRectangle := box_111011.half true false

private def pw201 := cornerPower qLo qHi (32565407/33554432:ℚ) (9536872530754,9536872530760) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (30349153/33554432:ℚ) (8528848075464,8528848075476) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (13571937/33554432:ℚ) (2381981979519,2381981979545) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (17766241/33554432:ℚ) (3650108067311,3650108067339) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw12,pw123,![pw201,pw202,pw203,pw204]⟩

private def shift_1110110 : Fin 3 → ℚ := ![(1239921/2097152:ℚ), (2942747/16777216:ℚ), (-5367/65536:ℚ)]

private def mixed_1110110 : ℚ := (41447/524288:ℚ)

private def form_1110110 : CornerBilinear := cornerBilinearOf 1 shift_1110110 mixed_1110110

private theorem check_1110110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110110) (cross:=mixed_1110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110110) (ps:=profiles) box_1110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt42 pt34 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw109,pw44,pw196,pw31] (by decide +kernel) (gx:=gap4Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_1110111 : RayRectangle := box_111011.half true true

private def pw205 := cornerPower qLo qHi (8685391/8388608:ℚ) (10566522938948,10566522938955) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (8091825/8388608:ℚ) (9445082775240,9445082775246) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (3897521/8388608:ℚ) (2967315374948,2967315374975) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw12,pw0,![pw205,pw206,pw207,pw207]⟩

private def pw208 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def shift_1110111 : Fin 3 → ℚ := ![(-91017/262144:ℚ), (2686515/4194304:ℚ), (-1286503/2097152:ℚ)]

private def mixed_1110111 : ℚ := (603749/524288:ℚ)

private def form_1110111 : CornerBilinear := cornerBilinearOf 1 shift_1110111 mixed_1110111

private theorem check_1110111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110111) (cross:=mixed_1110111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110111) (ps:=profiles) box_1110111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt43 pt44 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw109,pw208,pw28] (by decide +kernel) (gx:=gap4Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private theorem check_111011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111011 :=
  adaptiveCornerCheck_split box_111011 true check_1110110 check_1110111

private theorem check_11101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101 :=
  adaptiveCornerCheck_split box_11101 false check_111010 check_111011

private theorem check_1110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110 :=
  adaptiveCornerCheck_split box_1110 true check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def box_11110 : RayRectangle := box_1111.half true false

private def pw209 := cornerPower qLo qHi (4076505/4194304:ℚ) (9558526805105,9558526805111) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (3263527/4194304:ℚ) (6718655382674,6718655382695) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (4312103/4194304:ℚ) (10448786727211,10448786727217) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw0,pw73,![pw209,pw210,pw210,pw211]⟩

private def shift_11110 : Fin 3 → ℚ := ![(6112725/8388608:ℚ), (967057/8388608:ℚ), (-60063/1048576:ℚ)]

private def mixed_11110 : ℚ := (901/131072:ℚ)

private def form_11110 : CornerBilinear := cornerBilinearOf 1 shift_11110 mixed_11110

private theorem check_11110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11110) (cross:=mixed_11110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11110) (ps:=profiles) box_11110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt34 pt14 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw109,pw67,pw66,pw45] (by decide +kernel) (gx:=gap8Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_11111 : RayRectangle := box_1111.half true true

private def pw212 := cornerPower qLo qHi (36988209/33554432:ℚ) (11669847216345,11669847216360) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (30120655/33554432:ℚ) (8427296470972,8427296470985) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw212,pw213,pw213,pw213]⟩

private def pw214 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def shift_11111 : Fin 3 → ℚ := ![(6198003/8388608:ℚ), (1674893/16777216:ℚ), (-153845/4194304:ℚ)]

private def mixed_11111 : ℚ := (-7005/1048576:ℚ)

private def form_11111 : CornerBilinear := cornerBilinearOf 1 shift_11111 mixed_11111

private theorem check_11111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11111) (cross:=mixed_11111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11111) (ps:=profiles) box_11111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt45 pt46 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw214,pw44,pw143,pw98] (by decide +kernel) (gx:=gap8Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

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

def weights : Fin 6 → Fin 4 → ℚ := ![![(283/640:ℚ), (283/640:ℚ), (137/1600:ℚ), (3/100:ℚ)], ![(1479/3200:ℚ), (283/640:ℚ), (137/1600:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (663/1600:ℚ), (137/1600:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (139/320:ℚ), (137/1600:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (283/640:ℚ), (37/640:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (283/640:ℚ), (249/3200:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(28598917/250000000:ℚ), (111201299/250000000:ℚ), (13774973/31250000:ℚ)], ![(2974217/31250000:ℚ), (2219657/5000000:ℚ), (57611707/125000000:ℚ)], ![(57330811/500000000:ℚ), (213102817/500000000:ℚ), (57391593/125000000:ℚ)], ![(595177/6250000:ℚ), (438460697/1000000000:ℚ), (466310983/1000000000:ℚ)], ![(87418789/1000000000:ℚ), (90151639/200000000:ℚ), (57727877/125000000:ℚ)], ![(87445589/1000000000:ℚ), (444817309/1000000000:ℚ), (233868551/500000000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 6, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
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


end HlawkaSeamThinStrip100100Chart1
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    (let z : Fin 3 → ℝ := ![x, 1, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 10 → Fin 4 → ℚ := ![![(47/100:ℚ), (731/1600:ℚ), (69/1600:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (47/100:ℚ), (3/100:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (47/100:ℚ), (69/1600:ℚ), (27/1600:ℚ)], ![(303/640:ℚ), (303/640:ℚ), (69/1600:ℚ), (1/100:ℚ)], ![(773/1600:ℚ), (71/160:ℚ), (69/1600:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (71/160:ℚ), (29/800:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (71/160:ℚ), (69/1600:ℚ), (37/1600:ℚ)], ![(49/100:ℚ), (9/20:ℚ), (3/100:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (731/1600:ℚ), (69/1600:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (49/100:ℚ), (1/100:ℚ), (1/100:ℚ)]]
      let A : Fin 10 → Fin 3 → ℚ := ![![(36513321/500000000:ℚ), (230244219/500000000:ℚ), (11662123/25000000:ℚ)], ![(2396527/40000000:ℚ), (468791451/1000000000:ℚ), (235647687/500000000:ℚ)], ![(14979571/250000000:ℚ), (468340697/1000000000:ℚ), (471741019/1000000000:ℚ)], ![(53057907/1000000000:ℚ), (117912803/250000000:ℚ), (475290881/1000000000:ℚ)], ![(18271309/250000000:ℚ), (57558113/125000000:ℚ), (23322493/50000000:ℚ)], ![(33076793/500000000:ℚ), (116590201/250000000:ℚ), (46748561/100000000:ℚ)], ![(13230907/200000000:ℚ), (461680859/1000000000:ℚ), (236082303/500000000:ℚ)], ![(29972379/500000000:ℚ), (234841369/500000000:ℚ), (58796563/125000000:ℚ)], ![(26527117/500000000:ℚ), (18591521/40000000:ℚ), (482157741/1000000000:ℚ)], ![(19989949/1000000000:ℚ), (489867571/1000000000:ℚ), (6126781/12500000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 10,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) ∧
    (let z : Fin 3 → ℝ := ![x, 1, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 6 → Fin 4 → ℚ := ![![(283/640:ℚ), (283/640:ℚ), (137/1600:ℚ), (3/100:ℚ)], ![(1479/3200:ℚ), (283/640:ℚ), (137/1600:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (663/1600:ℚ), (137/1600:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (139/320:ℚ), (137/1600:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (283/640:ℚ), (37/640:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (283/640:ℚ), (249/3200:ℚ), (1/100:ℚ)]]
      let A : Fin 6 → Fin 3 → ℚ := ![![(28598917/250000000:ℚ), (111201299/250000000:ℚ), (13774973/31250000:ℚ)], ![(2974217/31250000:ℚ), (2219657/5000000:ℚ), (57611707/125000000:ℚ)], ![(57330811/500000000:ℚ), (213102817/500000000:ℚ), (57391593/125000000:ℚ)], ![(595177/6250000:ℚ), (438460697/1000000000:ℚ), (466310983/1000000000:ℚ)], ![(87418789/1000000000:ℚ), (90151639/200000000:ℚ), (57727877/125000000:ℚ)], ![(87445589/1000000000:ℚ), (444817309/1000000000:ℚ), (233868551/500000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 6,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) := by
  intro x y hx hy
  constructor
  · obtain ⟨h,H⟩ := HlawkaSeamThinStrip111010Chart1.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj
  · obtain ⟨h,H⟩ := HlawkaSeamThinStrip100100Chart1.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj


#print axioms solution

