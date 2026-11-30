-- Prove2me | solution 2 for HlawkaSchatten.LpThreshold.critical_budget_thin_weight_interior_strip_ray95_group_11
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T00:43:20.852149+00:00
-- url     : https://prove2.me/submissions/c9be0a94-6433-470b-9548-60e40d3a8855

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

namespace HlawkaSeamThinStrip110011Chart0

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(47/100:ℚ), (263/800:ℚ), (137/800:ℚ), (3/100:ℚ)],![(99303707/500000000:ℚ), (87393653/250000000:ℚ), (225908987/500000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (263/800:ℚ), (3/16:ℚ), (11/800:ℚ)],![(12448563/62500000:ℚ), (336881191/1000000000:ℚ), (463941801/1000000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (133/400:ℚ), (3/16:ℚ), (1/100:ℚ)],![(49017887/250000000:ℚ), (337873889/1000000000:ℚ), (466054563/1000000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (279/800:ℚ), (121/800:ℚ), (3/100:ℚ)],![(22433021/125000000:ℚ), (74135027/200000000:ℚ), (449860697/1000000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (73/200:ℚ), (121/800:ℚ), (11/800:ℚ)],![(20378961/125000000:ℚ), (3730897/10000000:ℚ), (115969653/250000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (73/200:ℚ), (31/200:ℚ), (1/100:ℚ)],![(163471423/1000000000:ℚ), (184830371/500000000:ℚ), (93373567/200000000:ℚ)]⟩,
  ⟨![(379/800:ℚ), (263/800:ℚ), (3/16:ℚ), (1/100:ℚ)],![(195999293/1000000000:ℚ), (334706083/1000000000:ℚ), (14665457/31250000:ℚ)]⟩,
  ⟨![(379/800:ℚ), (73/200:ℚ), (121/800:ℚ), (1/100:ℚ)],![(79959969/500000000:ℚ), (370344211/1000000000:ℚ), (469735851/1000000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (263/800:ℚ), (121/800:ℚ), (3/100:ℚ)],![(35908293/200000000:ℚ), (177374871/500000000:ℚ), (465708793/1000000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (263/800:ℚ), (137/800:ℚ), (1/100:ℚ)],![(89814079/500000000:ℚ), (335091027/1000000000:ℚ), (97056163/200000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (279/800:ℚ), (121/800:ℚ), (1/100:ℚ)],![(79918053/500000000:ℚ), (71006169/200000000:ℚ), (485133049/1000000000:ℚ)]⟩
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

private def pw1 := cornerPower qLo qHi (18761515/33554432:ℚ) (3979472601952,3979472601980) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (48347349/33554432:ℚ) (17840669529454,17840669529527) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw1,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (11534333/33554432:ℚ) (1840610528324,1840610528348) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (38797315/33554432:ℚ) (12587361524261,12587361524284) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (28311549/33554432:ℚ) (7639264453439,7639264453456) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (6925967/16777216:ℚ) (2460338349698,2460338349724) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (18239857/16777216:ℚ) (11416594316219,11416594316232) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (15314575/16777216:ℚ) (8653898452079,8653898452090) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw8,pw7,pw9]⟩

private def pw10 := cornerPower qLo qHi (6888333/33554432:ℚ) (813060962649,813060962666) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (26666099/33554432:ℚ) (6947618308927,6947618308947) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (23665549/33554432:ℚ) (5749987403554,5749987403578) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw12,pw12]⟩

private def pw13 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw14 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (32/47:ℚ) (8525313722457,8525313722495) (by decide +kernel)

private def pw17 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def pw18 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def shift_0000 : Fin 3 → ℚ := ![(12319529/16777216:ℚ), (4006189/8388608:ℚ), (422147/2097152:ℚ)]

private def mixed_0000 : ℚ := (263581/4194304:ℚ)

private def form_0000 : CornerBilinear := cornerBilinearOf 0 shift_0000 mixed_0000

private theorem check_0000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000) (cross:=mixed_0000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000) (ps:=profiles) box_0000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw16,pw17,pw18] (by decide +kernel) (gx:=gap0Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_0001 : RayRectangle := box_000.half false true

private def pw19 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (3904389/16777216:ℚ) (991869054646,991869054665) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (12872827/16777216:ℚ) (6571378196660,6571378196682) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (20681605/16777216:ℚ) (13932099800034,13932099800068) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw19,pw0,![pw20,pw21,pw20,pw22]⟩

private def pw23 := cornerPower qLo qHi (26077/524288:ℚ) (85960492020,85960492025) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (236067/524288:ℚ) (2823290687682,2823290687709) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (288221/524288:ℚ) (3873972498255,3873972498283) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (550365/524288:ℚ) (10799718112923,10799718112931) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw19,pw3,![pw23,pw24,pw25,pw26]⟩

private def gap1Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw27 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def pw28 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def pw29 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def pw30 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (by decide +kernel)

private def shift_0001 : Fin 3 → ℚ := ![(6153147/8388608:ℚ), (1996477/4194304:ℚ), (1124379/4194304:ℚ)]

private def mixed_0001 : ℚ := (823751/4194304:ℚ)

private def form_0001 : CornerBilinear := cornerBilinearOf 0 shift_0001 mixed_0001

private theorem check_0001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001) (cross:=mixed_0001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001) (ps:=profiles) box_0001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt3 pt4 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw27,pw28,pw29,pw30] (by decide +kernel) (gx:=gap1Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private theorem check_000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_split box_000 false check_0000 check_0001

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half false false

private def box_00100 : RayRectangle := box_0010.half true false

private def pw31 := cornerPower qLo qHi (4124831/16777216:ℚ) (1082083006507,1082083006526) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (16846689/16777216:ℚ) (10065711369896,10065711369900) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (16707743/16777216:ℚ) (9934447609077,9934447609080) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw31,pw32,pw33,pw31]⟩

private def pw34 := cornerPower qLo qHi (3848671/33554432:ℚ) (323176137189,323176137200) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (21317153/33554432:ℚ) (4872250350956,4872250350982) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (29014495/33554432:ℚ) (7942067790811,7942067790827) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (20625887/33554432:ℚ) (4624218766587,4624218766614) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw34,pw35,pw36,pw37]⟩

private def pw38 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw39 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap2Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw39.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw39 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw40 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def pw41 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (by decide +kernel)

private def pw42 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def shift_00100 : Fin 3 → ℚ := ![(13430243/16777216:ℚ), (2116313/4194304:ℚ), (1399651/4194304:ℚ)]

private def mixed_00100 : ℚ := (245009/2097152:ℚ)

private def form_00100 : CornerBilinear := cornerBilinearOf 0 shift_00100 mixed_00100

private theorem check_00100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100) (cross:=mixed_00100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100) (ps:=profiles) box_00100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt6 pt3 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw40,pw41,pw42,pw29] (by decide +kernel) (gx:=gap0Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_00101 : RayRectangle := box_0010.half true true

private def box_001010 : RayRectangle := box_00101.half true false

private def pw43 := cornerPower qLo qHi (4449377/33554432:ℚ) (406699432401,406699432412) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (33299359/33554432:ℚ) (9879782997462,9879782997466) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (33809505/33554432:ℚ) (10120752771363,10120752771367) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw0,pw38,![pw43,pw44,pw45,pw43]⟩

private def pw46 := cornerPower qLo qHi (301643/4194304:ℚ) (154213971804,154213971812) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (2319797/4194304:ℚ) (3911397182463,3911397182491) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (3971659/4194304:ℚ) (9171819218738,9171819218746) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (2398795/4194304:ℚ) (4124604107115,4124604107142) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw3,pw38,![pw46,pw47,pw48,pw49]⟩

private def pw50 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw51 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw51.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw51 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw52 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def pw53 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def shift_001010 : Fin 3 → ℚ := ![(9041679/8388608:ℚ), (8717133/8388608:ℚ), (3026383/2097152:ℚ)]

private def mixed_001010 : ℚ := (1182379/524288:ℚ)

private def form_001010 : CornerBilinear := cornerBilinearOf 0 shift_001010 mixed_001010

private theorem check_001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001010) (cross:=mixed_001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001010) (ps:=profiles) box_001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt8 pt7 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw39,pw52,pw52,pw53] (by decide +kernel) (gx:=gap0Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_001011 : RayRectangle := box_00101.half true true

private def pw54 := cornerPower qLo qHi (2884521/33554432:ℚ) (204617703656,204617703664) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (30669911/33554432:ℚ) (8672158825257,8672158825268) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (36438953/33554432:ℚ) (11396382423239,11396382423252) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw0,pw19,![pw54,pw55,pw56,pw54]⟩

private def pw57 := cornerPower qLo qHi (55643/8388608:ℚ) (3527840104,3527840107) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (4138661/8388608:ℚ) (3263517031000,3263517031028) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (8444251/8388608:ℚ) (10105336917717,10105336917721) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (4249947/8388608:ℚ) (3403693550327,3403693550355) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw3,pw19,![pw57,pw58,pw59,pw60]⟩

private def gap4Cap : ℚ := 4*(pw50.cert.values.hi)

private theorem gap4 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_uniform pw50 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw61 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def pw62 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def shift_001011 : Fin 3 → ℚ := ![(14337839/16777216:ℚ), (5726659/8388608:ℚ), (-22473/65536:ℚ)]

private def mixed_001011 : ℚ := (-156429/262144:ℚ)

private def form_001011 : CornerBilinear := cornerBilinearOf 0 shift_001011 mixed_001011

private theorem check_001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001011) (cross:=mixed_001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001011) (ps:=profiles) box_001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt10 pt9 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw61,pw42,pw28,pw62] (by decide +kernel) (gx:=gap0Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private theorem check_00101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101 :=
  adaptiveCornerCheck_split box_00101 true check_001010 check_001011

private theorem check_0010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_split box_0010 true check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half false true

private def box_00110 : RayRectangle := box_0011.half true false

private def pw63 := cornerPower qLo qHi (4227/1048576:ℚ) (1602138454,1602138457) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (257917/1048576:ℚ) (1082848574703,1082848574722) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (790659/1048576:ℚ) (6392439804589,6392439804611) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (1052803/1048576:ℚ) (10063968002929,10063968002932) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw19,pw13,![pw63,pw64,pw65,pw66]⟩

private def pw67 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def pw68 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def pw69 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw70 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def shift_00110 : Fin 3 → ℚ := ![(120147/131072:ℚ), (6181199/8388608:ℚ), (83145/131072:ℚ)]

private def mixed_00110 : ℚ := (752999/1048576:ℚ)

private def form_00110 : CornerBilinear := cornerBilinearOf 0 shift_00110 mixed_00110

private theorem check_00110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110) (cross:=mixed_00110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110) (ps:=profiles) box_00110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt3 pt7 pt5 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw67,pw68,pw69,pw70] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_00111 : RayRectangle := box_0011.half true true

private def box_001110 : RayRectangle := box_00111.half false false

private def box_0011100 : RayRectangle := box_001110.half true false

private def pw71 := cornerPower qLo qHi (1805779/33554432:ℚ) (97397408081,97397408087) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (14971437/33554432:ℚ) (2782865340813,2782865340840) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (26971603/33554432:ℚ) (7074197667652,7074197667671) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw71,pw72,pw73,pw73]⟩

private def pw74 := cornerPower qLo qHi (2677/131072:ℚ) (20971659786,20971659790) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (46475/131072:ℚ) (1933331820186,1933331820210) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (117365/131072:ℚ) (8393966886867,8393966886880) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (100981/131072:ℚ) (6614101979492,6614101979513) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw13,pw38,![pw74,pw75,pw76,pw77]⟩

private def pw78 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def pw79 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def shift_0011100 : Fin 3 → ℚ := ![(14929289/16777216:ℚ), (695383/1048576:ℚ), (1291745/2097152:ℚ)]

private def mixed_0011100 : ℚ := (78765/131072:ℚ)

private def form_0011100 : CornerBilinear := cornerBilinearOf 0 shift_0011100 mixed_0011100

private theorem check_0011100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011100) (cross:=mixed_0011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011100) (ps:=profiles) box_0011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt9 pt13 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw51,pw78,pw79,pw68] (by decide +kernel) (gx:=gap2Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_0011101 : RayRectangle := box_001110.half true true

private def box_00111010 : RayRectangle := box_0011101.half true false

private def pw80 := cornerPower qLo qHi (1791579/33554432:ℚ) (96186282906,96186282912) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (17082789/33554432:ℚ) (3430070744046,3430070744074) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (33248859/33554432:ℚ) (9856045814220,9856045814223) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (18568795/33554432:ℚ) (3914878216584,3914878216612) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw3,pw50,![pw80,pw81,pw82,pw83]⟩

private def pw84 := cornerPower qLo qHi (256035/33554432:ℚ) (4404739961,4404739964) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (10229725/33554432:ℚ) (1521738898485,1521738898507) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (31713315/33554432:ℚ) (9144402681180,9144402681188) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (25421859/33554432:ℚ) (6440869820001,6440869820023) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw13,pw50,![pw84,pw85,pw86,pw87]⟩

private def pw88 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw89 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap5Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw89.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw89 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw90 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def pw91 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def shift_00111010 : Fin 3 → ℚ := ![(7630359/8388608:ℚ), (356381/524288:ℚ), (811587/1048576:ℚ)]

private def mixed_00111010 : ℚ := (6009/8192:ℚ)

private def form_00111010 : CornerBilinear := cornerBilinearOf 0 shift_00111010 mixed_00111010

private theorem check_00111010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111010) (cross:=mixed_00111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111010) (ps:=profiles) box_00111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt15 pt14 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw90,pw15,pw42,pw91] (by decide +kernel) (gx:=gap2Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_00111011 : RayRectangle := box_0011101.half true true

private def pw92 := cornerPower qLo qHi (1259/33554432:ℚ) (966924,966927) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (8389867/33554432:ℚ) (1111375431930,1111375431950) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (33553173/33554432:ℚ) (9999405310781,9999405310784) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (25164565/33554432:ℚ) (6337855748824,6337855748846) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw13,pw19,![pw92,pw93,pw94,pw95]⟩

private def gap6Cap : ℚ := 4*(pw88.cert.values.hi)

private theorem gap6 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_uniform pw88 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw96 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def shift_00111011 : Fin 3 → ℚ := ![(8276063/8388608:ℚ), (3970473/4194304:ℚ), (2102995/1048576:ℚ)]

private def mixed_00111011 : ℚ := (1311713/262144:ℚ)

private def form_00111011 : CornerBilinear := cornerBilinearOf 0 shift_00111011 mixed_00111011

private theorem check_00111011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111011) (cross:=mixed_00111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111011) (ps:=profiles) box_00111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt11 pt16 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw89,pw96,pw52,pw91] (by decide +kernel) (gx:=gap2Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_0011101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011101 :=
  adaptiveCornerCheck_split box_0011101 true check_00111010 check_00111011

private theorem check_001110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001110 :=
  adaptiveCornerCheck_split box_001110 true check_0011100 check_0011101

private def box_001111 : RayRectangle := box_00111.half false true

private def box_0011110 : RayRectangle := box_001111.half true false

private def pw97 := cornerPower qLo qHi (446149/33554432:ℚ) (10621417005,10621417008) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (4640453/33554432:ℚ) (434727226554,434727226566) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (28913979/33554432:ℚ) (7898503336551,7898503336567) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (33108283/33554432:ℚ) (9790080073933,9790080073937) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw19,pw38,![pw97,pw98,pw99,pw100]⟩

private def gap7Cap : ℚ := 4*(pw38.cert.values.hi)

private theorem gap7 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_uniform pw38 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw101 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def pw102 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def shift_0011110 : Fin 3 → ℚ := ![(7874827/8388608:ℚ), (3601897/4194304:ℚ), (1515739/2097152:ℚ)]

private def mixed_0011110 : ℚ := (269527/262144:ℚ)

private def form_0011110 : CornerBilinear := cornerBilinearOf 0 shift_0011110 mixed_0011110

private theorem check_0011110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011110) (cross:=mixed_0011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011110) (ps:=profiles) box_0011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt14 pt12 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw89,pw101,pw102,pw52] (by decide +kernel) (gx:=gap7Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_0011111 : RayRectangle := box_001111.half true true

private def box_00111110 : RayRectangle := box_0011111.half false false

private def pw103 := cornerPower qLo qHi (39237/33554432:ℚ) (225322314,225322317) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (8349371/33554432:ℚ) (1102885134984,1102885135004) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (29399365/33554432:ℚ) (8109689485603,8109689485617) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw38,pw38,![pw103,pw104,pw105,pw105]⟩

private def pw106 := cornerPower qLo qHi (153781/8388608:ℚ) (17670847755,17670847759) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (1202357/8388608:ℚ) (460082951716,460082951729) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (8234827/8388608:ℚ) (9711004600640,9711004600645) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (7186251/8388608:ℚ) (7825467699144,7825467699160) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw38,pw19,![pw106,pw107,pw108,pw109]⟩

private def pw110 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def pw111 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def shift_00111110 : Fin 3 → ℚ := ![(15548227/16777216:ℚ), (1483287/2097152:ℚ), (1475001/2097152:ℚ)]

private def mixed_00111110 : ℚ := (16105/131072:ℚ)

private def form_00111110 : CornerBilinear := cornerBilinearOf 0 shift_00111110 mixed_00111110

private theorem check_00111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111110) (cross:=mixed_00111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111110) (ps:=profiles) box_00111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt17 pt19 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw110,pw111,pw42,pw102] (by decide +kernel) (gx:=gap3Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_00111111 : RayRectangle := box_0011111.half false true

private def box_001111110 : RayRectangle := box_00111111.half true false

private def pw112 := cornerPower qLo qHi (52147/16777216:ℚ) (1061014892,1061014895) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (3197875/16777216:ℚ) (722855368856,722855368872) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (15676493/16777216:ℚ) (8980274190550,8980274190560) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (14627917/16777216:ℚ) (8047026660059,8047026660074) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw38,pw50,![pw112,pw113,pw114,pw115]⟩

private def pw116 := cornerPower qLo qHi (551957/16777216:ℚ) (44647216011,44647216016) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (1600533/16777216:ℚ) (241332979340,241332979349) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (15176683/16777216:ℚ) (8530724676218,8530724676230) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (16225259/16777216:ℚ) (9483600613464,9483600613470) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw19,pw50,![pw116,pw117,pw118,pw119]⟩

private def shift_001111110 : Fin 3 → ℚ := ![(15015537/16777216:ℚ), (291649/1048576:ℚ), (390811/1048576:ℚ)]

private def mixed_001111110 : ℚ := (-257117/65536:ℚ)

private def form_001111110 : CornerBilinear := cornerBilinearOf 0 shift_001111110 mixed_001111110

private theorem check_001111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111110) (cross:=mixed_001111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111110) (ps:=profiles) box_001111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt21 pt18 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw89,pw39,pw18,pw42] (by decide +kernel) (gx:=gap4Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_001111111 : RayRectangle := box_00111111.half true true

private def box_0011111110 : RayRectangle := box_001111111.half false false

private def pw120 := cornerPower qLo qHi (527579/33554432:ℚ) (13854145308,13854145311) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (4721883/33554432:ℚ) (446880067629,446880067641) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (30929701/33554432:ℚ) (8788874583192,8788874583203) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw50,pw50,![pw120,pw121,pw122,pw122]⟩

private def pw123 := cornerPower qLo qHi (1201613/33554432:ℚ) (51070200760,51070200765) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (3298765/33554432:ℚ) (253111065894,253111065903) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (32352819/33554432:ℚ) (9438386088197,9438386088204) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (30255667/33554432:ℚ) (8487245735931,8487245735943) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw50,pw19,![pw123,pw124,pw125,pw126]⟩

private def shift_0011111110 : Fin 3 → ℚ := ![(7494557/8388608:ℚ), (462087/1048576:ℚ), (105669/524288:ℚ)]

private def mixed_0011111110 : ℚ := (-40801/16384:ℚ)

private def form_0011111110 : CornerBilinear := cornerBilinearOf 0 shift_0011111110 mixed_0011111110

private theorem check_0011111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011111110) (cross:=mixed_0011111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011111110) (ps:=profiles) box_0011111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt20 pt23 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw89,pw67,pw42,pw18] (by decide +kernel) (gx:=gap5Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_0011111111 : RayRectangle := box_001111111.half false true

private def pw127 := cornerPower qLo qHi (1974979/33554432:ℚ) (112253292233,112253292239) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (31579453/33554432:ℚ) (9083300995424,9083300995433) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw19,pw19,![pw127,pw127,pw128,pw128]⟩

private def shift_0011111111 : Fin 3 → ℚ := ![(14802237/16777216:ℚ), (137605/524288:ℚ), (177511/1048576:ℚ)]

private def mixed_0011111111 : ℚ := (-197031/65536:ℚ)

private def form_0011111111 : CornerBilinear := cornerBilinearOf 0 shift_0011111111 mixed_0011111111

private theorem check_0011111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011111111) (cross:=mixed_0011111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011111111) (ps:=profiles) box_0011111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt24 pt22 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw89,pw61,pw79,pw79] (by decide +kernel) (gx:=gap6Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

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

private def pw129 := cornerPower qLo qHi (87871/16777216:ℚ) (2426049861,2426049864) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (33466561/16777216:ℚ) (29875576322498,29875576322721) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw129,pw129,pw129,pw130]⟩

private def pw131 := cornerPower qLo qHi (9606153/33554432:ℚ) (1377360893328,1377360893350) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (7171063/33554432:ℚ) (866585584183,866585584201) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (57502711/33554432:ℚ) (23484625382640,23484625382778) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw131,pw132,pw132,pw133]⟩

private def gap8Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap8 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw134 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def pw135 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (by decide +kernel)

private def shift_010 : Fin 3 → ℚ := ![(6153147/8388608:ℚ), (1105787/8388608:ℚ), (1124379/4194304:ℚ)]

private def mixed_010 : ℚ := (-3290561/8388608:ℚ)

private def form_010 : CornerBilinear := cornerBilinearOf 0 shift_010 mixed_010

private theorem check_010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010) (cross:=mixed_010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010) (ps:=profiles) box_010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt5 pt26 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw134,pw91,pw15,pw135] (by decide +kernel) (gx:=gap8Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def pw136 := cornerPower qLo qHi (46809/1048576:ℚ) (72422216489,72422216494) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (477479/1048576:ℚ) (2874117213872,2874117213899) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (1526055/1048576:ℚ) (18125991468065,18125991468141) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw136,pw136,pw137,pw138]⟩

private def pw139 := cornerPower qLo qHi (1723435/8388608:ℚ) (814072737830,814072737846) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (373717/8388608:ℚ) (72190923665,72190923671) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (4568021/8388608:ℚ) (3816193890340,3816193890368) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (10859477/8388608:ℚ) (15055820411354,15055820411399) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw139,pw140,pw141,pw142]⟩

private def gap9Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap9 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01100 : Fin 3 → ℚ := ![(120147/131072:ℚ), (-312823/1048576:ℚ), (83145/131072:ℚ)]

private def mixed_01100 : ℚ := (-965547/524288:ℚ)

private def form_01100 : CornerBilinear := cornerBilinearOf 0 shift_01100 mixed_01100

private theorem check_01100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100) (cross:=mixed_01100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100) (ps:=profiles) box_01100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt12 pt28 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw67,pw101,pw91,pw16] (by decide +kernel) (gx:=gap9Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_01101 : RayRectangle := box_0110.half true true

private def box_011010 : RayRectangle := box_01101.half false false

private def pw143 := cornerPower qLo qHi (976869/16777216:ℚ) (110345811251,110345811257) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (11606043/16777216:ℚ) (5576341776134,5576341776159) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (19994651/16777216:ℚ) (13205794209101,13205794209129) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw143,pw143,pw144,pw145]⟩

private def pw146 := cornerPower qLo qHi (926983/4194304:ℚ) (913939378945,913939378963) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (121593/4194304:ℚ) (36536067847,36536067851) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (3267321/4194304:ℚ) (6731039329963,6731039329983) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (4315897/4194304:ℚ) (10463361600574,10463361600580) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw13,pw19,![pw146,pw147,pw148,pw149]⟩

private def gap10Cap : ℚ := 4*(pw38.cert.values.hi)

private theorem gap10 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_uniform pw38 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw150 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (by decide +kernel)

private def shift_011010 : Fin 3 → ℚ := ![(14802237/16777216:ℚ), (-1246581/4194304:ℚ), (2084061/4194304:ℚ)]

private def mixed_011010 : ℚ := (-3351883/1048576:ℚ)

private def form_011010 : CornerBilinear := cornerBilinearOf 0 shift_011010 mixed_011010

private theorem check_011010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010) (cross:=mixed_011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010) (ps:=profiles) box_011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt25 pt30 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw39,pw39,pw79,pw150] (by decide +kernel) (gx:=gap10Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_011011 : RayRectangle := box_01101.half false true

private def pw151 := cornerPower qLo qHi (11517167/33554432:ℚ) (1836270741533,1836270741556) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (5260049/33554432:ℚ) (530255786644,530255786657) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (22037265/33554432:ℚ) (5135683059241,5135683059267) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (38814481/33554432:ℚ) (12596189829273,12596189829295) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw3,pw19,![pw151,pw152,pw153,pw154]⟩

private def gap11Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw39.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw39 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw155 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def pw156 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (by decide +kernel)

private def shift_011011 : Fin 3 → ℚ := ![(13462655/16777216:ℚ), (93001/4194304:ℚ), (-2106521/4194304:ℚ)]

private def mixed_011011 : ℚ := (838699/1048576:ℚ)

private def form_011011 : CornerBilinear := cornerBilinearOf 0 shift_011011 mixed_011011

private theorem check_011011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011011) (cross:=mixed_011011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011011) (ps:=profiles) box_011011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt31 pt29 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw40,pw155,pw91,pw156] (by decide +kernel) (gx:=gap11Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private theorem check_01101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01101 :=
  adaptiveCornerCheck_split box_01101 false check_011010 check_011011

private theorem check_0110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_split box_0110 true check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half false true

private def pw157 := cornerPower qLo qHi (4535179/8388608:ℚ) (3772799277645,3772799277672) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (3853429/8388608:ℚ) (2914286502195,2914286502222) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (12242037/8388608:ℚ) (18205115858317,18205115858393) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw0,pw19,![pw157,pw158,pw158,pw159]⟩

private def gap12Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw160 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def pw161 := cornerPower (2-qHi) (2-qLo) (32/55:ℚ) (7986893704408,7986893704457) (by decide +kernel)

private def shift_0111 : Fin 3 → ℚ := ![(5941799/8388608:ℚ), (1765059/8388608:ℚ), (-3115387/8388608:ℚ)]

private def mixed_0111 : ℚ := (371179/1048576:ℚ)

private def form_0111 : CornerBilinear := cornerBilinearOf 0 shift_0111 mixed_0111

private theorem check_0111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0111) (cross:=mixed_0111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0111) (ps:=profiles) box_0111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt32 pt27 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw101,pw160,pw161] (by decide +kernel) (gx:=gap12Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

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

private def pw162 := cornerPower qLo qHi (56705/16777216:ℚ) (1211717768,1211717771) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (8445313/16777216:ℚ) (3369117111213,3369117111241) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (25109119/16777216:ℚ) (18947210766454,18947210766538) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw162,pw163,pw164,pw162]⟩

private def pw165 := cornerPower qLo qHi (2011695/16777216:ℚ) (346736446495,346736446506) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (23154129/16777216:ℚ) (16662870130283,16662870130343) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (6376913/16777216:ℚ) (2158451767967,2158451767992) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw165,pw165,pw166,pw167]⟩

private def pw168 := cornerPower (2-qHi) (2-qLo) (2/3:ℚ) (8451144436543,8451144436583) (by decide +kernel)

private def shift_1000 : Fin 3 → ℚ := ![(14337839/16777216:ℚ), (5726659/8388608:ℚ), (2894615/8388608:ℚ)]

private def mixed_1000 : ℚ := (-1248031/4194304:ℚ)

private def form_1000 : CornerBilinear := cornerBilinearOf 0 shift_1000 mixed_1000

private theorem check_1000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1000) (cross:=mixed_1000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1000) (ps:=profiles) box_1000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt34 pt11 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw51,pw18,pw168,pw96] (by decide +kernel) (gx:=gap0Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_1001 : RayRectangle := box_100.half false true

private def box_10010 : RayRectangle := box_1001.half true false

private def box_100100 : RayRectangle := box_10010.half false false

private def box_1001000 : RayRectangle := box_100100.half true false

private def pw169 := cornerPower qLo qHi (155895/33554432:ℚ) (2006378750,2006378754) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (12738807/33554432:ℚ) (2154424484156,2154424484181) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (37592841/33554432:ℚ) (11973640934007,11973640934024) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (16621321/33554432:ℚ) (3284375004169,3284375004196) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw3,pw38,![pw169,pw170,pw171,pw172]⟩

private def pw173 := cornerPower qLo qHi (873229/16777216:ℚ) (92375162804,92375162809) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (2970381/16777216:ℚ) (643064346780,643064346795) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (18001139/16777216:ℚ) (11180681990324,11180681990336) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (11709683/16777216:ℚ) (5655472115156,5655472115181) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw13,pw38,![pw173,pw174,pw175,pw176]⟩

private def gap13Cap : ℚ := 4*(pw50.cert.values.hi)

private theorem gap13 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_uniform pw50 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw177 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def pw178 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def shift_1001000 : Fin 3 → ℚ := ![(8276063/8388608:ℚ), (3970473/4194304:ℚ), (-1014779/2097152:ℚ)]

private def mixed_1001000 : ℚ := (-341683/131072:ℚ)

private def form_1001000 : CornerBilinear := cornerBilinearOf 0 shift_1001000 mixed_1001000

private theorem check_1001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001000) (cross:=mixed_1001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001000) (ps:=profiles) box_1001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt36 pt17 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw89,pw14,pw177,pw178] (by decide +kernel) (gx:=gap2Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_1001001 : RayRectangle := box_100100.half true true

private def pw179 := cornerPower qLo qHi (503509/16777216:ℚ) (38597354385,38597354389) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (4697813/16777216:ℚ) (1329824776339,1329824776360) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (20468011/16777216:ℚ) (13704734257977,13704734258010) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (7885099/16777216:ℚ) (3021833940859,3021833940886) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw179,pw180,pw181,pw182]⟩

private def pw183 := cornerPower qLo qHi (3420329/33554432:ℚ) (268053327783,268053327793) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (38522711/33554432:ℚ) (12446446269031,12446446269052) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (21745495/33554432:ℚ) (5028330596903,5028330596929) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw183,pw183,pw184,pw185]⟩

private def gap14Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw51.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw51 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw186 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def shift_1001001 : Fin 3 → ℚ := ![(7968407/8388608:ℚ), (3426489/4194304:ℚ), (-399467/2097152:ℚ)]

private def mixed_1001001 : ℚ := (-205687/131072:ℚ)

private def form_1001001 : CornerBilinear := cornerBilinearOf 0 shift_1001001 mixed_1001001

private theorem check_1001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001001) (cross:=mixed_1001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001001) (ps:=profiles) box_1001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt38 pt37 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw51,pw186,pw30,pw29] (by decide +kernel) (gx:=gap2Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100100 :=
  adaptiveCornerCheck_split box_100100 true check_1001000 check_1001001

private def box_100101 : RayRectangle := box_10010.half false true

private def box_1001010 : RayRectangle := box_100101.half true false

private def box_10010100 : RayRectangle := box_1001010.half false false

private def box_100101000 : RayRectangle := box_10010100.half true false

private def box_1001010000 : RayRectangle := box_100101000.half true false

private def pw187 := cornerPower qLo qHi (397985/16777216:ℚ) (26586956279,26586956283) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (4068001/16777216:ℚ) (1058549095881,1058549095900) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (16903519/16777216:ℚ) (10119582321336,10119582321340) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (12184927/16777216:ℚ) (6023563876766,6023563876789) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw13,pw88,![pw187,pw188,pw189,pw190]⟩

private def pw191 := cornerPower qLo qHi (540615/16777216:ℚ) (43201868698,43201868702) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (2113479/16777216:ℚ) (374950928951,374950928962) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (16760889/16777216:ℚ) (9984580089969,9984580089972) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (14139449/16777216:ℚ) (7625305371677,7625305371694) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw38,pw88,![pw191,pw192,pw193,pw194]⟩

private def pw195 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def gap15Cap : ℚ := 4*(pw195.cert.values.hi)

private theorem gap15 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_uniform pw195 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw196 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def shift_1001010000 : Fin 3 → ℚ := ![(15548227/16777216:ℚ), (1483287/2097152:ℚ), (386787/524288:ℚ)]

private def mixed_1001010000 : ℚ := (328605/65536:ℚ)

private def form_1001010000 : CornerBilinear := cornerBilinearOf 0 shift_1001010000 mixed_1001010000

private theorem check_1001010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010000) (cross:=mixed_1001010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010000) (ps:=profiles) box_1001010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt40 pt20 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw89,pw196,pw52,pw69] (by decide +kernel) (gx:=gap3Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_1001010001 : RayRectangle := box_100101000.half true true

private def pw197 := cornerPower qLo qHi (1081993/33554432:ℚ) (43250198787,43250198791) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (7373449/33554432:ℚ) (905668219296,905668219314) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (34569591/33554432:ℚ) (10483741621506,10483741621512) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (24083831/33554432:ℚ) (5911896914950,5911896914974) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw13,pw50,![pw197,pw198,pw199,pw200]⟩

private def pw201 := cornerPower qLo qHi (1977107/33554432:ℚ) (112445054892,112445054898) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (4074259/33554432:ℚ) (353710412038,353710412049) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (33674477/33554432:ℚ) (10056763237015,10056763237018) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (27383021/33554432:ℚ) (7245989270040,7245989270059) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw38,pw50,![pw201,pw202,pw203,pw204]⟩

private def gap16Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw110.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw110 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001010001 : Fin 3 → ℚ := ![(16916457/16777216:ℚ), (1210873/1048576:ℚ), (-981443/524288:ℚ)]

private def mixed_1001010001 : ℚ := (-304927/32768:ℚ)

private def form_1001010001 : CornerBilinear := cornerBilinearOf 0 shift_1001010001 mixed_1001010001

private theorem check_1001010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010001) (cross:=mixed_1001010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010001) (ps:=profiles) box_1001010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt42 pt41 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw89,pw39,pw52,pw17] (by decide +kernel) (gx:=gap3Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_100101000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101000 :=
  adaptiveCornerCheck_split box_100101000 true check_1001010000 check_1001010001

private def box_100101001 : RayRectangle := box_10010100.half true true

private def pw205 := cornerPower qLo qHi (3111757/33554432:ℚ) (230748636867,230748636875) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (34636979/33554432:ℚ) (10516151029680,10516151029686) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (26248371/33554432:ℚ) (6775910407250,6775910407270) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw38,pw38,![pw205,pw205,pw206,pw207]⟩

private def gap17Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw89.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw89 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100101001 : Fin 3 → ℚ := ![(7754915/8388608:ℚ), (1672223/2097152:ℚ), (-556259/1048576:ℚ)]

private def mixed_100101001 : ℚ := (-470185/131072:ℚ)

private def form_100101001 : CornerBilinear := cornerBilinearOf 0 shift_100101001 mixed_100101001

private theorem check_100101001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101001) (cross:=mixed_100101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101001) (ps:=profiles) box_100101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt37 pt43 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw90,pw39,pw28,pw17] (by decide +kernel) (gx:=gap3Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private theorem check_10010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010100 :=
  adaptiveCornerCheck_split box_10010100 true check_100101000 check_100101001

private def box_10010101 : RayRectangle := box_1001010.half false true

private def box_100101010 : RayRectangle := box_10010101.half true false

private def box_1001010100 : RayRectangle := box_100101010.half false false

private def box_10010101000 : RayRectangle := box_1001010100.half true false

private def pw208 := cornerPower qLo qHi (404735/8388608:ℚ) (81915584541,81915584547) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (666879/8388608:ℚ) (180762069574,180762069582) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (8246017/8388608:ℚ) (9731927954415,9731927954420) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (7459585/8388608:ℚ) (8302448049287,8302448049301) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw50,pw88,![pw208,pw209,pw210,pw211]⟩

private def shift_10010101000 : Fin 3 → ℚ := ![(7494557/8388608:ℚ), (462087/1048576:ℚ), (38935/131072:ℚ)]

private def mixed_10010101000 : ℚ := (48779/32768:ℚ)

private def form_10010101000 : CornerBilinear := cornerBilinearOf 0 shift_10010101000 mixed_10010101000

private theorem check_10010101000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101000) (cross:=mixed_10010101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101000) (ps:=profiles) box_10010101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt41 pt24 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw89,pw61,pw42,pw102] (by decide +kernel) (gx:=gap5Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_10010101001 : RayRectangle := box_1001010100.half true true

private def pw212 := cornerPower qLo qHi (2197207/33554432:ℚ) (132921829492,132921829499) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (33454377/33554432:ℚ) (9952779692793,9952779692796) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (29260073/33554432:ℚ) (8048874752835,8048874752849) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw50,pw50,![pw212,pw212,pw213,pw214]⟩

private def shift_10010101001 : Fin 3 → ℚ := ![(14881223/16777216:ℚ), (24157/131072:ℚ), (263631/524288:ℚ)]

private def mixed_10010101001 : ℚ := (158805/16384:ℚ)

private def form_10010101001 : CornerBilinear := cornerBilinearOf 0 shift_10010101001 mixed_10010101001

private theorem check_10010101001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101001) (cross:=mixed_10010101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101001) (ps:=profiles) box_10010101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt43 pt45 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw90,pw61,pw52,pw102] (by decide +kernel) (gx:=gap5Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_1001010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010100 :=
  adaptiveCornerCheck_split box_1001010100 true check_10010101000 check_10010101001

private def box_1001010101 : RayRectangle := box_100101010.half false true

private def box_10010101010 : RayRectangle := box_1001010101.half true false

private def box_100101010100 : RayRectangle := box_10010101010.half false false

private def pw215 := cornerPower qLo qHi (782083/16777216:ℚ) (77566582013,77566582019) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (1306371/16777216:ℚ) (174914571399,174914571406) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (15995133/16777216:ℚ) (9271296997288,9271296997296) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (15470845/16777216:ℚ) (8794274769316,8794274769327) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw88,pw19,![pw215,pw216,pw217,pw218]⟩

private def pw219 := cornerPower qLo qHi (249477/4194304:ℚ) (114136190852,114136190858) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (4075899/4194304:ℚ) (9556274767101,9556274767107) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (3813755/4194304:ℚ) (8600620250796,8600620250808) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw88,pw88,![pw219,pw219,pw220,pw221]⟩

private def gap18Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw110.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw110 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100101010100 : Fin 3 → ℚ := ![(14850497/16777216:ℚ), (161735/524288:ℚ), (78315/524288:ℚ)]

private def mixed_100101010100 : ℚ := (-14323/16384:ℚ)

private def form_100101010100 : CornerBilinear := cornerBilinearOf 0 shift_100101010100 mixed_100101010100

private theorem check_100101010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010100) (cross:=mixed_100101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010100) (ps:=profiles) box_100101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt45 pt47 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw89,pw51,pw42,pw18] (by decide +kernel) (gx:=gap18Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_100101010101 : RayRectangle := box_10010101010.half false true

private def pw222 := cornerPower qLo qHi (2478531/33554432:ℚ) (160889205579,160889205587) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (1429955/33554432:ℚ) (67285854064,67285854070) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (32124477/33554432:ℚ) (9333022128149,9333022128157) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (31075901/33554432:ℚ) (8854810723592,8854810723602) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw19,pw88,![pw222,pw223,pw224,pw225]⟩

private def gap19Cap : ℚ := 4*(pw195.cert.values.hi)

private theorem gap19 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_uniform pw195 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_100101010101 : Fin 3 → ℚ := ![(14802237/16777216:ℚ), (113475/524288:ℚ), (81/2048:ℚ)]

private def mixed_100101010101 : ℚ := (-35951/8192:ℚ)

private def form_100101010101 : CornerBilinear := cornerBilinearOf 0 shift_100101010101 mixed_100101010101

private theorem check_100101010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010101) (cross:=mixed_100101010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010101) (ps:=profiles) box_100101010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt48 pt25 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw90,pw90,pw42,pw79] (by decide +kernel) (gx:=gap19Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_10010101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101010 :=
  adaptiveCornerCheck_split box_10010101010 false check_100101010100 check_100101010101

private def box_10010101011 : RayRectangle := box_1001010101.half true true

private def box_100101010110 : RayRectangle := box_10010101011.half false false

private def pw226 := cornerPower qLo qHi (2479319/33554432:ℚ) (160970286401,160970286408) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (1430743/33554432:ℚ) (67344632307,67344632312) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (33172265/33554432:ℚ) (9820083560579,9820083560583) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (30026537/33554432:ℚ) (8385598177637,8385598177650) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw88,pw50,![pw226,pw227,pw228,pw229]⟩

private def shift_100101010110 : Fin 3 → ℚ := ![(14793263/16777216:ℚ), (6581/65536:ℚ), (135549/524288:ℚ)]

private def mixed_100101010110 : ℚ := (23691/4096:ℚ)

private def form_100101010110 : CornerBilinear := cornerBilinearOf 0 shift_100101010110 mixed_100101010110

private theorem check_100101010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010110) (cross:=mixed_100101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010110) (ps:=profiles) box_100101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt45 pt46 pt48 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw90,pw90,pw42,pw18] (by decide +kernel) (gx:=gap18Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_100101010111 : RayRectangle := box_10010101011.half false true

private def box_1001010101110 : RayRectangle := box_100101010111.half false false

private def pw230 := cornerPower qLo qHi (1125631/16777216:ℚ) (138141985961,138141985968) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (863487/16777216:ℚ) (90747094740,90747094746) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (16175873/16777216:ℚ) (9437889952916,9437889952923) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (15389441/16777216:ℚ) (8721046062596,8721046062607) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw195,pw88,![pw230,pw231,pw232,pw233]⟩

private def pw234 := cornerPower qLo qHi (2680147/33554432:ℚ) (182120563367,182120563375) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (1107283/33554432:ℚ) (44863371599,44863371603) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (32971437/33554432:ℚ) (9726021827884,9726021827889) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (30349997/33554432:ℚ) (8529224007013,8529224007025) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw195,pw50,![pw234,pw235,pw236,pw237]⟩

private def pw238 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def pw239 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (by decide +kernel)

private def gap20Cap : ℚ := cornerBlendUpper qHi (-1/32:ℚ) (-1/64:ℚ) pw239.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((-1/64:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw239 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001010101110 : Fin 3 → ℚ := ![(14644775/16777216:ℚ), (-2995/16384:ℚ), (150021/524288:ℚ)]

private def mixed_1001010101110 : ℚ := (27309/4096:ℚ)

private def form_1001010101110 : CornerBilinear := cornerBilinearOf 0 shift_1001010101110 mixed_1001010101110

private theorem check_1001010101110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101110) (cross:=mixed_1001010101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101110) (ps:=profiles) box_1001010101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt48 pt50 pt51 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw90,pw89,pw42,pw18] (by decide +kernel) (gx:=gap20Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_1001010101111 : RayRectangle := box_100101010111.half false true

private def pw240 := cornerPower qLo qHi (2942527/33554432:ℚ) (211177664850,211177664858) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (845375/33554432:ℚ) (29249582508,29249582513) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (32709057/33554432:ℚ) (9603635201444,9603635201450) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (30611905/33554432:ℚ) (8646177203906,8646177203918) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw19,pw50,![pw240,pw241,pw242,pw243]⟩

private def gap21Cap : ℚ := 4*(pw238.cert.values.hi)

private theorem gap21 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((0:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_uniform pw238 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_1001010101111 : Fin 3 → ℚ := ![(14762681/16777216:ℚ), (34993/131072:ℚ), (15073/131072:ℚ)]

private def mixed_1001010101111 : ℚ := (-35111/8192:ℚ)

private def form_1001010101111 : CornerBilinear := cornerBilinearOf 0 shift_1001010101111 mixed_1001010101111

private theorem check_1001010101111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101111) (cross:=mixed_1001010101111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101111) (ps:=profiles) box_1001010101111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt51 pt52 pt49 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw90,pw89,pw42,pw18] (by decide +kernel) (gx:=gap21Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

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

private def pw244 := cornerPower qLo qHi (3979933/33554432:ℚ) (340819333370,340819333380) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (1882781/33554432:ℚ) (104061726157,104061726163) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (33768803/33554432:ℚ) (10101448395069,10101448395073) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (27477347/33554432:ℚ) (7285590061257,7285590061276) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw50,pw38,![pw244,pw245,pw246,pw247]⟩

private def shift_1001010110 : Fin 3 → ℚ := ![(16790711/16777216:ℚ), (184569/131072:ℚ), (-691113/524288:ℚ)]

private def mixed_1001010110 : ℚ := (-162019/16384:ℚ)

private def form_1001010110 : CornerBilinear := cornerBilinearOf 0 shift_1001010110 mixed_1001010110

private theorem check_1001010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010110) (cross:=mixed_1001010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010110) (ps:=profiles) box_1001010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt44 pt46 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw51,pw51,pw70,pw69] (by decide +kernel) (gx:=gap5Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_1001010111 : RayRectangle := box_100101011.half false true

private def box_10010101110 : RayRectangle := box_1001010111.half false false

private def pw248 := cornerPower qLo qHi (254011/2097152:ℚ) (352323996584,352323996595) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (57403/2097152:ℚ) (33356964257,33356964262) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (2105285/2097152:ℚ) (10061536376829,10061536376832) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (1777605/2097152:ℚ) (7694992106981,7694992106998) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw88,pw38,![pw248,pw249,pw250,pw251]⟩

private def shift_10010101110 : Fin 3 → ℚ := ![(15402773/16777216:ℚ), (44307/524288:ℚ), (-84603/262144:ℚ)]

private def mixed_10010101110 : ℚ := (197869/32768:ℚ)

private def form_10010101110 : CornerBilinear := cornerBilinearOf 0 shift_10010101110 mixed_10010101110

private theorem check_10010101110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101110) (cross:=mixed_10010101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101110) (ps:=profiles) box_10010101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt54 pt50 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw51,pw90,pw52,pw102] (by decide +kernel) (gx:=gap18Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_10010101111 : RayRectangle := box_1001010111.half false true

private def box_100101011110 : RayRectangle := box_10010101111.half false false

private def box_1001010111100 : RayRectangle := box_100101011110.half true false

private def pw252 := cornerPower qLo qHi (3/32:ℚ) (234754012125,234754012134) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (51687/524288:ℚ) (254231179983,254231179992) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (18919/524288:ℚ) (51691530440,51691530444) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (521753/524288:ℚ) (9923473470526,9923473470529) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (456217/524288:ℚ) (8021779433413,8021779433428) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw88,pw252,![pw253,pw254,pw255,pw256]⟩

private def pw257 := cornerPower qLo qHi (3367907/33554432:ℚ) (261571006948,261571006957) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (746467/33554432:ℚ) (24014315940,24014315944) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (33332253/33554432:ℚ) (9895255930755,9895255930759) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (29662237/33554432:ℚ) (8224918668607,8224918668621) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw195,pw252,![pw257,pw258,pw259,pw260]⟩

private def gap22Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (3/32:ℚ) pw89.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((3/32:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw89 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001010111100 : Fin 3 → ℚ := ![(14989983/16777216:ℚ), (-110231/131072:ℚ), (-22583/524288:ℚ)]

private def mixed_1001010111100 : ℚ := (140889/8192:ℚ)

private def form_1001010111100 : CornerBilinear := cornerBilinearOf 0 shift_1001010111100 mixed_1001010111100

private theorem check_1001010111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010111100) (cross:=mixed_1001010111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010111100) (ps:=profiles) box_1001010111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt50 pt56 pt52 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw51,pw89,pw42,pw102] (by decide +kernel) (gx:=gap20Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private def box_1001010111101 : RayRectangle := box_100101011110.half true true

private def pw261 := cornerPower qLo qHi (4311661/33554432:ℚ) (386929231331,386929231343) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (641645/33554432:ℚ) (18893531561,18893531564) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (33437075/33554432:ℚ) (9944622494122,9944622494125) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (28718483/33554432:ℚ) (7814027341780,7814027341796) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw195,pw38,![pw261,pw262,pw263,pw264]⟩

private def gap23Cap : ℚ := cornerBlendUpper qHi (3/32:ℚ) (1/8:ℚ) pw90.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((3/32:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw90 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001010111101 : Fin 3 → ℚ := ![(8371635/8388608:ℚ), (764843/262144:ℚ), (-151753/131072:ℚ)]

private def mixed_1001010111101 : ℚ := (-93773/4096:ℚ)

private def form_1001010111101 : CornerBilinear := cornerBilinearOf 0 shift_1001010111101 mixed_1001010111101

private theorem check_1001010111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010111101) (cross:=mixed_1001010111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010111101) (ps:=profiles) box_1001010111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt56 pt55 pt57 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw61,pw89,pw52,pw102] (by decide +kernel) (gx:=gap20Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private theorem check_100101011110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101011110 :=
  adaptiveCornerCheck_split box_100101011110 true check_1001010111100 check_1001010111101

private def box_100101011111 : RayRectangle := box_10010101111.half false true

private def box_1001010111110 : RayRectangle := box_100101011111.half true false

private def box_10010101111100 : RayRectangle := box_1001010111110.half false false

private def pw265 := cornerPower qLo qHi (351119/4194304:ℚ) (196186699133,196186699141) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (121743/4194304:ℚ) (36607530663,36607530667) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (4105329/4194304:ℚ) (9665869518994,9665869518999) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (3810417/4194304:ℚ) (8588692155469,8588692155481) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw238,pw50,![pw265,pw266,pw267,pw268]⟩

private def pw269 := cornerPower qLo qHi (1709927/16777216:ℚ) (267994328290,267994328300) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (268135/16777216:ℚ) (14217611258,14217611261) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (16640153/16777216:ℚ) (9870824788265,9870824788269) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (14936217/16777216:ℚ) (8317488939773,8317488939787) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw238,pw252,![pw269,pw270,pw271,pw272]⟩

private def pw273 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def pw274 := cornerPower (2-qHi) (2-qLo) (128:ℚ) (74915409236218,74915409240096) (by decide +kernel)

private def gap24Cap : ℚ := cornerBlendUpper qHi (-1/64:ℚ) (-1/128:ℚ) pw274.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((-1/128:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw274 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101111100 : Fin 3 → ℚ := ![(14907547/16777216:ℚ), (-151449/131072:ℚ), (-2439/131072:ℚ)]

private def mixed_10010101111100 : ℚ := (38429/2048:ℚ)

private def form_10010101111100 : CornerBilinear := cornerBilinearOf 0 shift_10010101111100 mixed_10010101111100

private theorem check_10010101111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101111100) (cross:=mixed_10010101111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101111100) (ps:=profiles) box_10010101111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt52 pt57 pt59 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw51,pw89,pw42,pw18] (by decide +kernel) (gx:=gap24Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private def box_10010101111101 : RayRectangle := box_1001010111110.half false true

private def pw275 := cornerPower qLo qHi (1787565/16777216:ℚ) (287534824997,287534825007) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (214701/16777216:ℚ) (9996476360,9996476363) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (16562515/16777216:ℚ) (9797930077231,9797930077235) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (14989651/16777216:ℚ) (8364699837114,8364699837127) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw19,pw252,![pw275,pw276,pw277,pw278]⟩

private def gap25Cap : ℚ := 4*(pw273.cert.values.hi)

private theorem gap25 : MomentBlendGap criticalQ ((-1/128:ℚ):ℝ) ((0:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_uniform pw273 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101111101 : Fin 3 → ℚ := ![(15099895/16777216:ℚ), (40899/131072:ℚ), (-108315/524288:ℚ)]

private def mixed_10010101111101 : ℚ := (-21701/4096:ℚ)

private def form_10010101111101 : CornerBilinear := cornerBilinearOf 0 shift_10010101111101 mixed_10010101111101

private theorem check_10010101111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101111101) (cross:=mixed_10010101111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101111101) (ps:=profiles) box_10010101111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt59 pt60 pt53 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw51,pw110,pw42,pw18] (by decide +kernel) (gx:=gap25Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private theorem check_1001010111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010111110 :=
  adaptiveCornerCheck_split box_1001010111110 false check_10010101111100 check_10010101111101

private def box_1001010111111 : RayRectangle := box_100101011111.half true true

private def pw279 := cornerPower qLo qHi (2201149/16777216:ℚ) (399900002787,399900002798) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (103997/16777216:ℚ) (3168689888,3168689891) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (16673219/16777216:ℚ) (9901931137838,9901931137841) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (14576067/16777216:ℚ) (8001864988770,8001864988785) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw19,pw38,![pw279,pw280,pw281,pw282]⟩

private def shift_1001010111111 : Fin 3 → ℚ := ![(7841795/8388608:ℚ), (-294837/262144:ℚ), (-9465/16384:ℚ)]

private def mixed_1001010111111 : ℚ := (58293/4096:ℚ)

private def form_1001010111111 : CornerBilinear := cornerBilinearOf 0 shift_1001010111111 mixed_1001010111111

private theorem check_1001010111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010111111) (cross:=mixed_1001010111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010111111) (ps:=profiles) box_1001010111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt57 pt58 pt61 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw61,pw110,pw42,pw102] (by decide +kernel) (gx:=gap21Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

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

private def pw283 := cornerPower qLo qHi (5300597/33554432:ℚ) (536749021236,536749021249) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (1106293/33554432:ℚ) (44799813066,44799813070) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (36642443/33554432:ℚ) (11497417322132,11497417322146) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (24059531/33554432:ℚ) (5902445467002,5902445467026) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw38,pw13,![pw283,pw284,pw285,pw286]⟩

private def pw287 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private def shift_10010110 : Fin 3 → ℚ := ![(15003969/16777216:ℚ), (623411/1048576:ℚ), (-606657/2097152:ℚ)]

private def mixed_10010110 : ℚ := (-514969/262144:ℚ)

private def form_10010110 : CornerBilinear := cornerBilinearOf 0 shift_10010110 mixed_10010110

private theorem check_10010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010110) (cross:=mixed_10010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010110) (ps:=profiles) box_10010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt39 pt44 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw155,pw155,pw287,pw68] (by decide +kernel) (gx:=gap3Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_10010111 : RayRectangle := box_1001011.half false true

private def box_100101110 : RayRectangle := box_10010111.half false false

private def pw288 := cornerPower qLo qHi (409947/2097152:ℚ) (752344243048,752344243064) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (16731/2097152:ℚ) (4726911617,4726911620) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (2211493/2097152:ℚ) (10877832238201,10877832238210) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (1556133/2097152:ℚ) (6231828501358,6231828501381) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw50,pw13,![pw288,pw289,pw290,pw291]⟩

private def shift_100101110 : Fin 3 → ℚ := ![(14898705/16777216:ℚ), (570779/1048576:ℚ), (-436223/1048576:ℚ)]

private def mixed_100101110 : ℚ := (-390379/131072:ℚ)

private def form_100101110 : CornerBilinear := cornerBilinearOf 0 shift_100101110 mixed_100101110

private theorem check_100101110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101110) (cross:=mixed_100101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101110) (ps:=profiles) box_100101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt63 pt54 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw67,pw90,pw28,pw17] (by decide +kernel) (gx:=gap5Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_100101111 : RayRectangle := box_10010111.half false true

private def box_1001011110 : RayRectangle := box_100101111.half true false

private def box_10010111100 : RayRectangle := box_1001011110.half false false

private def pw292 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (5162787/33554432:ℚ) (514799804243,514799804256) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (968483/33554432:ℚ) (36282731989,36282731994) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (34683101/33554432:ℚ) (10538354098696,10538354098703) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (26294493/33554432:ℚ) (6794790994904,6794790994925) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw50,pw292,![pw293,pw294,pw295,pw296]⟩

private def pw297 := cornerPower qLo qHi (90109/524288:ℚ) (613504721857,613504721871) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (8189/524288:ℚ) (13709459965,13709459969) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (532483/524288:ℚ) (10248871243487,10248871243492) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (417795/524288:ℚ) (6977697066574,6977697066593) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw88,pw292,![pw297,pw298,pw299,pw300]⟩

private def gap26Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (3/16:ℚ) pw51.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw51 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010111100 : Fin 3 → ℚ := ![(17074289/16777216:ℚ), (1479937/524288:ℚ), (-587085/524288:ℚ)]

private def mixed_10010111100 : ℚ := (-259973/16384:ℚ)

private def form_10010111100 : CornerBilinear := cornerBilinearOf 0 shift_10010111100 mixed_10010111100

private theorem check_10010111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010111100) (cross:=mixed_10010111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010111100) (ps:=profiles) box_10010111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt54 pt65 pt55 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw155,pw89,pw70,pw69] (by decide +kernel) (gx:=gap18Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private def box_10010111101 : RayRectangle := box_1001011110.half false true

private def pw301 := cornerPower qLo qHi (98067/524288:ℚ) (701572830963,701572830978) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (237/524288:ℚ) (49955490,49955493) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (524525/524288:ℚ) (10007165637469,10007165637472) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (426221/524288:ℚ) (7202052457701,7202052457720) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw19,pw292,![pw301,pw302,pw303,pw304]⟩

private def shift_10010111101 : Fin 3 → ℚ := ![(8061449/8388608:ℚ), (264273/262144:ℚ), (-412707/524288:ℚ)]

private def mixed_10010111101 : ℚ := (-85595/16384:ℚ)

private def form_10010111101 : CornerBilinear := cornerBilinearOf 0 shift_10010111101 mixed_10010111101

private theorem check_10010111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010111101) (cross:=mixed_10010111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010111101) (ps:=profiles) box_10010111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt55 pt66 pt62 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw155,pw110,pw52,pw69] (by decide +kernel) (gx:=gap19Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private theorem check_1001011110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001011110 :=
  adaptiveCornerCheck_split box_1001011110 false check_10010111100 check_10010111101

private def box_1001011111 : RayRectangle := box_100101111.half true true

private def pw305 := cornerPower qLo qHi (8252827/33554432:ℚ) (1082741067055,1082741067074) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (135781/33554432:ℚ) (1611855010,1611855013) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (33690213/33554432:ℚ) (10064212787273,10064212787277) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (25301605/33554432:ℚ) (6392646837591,6392646837613) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw19,pw13,![pw305,pw306,pw307,pw308]⟩

private def gap27Cap : ℚ := cornerBlendUpper qHi (3/16:ℚ) (1/4:ℚ) pw155.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((3/16:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw155 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001011111 : Fin 3 → ℚ := ![(16430545/16777216:ℚ), (1675597/1048576:ℚ), (-927963/1048576:ℚ)]

private def mixed_1001011111 : ℚ := (-290087/32768:ℚ)

private def form_1001011111 : CornerBilinear := cornerBilinearOf 0 shift_1001011111 mixed_1001011111

private theorem check_1001011111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001011111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001011111) (cross:=mixed_1001011111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001011111) (ps:=profiles) box_1001011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt65 pt64 pt67 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw39,pw110,pw70,pw17] (by decide +kernel) (gx:=gap6Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private theorem check_100101111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101111 :=
  adaptiveCornerCheck_split box_100101111 true check_1001011110 check_1001011111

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

private def pw309 := cornerPower qLo qHi (8471805/33554432:ℚ) (1128627738933,1128627738952) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (83197/33554432:ℚ) (741574490,741574493) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (41859843/33554432:ℚ) (14198158117755,14198158117791) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (16694019/33554432:ℚ) (3307172310572,3307172310600) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw309,pw310,pw311,pw312]⟩

private def pw313 := cornerPower (2-qHi) (2-qLo) (32/45:ℚ) (8680575036273,8680575036307) (by decide +kernel)

private def shift_100110 : Fin 3 → ℚ := ![(4507539/4194304:ℚ), (3816097/4194304:ℚ), (-723069/1048576:ℚ)]

private def mixed_100110 : ℚ := (-63597/32768:ℚ)

private def form_100110 : CornerBilinear := cornerBilinearOf 0 shift_100110 mixed_100110

private theorem check_100110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100110) (cross:=mixed_100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100110) (ps:=profiles) box_100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt35 pt39 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw196,pw196,pw313,pw78] (by decide +kernel) (gx:=gap2Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_100111 : RayRectangle := box_10011.half false true

private def box_1001110 : RayRectangle := box_100111.half false false

private def pw314 := cornerPower qLo qHi (2902861/8388608:ℚ) (1860151777589,1860151777613) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (242867/8388608:ℚ) (36460135605,36460135609) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (9680051/8388608:ℚ) (12547732283116,12547732283138) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (4437171/8388608:ℚ) (3644392571485,3644392571512) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw38,pw3,![pw314,pw315,pw316,pw317]⟩

private def shift_1001110 : Fin 3 → ℚ := ![(17166569/16777216:ℚ), (1476255/2097152:ℚ), (-1687957/2097152:ℚ)]

private def mixed_1001110 : ℚ := (-1259371/524288:ℚ)

private def form_1001110 : CornerBilinear := cornerBilinearOf 0 shift_1001110 mixed_1001110

private theorem check_1001110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001110) (cross:=mixed_1001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001110) (ps:=profiles) box_1001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt69 pt63 pt70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw111,pw51,pw30,pw29] (by decide +kernel) (gx:=gap3Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_1001111 : RayRectangle := box_100111.half false true

private def pw318 := cornerPower qLo qHi (13976669/33554432:ℚ) (2495545644097,2495545644123) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (2800547/33554432:ℚ) (195257087506,195257087514) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (36354979/33554432:ℚ) (11354784462713,11354784462725) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (19577763/33554432:ℚ) (4257352957892,4257352957920) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw19,pw3,![pw318,pw319,pw320,pw321]⟩

private def shift_1001111 : Fin 3 → ℚ := ![(14248231/16777216:ℚ), (-1442083/2097152:ℚ), (-764769/2097152:ℚ)]

private def mixed_1001111 : ℚ := (587005/524288:ℚ)

private def form_1001111 : CornerBilinear := cornerBilinearOf 0 shift_1001111 mixed_1001111

private theorem check_1001111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001111) (cross:=mixed_1001111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001111) (ps:=profiles) box_1001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt63 pt70 pt68 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw27,pw90,pw287,pw91] (by decide +kernel) (gx:=gap4Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private theorem check_100111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100111 :=
  adaptiveCornerCheck_split box_100111 false check_1001110 check_1001111

private theorem check_10011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10011 :=
  adaptiveCornerCheck_split box_10011 false check_100110 check_100111

private theorem check_1001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001 :=
  adaptiveCornerCheck_split box_1001 true check_10010 check_10011

private theorem check_100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100 :=
  adaptiveCornerCheck_split box_100 false check_1000 check_1001

private def box_101 : RayRectangle := box_10.half true true

private def box_1010 : RayRectangle := box_101.half false false

private def pw322 := cornerPower qLo qHi (5059233/33554432:ℚ) (498530178139,498530178152) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (62049631/33554432:ℚ) (26495251536635,26495251536811) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw322,pw322,pw323,pw322]⟩

private def pw324 := cornerPower qLo qHi (15299243/33554432:ℚ) (2880056920895,2880056920922) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (1477973/33554432:ℚ) (70902031192,70902031197) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (51809621/33554432:ℚ) (19907643525059,19907643525155) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw324,pw325,pw326,pw325]⟩

private def pw327 := cornerPower (2-qHi) (2-qLo) (8/15:ℚ) (7703609050871,7703609050926) (by decide +kernel)

private def shift_1010 : Fin 3 → ℚ := ![(26449729/16777216:ℚ), (5404329/4194304:ℚ), (-9217275/8388608:ℚ)]

private def mixed_1010 : ℚ := (-3165015/2097152:ℚ)

private def form_1010 : CornerBilinear := cornerBilinearOf 0 shift_1010 mixed_1010

private theorem check_1010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010) (cross:=mixed_1010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010) (ps:=profiles) box_1010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt72 pt35 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw96,pw327,pw186] (by decide +kernel) (gx:=gap0Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_1011 : RayRectangle := box_101.half false true

private def pw328 := cornerPower qLo qHi (23777779/33554432:ℚ) (5793266664734,5793266664758) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (9776653/33554432:ℚ) (1416308865838,1416308865860) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (43331085/33554432:ℚ) (14997178692517,14997178692561) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw19,pw0,![pw328,pw329,pw330,pw329]⟩

private def pw331 := cornerPower (2-qHi) (2-qLo) (16/25:ℚ) (8309165726911,8309165726954) (by decide +kernel)

private def shift_1011 : Fin 3 → ℚ := ![(12601657/16777216:ℚ), (-1519707/4194304:ℚ), (-706251/4194304:ℚ)]

private def mixed_1011 : ℚ := (1474743/4194304:ℚ)

private def form_1011 : CornerBilinear := cornerBilinearOf 0 shift_1011 mixed_1011

private theorem check_1011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1011) (cross:=mixed_1011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1011) (ps:=profiles) box_1011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt73 pt71 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw134,pw331,pw62] (by decide +kernel) (gx:=gap1Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private theorem check_101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_101 :=
  adaptiveCornerCheck_split box_101 false check_1010 check_1011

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

private def pw332 := cornerPower qLo qHi (2223317/16777216:ℚ) (406302112025,406302112037) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (126165/16777216:ℚ) (4304143566,4304143569) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (14553899/16777216:ℚ) (7982585163156,7982585163171) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (16651051/16777216:ℚ) (9881072929396,9881072929400) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw38,pw19,![pw332,pw333,pw334,pw335]⟩

private def pw336 := cornerPower qLo qHi (2943377/16777216:ℚ) (633823078293,633823078308) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (202351/16777216:ℚ) (9100555429,9100555432) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (14882415/16777216:ℚ) (8270052617854,8270052617867) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (15930991/16777216:ℚ) (9212439177575,9212439177583) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw38,pw50,![pw336,pw337,pw338,pw339]⟩

private def gap28Cap : ℚ := 4*(pw88.cert.values.hi)

private theorem gap28 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_uniform pw88 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000 : Fin 3 → ℚ := ![(14802237/16777216:ℚ), (-374503/2097152:ℚ), (20257/262144:ℚ)]

private def mixed_110000000 : ℚ := (-118143/32768:ℚ)

private def form_110000000 : CornerBilinear := cornerBilinearOf 0 shift_110000000 mixed_110000000

private theorem check_110000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000) (cross:=mixed_110000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000) (ps:=profiles) box_110000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt53 pt75 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw155,pw89,pw42,pw42] (by decide +kernel) (gx:=gap13Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private def box_110000001 : RayRectangle := box_11000000.half true true

private def box_1100000010 : RayRectangle := box_110000001.half false false

private def box_11000000100 : RayRectangle := box_1100000010.half false false

private def box_110000001000 : RayRectangle := box_11000000100.half false false

private def pw340 := cornerPower qLo qHi (100799/1048576:ℚ) (244267334901,244267334910) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (18879/1048576:ℚ) (17172805574,17172805578) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (1013313/1048576:ℚ) (9472253739808,9472253739815) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (964161/1048576:ℚ) (8754423612480,8754423612491) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw195,pw50,![pw340,pw341,pw342,pw343]⟩

private def pw344 := cornerPower qLo qHi (4730297/33554432:ℚ) (448142835406,448142835418) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (11705/33554432:ℚ) (33127201,33127204) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (33018439/33554432:ℚ) (9748006181279,9748006181284) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (29348423/33554432:ℚ) (8087428671148,8087428671162) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw195,pw38,![pw344,pw345,pw346,pw347]⟩

private def gap29Cap : ℚ := 4*(pw238.cert.values.hi)

private theorem gap29 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_uniform pw238 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_110000001000 : Fin 3 → ℚ := ![(3823615/4194304:ℚ), (24061/262144:ℚ), (-411195/1048576:ℚ)]

private def mixed_110000001000 : ℚ := (-22479/8192:ℚ)

private def form_110000001000 : CornerBilinear := cornerBilinearOf 0 shift_110000001000 mixed_110000001000

private theorem check_110000001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000001000) (cross:=mixed_110000001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000001000) (ps:=profiles) box_110000001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt53 pt62 pt77 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw61,pw110,pw42,pw18] (by decide +kernel) (gx:=gap29Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_110000001001 : RayRectangle := box_11000000100.half false true

private def pw348 := cornerPower qLo qHi (1766685/16777216:ℚ) (282229775719,282229775728) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (193821/16777216:ℚ) (8500058768,8500058772) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (16059107/16777216:ℚ) (9330138343226,9330138343233) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (15534819/16777216:ℚ) (8851982385290,8851982385300) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw88,pw50,![pw348,pw349,pw350,pw351]⟩

private def pw352 := cornerPower qLo qHi (2601177/16777216:ℚ) (521067063388,521067063402) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (20263/16777216:ℚ) (237166760,237166763) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (16273191/16777216:ℚ) (9528043380569,9528043380576) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (14700327/16777216:ℚ) (8110253050266,8110253050280) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw88,pw38,![pw352,pw353,pw354,pw355]⟩

private def gap30Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (1/32:ℚ) pw239.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw239 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000001001 : Fin 3 → ℚ := ![(3799981/4194304:ℚ), (118597/262144:ℚ), (-145949/524288:ℚ)]

private def mixed_110000001001 : ℚ := (-164255/16384:ℚ)

private def form_110000001001 : CornerBilinear := cornerBilinearOf 0 shift_110000001001 mixed_110000001001

private theorem check_110000001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000001001) (cross:=mixed_110000001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000001001) (ps:=profiles) box_110000001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt77 pt78 pt79 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw61,pw110,pw42,pw18] (by decide +kernel) (gx:=gap30Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private theorem check_11000000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000100 :=
  adaptiveCornerCheck_split box_11000000100 false check_110000001000 check_110000001001

private def box_11000000101 : RayRectangle := box_1100000010.half false true

private def pw356 := cornerPower qLo qHi (2127577/16777216:ℚ) (378922832555,378922832566) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (30425/16777216:ℚ) (451691843,451691846) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (15698215/16777216:ℚ) (9000004569382,9000004569391) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw50,pw50,![pw356,pw357,pw358,pw358]⟩

private def pw359 := cornerPower qLo qHi (5975363/33554432:ℚ) (649010807046,649010807061) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (316093/33554432:ℚ) (6151329274,6151329277) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (31773373/33554432:ℚ) (9171865428562,9171865428570) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (29676221/33554432:ℚ) (8231065311670,8231065311684) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw50,pw38,![pw359,pw360,pw361,pw362]⟩

private def shift_11000000101 : Fin 3 → ℚ := ![(15583389/16777216:ℚ), (-146271/524288:ℚ), (-569183/1048576:ℚ)]

private def mixed_11000000101 : ℚ := (-51225/32768:ℚ)

private def form_11000000101 : CornerBilinear := cornerBilinearOf 0 shift_11000000101 mixed_11000000101

private theorem check_11000000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000101) (cross:=mixed_11000000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000101) (ps:=profiles) box_11000000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt79 pt80 pt81 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw155,pw110,pw42,pw18] (by decide +kernel) (gx:=gap16Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private theorem check_1100000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000010 :=
  adaptiveCornerCheck_split box_1100000010 false check_11000000100 check_11000000101

private def box_1100000011 : RayRectangle := box_110000001.half false true

private def pw363 := cornerPower qLo qHi (908295/4194304:ℚ) (884909058152,884909058170) (by decide +kernel)

private def pw364 := cornerPower qLo qHi (140281/4194304:ℚ) (45828175713,45828175718) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (3810297/4194304:ℚ) (8588263458150,8588263458161) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw38,pw38,![pw363,pw364,pw365,pw365]⟩

private def shift_1100000011 : Fin 3 → ℚ := ![(8107237/8388608:ℚ), (-923627/1048576:ℚ), (-253059/262144:ℚ)]

private def mixed_1100000011 : ℚ := (340603/65536:ℚ)

private def form_1100000011 : CornerBilinear := cornerBilinearOf 0 shift_1100000011 mixed_1100000011

private theorem check_1100000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000011) (cross:=mixed_1100000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000011) (ps:=profiles) box_1100000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt81 pt82 pt76 pt83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw67,pw89,pw79,pw79] (by decide +kernel) (gx:=gap17Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private theorem check_110000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000001 :=
  adaptiveCornerCheck_split box_110000001 false check_1100000010 check_1100000011

private theorem check_11000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000 :=
  adaptiveCornerCheck_split box_11000000 true check_110000000 check_110000001

private def box_11000001 : RayRectangle := box_1100000.half false true

private def pw366 := cornerPower qLo qHi (1182517/4194304:ℚ) (1344325349477,1344325349498) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (390347/4194304:ℚ) (232045051696,232045051705) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (3536075/4194304:ℚ) (7629452224253,7629452224270) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (4060363/4194304:ℚ) (9498606258190,9498606258196) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw13,pw38,![pw366,pw367,pw368,pw369]⟩

private def shift_11000001 : Fin 3 → ℚ := ![(3824953/4194304:ℚ), (-436039/1048576:ℚ), (-374507/524288:ℚ)]

private def mixed_11000001 : ℚ := (387727/131072:ℚ)

private def form_11000001 : CornerBilinear := cornerBilinearOf 0 shift_11000001 mixed_11000001

private theorem check_11000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000001) (cross:=mixed_11000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000001) (ps:=profiles) box_11000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt75 pt83 pt31 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw134,pw90,pw18,pw52] (by decide +kernel) (gx:=gap14Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private theorem check_1100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000 :=
  adaptiveCornerCheck_split box_1100000 false check_11000000 check_11000001

private def box_1100001 : RayRectangle := box_110000.half true true

private def box_11000010 : RayRectangle := box_1100001.half false false

private def box_110000100 : RayRectangle := box_11000010.half false false

private def box_1100001000 : RayRectangle := box_110000100.half true false

private def box_11000010000 : RayRectangle := box_1100001000.half false false

private def pw370 := cornerPower qLo qHi (6750657/33554432:ℚ) (787455486413,787455486430) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (589375/33554432:ℚ) (16512890724,16512890728) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (33095231/33554432:ℚ) (9783963678420,9783963678425) (by decide +kernel)

private def pw373 := cornerPower qLo qHi (27852351/33554432:ℚ) (7443813823669,7443813823686) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw88,pw292,![pw370,pw371,pw372,pw373]⟩

private def shift_11000010000 : Fin 3 → ℚ := ![(8061449/8388608:ℚ), (-463571/262144:ℚ), (-412707/524288:ℚ)]

private def mixed_11000010000 : ℚ := (325687/32768:ℚ)

private def form_11000010000 : CornerBilinear := cornerBilinearOf 0 shift_11000010000 mixed_11000010000

private theorem check_11000010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000010000) (cross:=mixed_11000010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000010000) (ps:=profiles) box_11000010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt62 pt67 pt80 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw67,pw110,pw52,pw102] (by decide +kernel) (gx:=gap15Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private def box_11000010001 : RayRectangle := box_1100001000.half false true

private def pw374 := cornerPower qLo qHi (7385453/33554432:ℚ) (908006249535,908006249553) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (1003155/33554432:ℚ) (38362944349,38362944354) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (32460435/33554432:ℚ) (9488194600258,9488194600265) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (28266131/33554432:ℚ) (7619849737329,7619849737346) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw50,pw292,![pw374,pw375,pw376,pw377]⟩

private def shift_11000010001 : Fin 3 → ℚ := ![(15720903/16777216:ℚ), (-525147/524288:ℚ), (-159485/262144:ℚ)]

private def mixed_11000010001 : ℚ := (138213/32768:ℚ)

private def form_11000010001 : CornerBilinear := cornerBilinearOf 0 shift_11000010001 mixed_11000010001

private theorem check_11000010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000010001) (cross:=mixed_11000010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000010001) (ps:=profiles) box_11000010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt80 pt85 pt82 pt86 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw39,pw110,pw42,pw102] (by decide +kernel) (gx:=gap16Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private theorem check_1100001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100001000 :=
  adaptiveCornerCheck_split box_1100001000 false check_11000010000 check_11000010001

private def box_1100001001 : RayRectangle := box_110000100.half true true

private def box_11000010010 : RayRectangle := box_1100001001.half false false

private def pw378 := cornerPower qLo qHi (4257165/16777216:ℚ) (1137620121553,1137620121572) (by decide +kernel)

private def pw379 := cornerPower qLo qHi (461427/16777216:ℚ) (33610946854,33610946858) (by decide +kernel)

private def pw380 := cornerPower qLo qHi (16714355/16777216:ℚ) (9940679617575,9940679617579) (by decide +kernel)

private def pw381 := cornerPower qLo qHi (13044339/16777216:ℚ) (6710688119045,6710688119066) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw88,pw13,![pw378,pw379,pw380,pw381]⟩

private def shift_11000010010 : Fin 3 → ℚ := ![(16430545/16777216:ℚ), (-588679/524288:ℚ), (-927963/1048576:ℚ)]

private def mixed_11000010010 : ℚ := (106433/16384:ℚ)

private def form_11000010010 : CornerBilinear := cornerBilinearOf 0 shift_11000010010 mixed_11000010010

private theorem check_11000010010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000010010) (cross:=mixed_11000010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000010010) (ps:=profiles) box_11000010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt67 pt68 pt85 pt87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw196,pw110,pw52,pw17] (by decide +kernel) (gx:=gap15Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private def box_11000010011 : RayRectangle := box_1100001001.half false true

private def pw382 := cornerPower qLo qHi (4342955/16777216:ℚ) (1174169301604,1174169301624) (by decide +kernel)

private def pw383 := cornerPower qLo qHi (899925/16777216:ℚ) (96891040617,96891040623) (by decide +kernel)

private def pw384 := cornerPower qLo qHi (16628565/16777216:ℚ) (9859932098588,9859932098592) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (13482837/16777216:ℚ) (7071733087483,7071733087503) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw50,pw13,![pw382,pw383,pw384,pw385]⟩

private def shift_11000010011 : Fin 3 → ℚ := ![(8671011/8388608:ℚ), (-375039/131072:ℚ), (-1178313/1048576:ℚ)]

private def mixed_11000010011 : ℚ := (28951/2048:ℚ)

private def form_11000010011 : CornerBilinear := cornerBilinearOf 0 shift_11000010011 mixed_11000010011

private theorem check_11000010011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000010011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000010011) (cross:=mixed_11000010011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000010011) (ps:=profiles) box_11000010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt85 pt87 pt86 pt88 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw196,pw89,pw42,pw17] (by decide +kernel) (gx:=gap16Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private theorem check_1100001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100001001 :=
  adaptiveCornerCheck_split box_1100001001 false check_11000010010 check_11000010011

private theorem check_110000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000100 :=
  adaptiveCornerCheck_split box_110000100 true check_1100001000 check_1100001001

private def box_110000101 : RayRectangle := box_11000010.half false true

private def pw386 := cornerPower qLo qHi (611131/2097152:ℚ) (1416640204293,1416640204315) (by decide +kernel)

private def pw387 := cornerPower qLo qHi (175301/2097152:ℚ) (195729044722,195729044730) (by decide +kernel)

private def pw388 := cornerPower qLo qHi (2010309/2097152:ℚ) (9351662998387,9351662998394) (by decide +kernel)

private def pw389 := cornerPower qLo qHi (1748165/2097152:ℚ) (7493982865991,7493982866009) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw38,pw13,![pw386,pw387,pw388,pw389]⟩

private def shift_110000101 : Fin 3 → ℚ := ![(468819/524288:ℚ), (-27577/65536:ℚ), (-406103/1048576:ℚ)]

private def mixed_110000101 : ℚ := (198811/131072:ℚ)

private def form_110000101 : CornerBilinear := cornerBilinearOf 0 shift_110000101 mixed_110000101

private theorem check_110000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000101) (cross:=mixed_110000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000101) (ps:=profiles) box_110000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt82 pt88 pt83 pt89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw134,pw90,pw42,pw18] (by decide +kernel) (gx:=gap17Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_11000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000010 :=
  adaptiveCornerCheck_split box_11000010 false check_110000100 check_110000101

private def box_11000011 : RayRectangle := box_1100001.half false true

private def pw390 := cornerPower qLo qHi (5896147/16777216:ℚ) (1906280278757,1906280278781) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (2492461/16777216:ℚ) (486974237985,486974237998) (by decide +kernel)

private def pw392 := cornerPower qLo qHi (15075373/16777216:ℚ) (8440644167836,8440644167849) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw390,pw391,pw392,pw392]⟩

private def shift_11000011 : Fin 3 → ℚ := ![(7197973/8388608:ℚ), (-138101/1048576:ℚ), (-297081/1048576:ℚ)]

private def mixed_11000011 : ℚ := (89789/131072:ℚ)

private def form_11000011 : CornerBilinear := cornerBilinearOf 0 shift_11000011 mixed_11000011

private theorem check_11000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000011) (cross:=mixed_11000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000011) (ps:=profiles) box_11000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt83 pt89 pt84 pt90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw111,pw61,pw79,pw79] (by decide +kernel) (gx:=gap14Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_1100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100001 :=
  adaptiveCornerCheck_split box_1100001 false check_11000010 check_11000011

private theorem check_110000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000 :=
  adaptiveCornerCheck_split box_110000 true check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half false true

private def pw393 := cornerPower qLo qHi (15866515/33554432:ℚ) (3051138138816,3051138138843) (by decide +kernel)

private def pw394 := cornerPower qLo qHi (9299309/33554432:ℚ) (1308282843031,1308282843051) (by decide +kernel)

private def pw395 := cornerPower qLo qHi (26076525/33554432:ℚ) (6705734092917,6705734092938) (by decide +kernel)

private def pw396 := cornerPower qLo qHi (34465133/33554432:ℚ) (10433576876030,10433576876036) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw393,pw394,pw395,pw396]⟩

private def shift_110001 : Fin 3 → ℚ := ![(13462655/16777216:ℚ), (93001/4194304:ℚ), (-26151/524288:ℚ)]

private def mixed_110001 : ℚ := (13541/524288:ℚ)

private def form_110001 : CornerBilinear := cornerBilinearOf 0 shift_110001 mixed_110001

private theorem check_110001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110001) (cross:=mixed_110001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110001) (ps:=profiles) box_110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt90 pt32 pt91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw14,pw196,pw102,pw41] (by decide +kernel) (gx:=gap11Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_11000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000 :=
  adaptiveCornerCheck_split box_11000 false check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half true true

private def box_110010 : RayRectangle := box_11001.half false false

private def box_1100100 : RayRectangle := box_110010.half false false

private def box_11001000 : RayRectangle := box_1100100.half false false

private def box_110010000 : RayRectangle := box_11001000.half true false

private def box_1100100000 : RayRectangle := box_110010000.half false false

private def pw397 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw398 := cornerPower qLo qHi (11237429/33554432:ℚ) (1766084056669,1766084056693) (by decide +kernel)

private def pw399 := cornerPower qLo qHi (1345483/33554432:ℚ) (61095718147,61095718152) (by decide +kernel)

private def pw400 := cornerPower qLo qHi (34899915/33554432:ℚ) (10642959432101,10642959432108) (by decide +kernel)

private def pw401 := cornerPower qLo qHi (22317003/33554432:ℚ) (5239392333456,5239392333482) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw19,pw397,![pw398,pw399,pw400,pw401]⟩

private def pw402 := cornerPower qLo qHi (11826685/33554432:ℚ) (1915099340732,1915099340757) (by decide +kernel)

private def pw403 := cornerPower qLo qHi (1804803/33554432:ℚ) (97313985630,97313985636) (by decide +kernel)

private def pw404 := cornerPower qLo qHi (34310659/33554432:ℚ) (10359555424656,10359555424662) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (22776323/33554432:ℚ) (5411332978279,5411332978305) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw88,pw397,![pw402,pw403,pw404,pw405]⟩

private def gap31Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw39.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw39 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100100000 : Fin 3 → ℚ := ![(14493593/16777216:ℚ), (918291/524288:ℚ), (-443725/1048576:ℚ)]

private def mixed_1100100000 : ℚ := (-327753/65536:ℚ)

private def form_1100100000 : CornerBilinear := cornerBilinearOf 0 shift_1100100000 mixed_1100100000

private theorem check_1100100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100100000) (cross:=mixed_1100100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100100000) (ps:=profiles) box_1100100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt68 pt92 pt87 pt93 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw111,pw89,pw70,pw91] (by decide +kernel) (gx:=gap15Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private def box_1100100001 : RayRectangle := box_110010000.half false true

private def pw406 := cornerPower qLo qHi (12391661/33554432:ℚ) (2062115278972,2062115278997) (by decide +kernel)

private def pw407 := cornerPower qLo qHi (2288403/33554432:ℚ) (141771580172,141771580179) (by decide +kernel)

private def pw408 := cornerPower qLo qHi (33745683/33554432:ℚ) (10090488968773,10090488968776) (by decide +kernel)

private def pw409 := cornerPower qLo qHi (23259923/33554432:ℚ) (5594567289263,5594567289288) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw50,pw397,![pw406,pw407,pw408,pw409]⟩

private def shift_1100100001 : Fin 3 → ℚ := ![(111503/131072:ℚ), (284875/131072:ℚ), (-821807/2097152:ℚ)]

private def mixed_1100100001 : ℚ := (-98349/16384:ℚ)

private def form_1100100001 : CornerBilinear := cornerBilinearOf 0 shift_1100100001 mixed_1100100001

private theorem check_1100100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100100001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100100001) (cross:=mixed_1100100001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100100001) (ps:=profiles) box_1100100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt87 pt93 pt88 pt94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw111,pw90,pw52,pw68] (by decide +kernel) (gx:=gap16Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private theorem check_110010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110010000 :=
  adaptiveCornerCheck_split box_110010000 false check_1100100000 check_1100100001

private def box_110010001 : RayRectangle := box_11001000.half true true

private def pw410 := cornerPower qLo qHi (15046675/33554432:ℚ) (2805063776636,2805063776663) (by decide +kernel)

private def pw411 := cornerPower qLo qHi (3827693/33554432:ℚ) (320388616313,320388616324) (by decide +kernel)

private def pw412 := cornerPower qLo qHi (35284973/33554432:ℚ) (10829674888419,10829674888428) (by decide +kernel)

private def pw413 := cornerPower qLo qHi (20604909/33554432:ℚ) (4616766651016,4616766651043) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw50,pw3,![pw410,pw411,pw412,pw413]⟩

private def gap32Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw111.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw111 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110010001 : Fin 3 → ℚ := ![(13757507/16777216:ℚ), (-179167/524288:ℚ), (-80261/262144:ℚ)]

private def mixed_110010001 : ℚ := (42113/65536:ℚ)

private def form_110010001 : CornerBilinear := cornerBilinearOf 0 shift_110010001 mixed_110010001

private theorem check_110010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110010001) (cross:=mixed_110010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110010001) (ps:=profiles) box_110010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt92 pt71 pt94 pt95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw51,pw28,pw29] (by decide +kernel) (gx:=gap28Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private theorem check_11001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001000 :=
  adaptiveCornerCheck_split box_11001000 true check_110010000 check_110010001

private def box_11001001 : RayRectangle := box_1100100.half false true

private def box_110010010 : RayRectangle := box_11001001.half true false

private def pw414 := cornerPower qLo qHi (12617953/33554432:ℚ) (2122119153100,2122119153125) (by decide +kernel)

private def pw415 := cornerPower qLo qHi (4159263/33554432:ℚ) (365478126717,365478126728) (by decide +kernel)

private def pw416 := cornerPower qLo qHi (33519391/33554432:ℚ) (9983453242523,9983453242526) (by decide +kernel)

private def pw417 := cornerPower qLo qHi (25130783/33554432:ℚ) (6324375848353,6324375848375) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw38,pw397,![pw414,pw415,pw416,pw417]⟩

private def shift_110010010 : Fin 3 → ℚ := ![(9163391/8388608:ℚ), (-887699/524288:ℚ), (-2474493/2097152:ℚ)]

private def mixed_110010010 : ℚ := (432947/65536:ℚ)

private def form_110010010 : CornerBilinear := cornerBilinearOf 0 shift_110010010 mixed_110010010

private theorem check_110010010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110010010) (cross:=mixed_110010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110010010) (ps:=profiles) box_110010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt88 pt94 pt89 pt96 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw186,pw51,pw52,pw17] (by decide +kernel) (gx:=gap17Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private def box_110010011 : RayRectangle := box_11001001.half true true

private def pw418 := cornerPower qLo qHi (1991713/4194304:ℚ) (3071641957019,3071641957046) (by decide +kernel)

private def pw419 := cornerPower qLo qHi (629727/4194304:ℚ) (495189412338,495189412351) (by decide +kernel)

private def pw420 := cornerPower qLo qHi (4299743/4194304:ℚ) (10401357089070,10401357089076) (by decide +kernel)

private def pw421 := cornerPower qLo qHi (2726879/4194304:ℚ) (5053839705794,5053839705820) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw38,pw3,![pw418,pw419,pw420,pw421]⟩

private def shift_110010011 : Fin 3 → ℚ := ![(5297339/8388608:ℚ), (2804495/1048576:ℚ), (102875/2097152:ℚ)]

private def mixed_110010011 : ℚ := (-660737/131072:ℚ)

private def form_110010011 : CornerBilinear := cornerBilinearOf 0 shift_110010011 mixed_110010011

private theorem check_110010011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110010011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110010011) (cross:=mixed_110010011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110010011) (ps:=profiles) box_110010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt94 pt95 pt96 pt97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw14,pw61,pw70,pw178] (by decide +kernel) (gx:=gap17Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private theorem check_11001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001001 :=
  adaptiveCornerCheck_split box_11001001 true check_110010010 check_110010011

private theorem check_1100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100100 :=
  adaptiveCornerCheck_split box_1100100 false check_11001000 check_11001001

private def box_1100101 : RayRectangle := box_110010.half false true

private def box_11001010 : RayRectangle := box_1100101.half true false

private def box_110010100 : RayRectangle := box_11001010.half true false

private def pw422 := cornerPower qLo qHi (5/16:ℚ) (1582545579396,1582545579418) (by decide +kernel)

private def pw423 := cornerPower qLo qHi (5487015/16777216:ℚ) (1700924200132,1700924200156) (by decide +kernel)

private def pw424 := cornerPower qLo qHi (1853017/16777216:ℚ) (304399335864,304399335874) (by decide +kernel)

private def pw425 := cornerPower qLo qHi (16533081/16777216:ℚ) (9770346507124,9770346507129) (by decide +kernel)

private def pw426 := cornerPower qLo qHi (13387353/16777216:ℚ) (6992520757050,6992520757070) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw38,pw422,![pw423,pw424,pw425,pw426]⟩

private def pw427 := cornerPower qLo qHi (12933715/33554432:ℚ) (2206903569814,2206903569840) (by decide +kernel)

private def pw428 := cornerPower qLo qHi (5940653/33554432:ℚ) (643045646185,643045646200) (by decide +kernel)

private def pw429 := cornerPower qLo qHi (31106477/33554432:ℚ) (8868623473831,8868623473841) (by decide +kernel)

private def pw430 := cornerPower qLo qHi (29009325/33554432:ℚ) (7939824913729,7939824913744) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw13,pw422,![pw427,pw428,pw429,pw430]⟩

private def gap33Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (5/16:ℚ) pw39.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((5/16:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw39 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110010100 : Fin 3 → ℚ := ![(7007553/8388608:ℚ), (-67549/1048576:ℚ), (-201871/1048576:ℚ)]

private def mixed_110010100 : ℚ := (54513/131072:ℚ)

private def form_110010100 : CornerBilinear := cornerBilinearOf 0 shift_110010100 mixed_110010100

private theorem check_110010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110010100) (cross:=mixed_110010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110010100) (ps:=profiles) box_110010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt89 pt98 pt90 pt99 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw186,pw155,pw42,pw102] (by decide +kernel) (gx:=gap14Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private def box_110010101 : RayRectangle := box_11001010.half true true

private def pw431 := cornerPower qLo qHi (7031853/16777216:ℚ) (2520221621004,2520221621030) (by decide +kernel)

private def pw432 := cornerPower qLo qHi (3453907/16777216:ℚ) (816708486671,816708486688) (by decide +kernel)

private def pw433 := cornerPower qLo qHi (16036819/16777216:ℚ) (9309622922835,9309622922843) (by decide +kernel)

private def pw434 := cornerPower qLo qHi (13939667/16777216:ℚ) (7455246973426,7455246973443) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw13,pw397,![pw431,pw432,pw433,pw434]⟩

private def gap34Cap : ℚ := cornerBlendUpper qHi (5/16:ℚ) (3/8:ℚ) pw134.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((5/16:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw134 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110010101 : Fin 3 → ℚ := ![(9276073/8388608:ℚ), (-2432193/2097152:ℚ), (-1109279/1048576:ℚ)]

private def mixed_110010101 : ℚ := (128483/32768:ℚ)

private def form_110010101 : CornerBilinear := cornerBilinearOf 0 shift_110010101 mixed_110010101

private theorem check_110010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110010101) (cross:=mixed_110010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110010101) (ps:=profiles) box_110010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt98 pt96 pt99 pt100 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw27,pw67,pw42,pw69] (by decide +kernel) (gx:=gap14Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

private theorem check_11001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001010 :=
  adaptiveCornerCheck_split box_11001010 true check_110010100 check_110010101

private def box_11001011 : RayRectangle := box_1100101.half true true

private def pw435 := cornerPower qLo qHi (16742703/33554432:ℚ) (3322471601009,3322471601037) (by decide +kernel)

private def pw436 := cornerPower qLo qHi (8423121/33554432:ℚ) (1118365340579,1118365340598) (by decide +kernel)

private def pw437 := cornerPower qLo qHi (33588945/33554432:ℚ) (10016307313667,10016307313670) (by decide +kernel)

private def pw438 := cornerPower qLo qHi (25200337/33554432:ℚ) (6352141254875,6352141254898) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw435,pw436,pw437,pw438]⟩

private def shift_11001011 : Fin 3 → ℚ := ![(17462531/16777216:ℚ), (-1258863/2097152:ℚ), (-1855353/2097152:ℚ)]

private def mixed_11001011 : ℚ := (318377/131072:ℚ)

private def form_11001011 : CornerBilinear := cornerBilinearOf 0 shift_11001011 mixed_11001011

private theorem check_11001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11001011) (cross:=mixed_11001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11001011) (ps:=profiles) box_11001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt96 pt97 pt100 pt101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw14,pw196,pw52,pw17] (by decide +kernel) (gx:=gap14Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private theorem check_1100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100101 :=
  adaptiveCornerCheck_split box_1100101 true check_11001010 check_11001011

private theorem check_110010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110010 :=
  adaptiveCornerCheck_split box_110010 false check_1100100 check_1100101

private def box_110011 : RayRectangle := box_11001.half false true

private def box_1100110 : RayRectangle := box_110011.half true false

private def pw439 := cornerPower qLo qHi (17615195/33554432:ℚ) (3601044870660,3601044870688) (by decide +kernel)

private def pw440 := cornerPower qLo qHi (11744933/33554432:ℚ) (1894159861542,1894159861566) (by decide +kernel)

private def pw441 := cornerPower qLo qHi (28522149/33554432:ℚ) (7729527119771,7729527119787) (by decide +kernel)

private def pw442 := cornerPower qLo qHi (32716453/33554432:ℚ) (9607077212375,9607077212380) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw3,pw397,![pw439,pw440,pw441,pw442]⟩

private def shift_1100110 : Fin 3 → ℚ := ![(14647431/16777216:ℚ), (-925381/4194304:ℚ), (-21781/65536:ℚ)]

private def mixed_1100110 : ℚ := (130683/131072:ℚ)

private def form_1100110 : CornerBilinear := cornerBilinearOf 0 shift_1100110 mixed_1100110

private theorem check_1100110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100110) (cross:=mixed_1100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100110) (ps:=profiles) box_1100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt90 pt100 pt91 pt102 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw111,pw79,pw52] (by decide +kernel) (gx:=gap11Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private def box_1100111 : RayRectangle := box_110011.half true true

private def box_11001110 : RayRectangle := box_1100111.half false false

private def pw443 := cornerPower qLo qHi (7938889/16777216:ℚ) (3054571690190,3054571690217) (by decide +kernel)

private def pw444 := cornerPower qLo qHi (4644023/16777216:ℚ) (1305772285696,1305772285717) (by decide +kernel)

private def pw445 := cornerPower qLo qHi (15129783/16777216:ℚ) (8488979334902,8488979334914) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw397,pw397,![pw443,pw444,pw445,pw445]⟩

private def pw446 := cornerPower qLo qHi (9036559/16777216:ℚ) (3750541167663,3750541167691) (by decide +kernel)

private def pw447 := cornerPower qLo qHi (5643505/16777216:ℚ) (1778450318058,1778450318081) (by decide +kernel)

private def pw448 := cornerPower qLo qHi (16129265/16777216:ℚ) (9394825360225,9394825360232) (by decide +kernel)

private def pw449 := cornerPower qLo qHi (14032113/16777216:ℚ) (7533762864886,7533762864903) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw397,pw3,![pw446,pw447,pw448,pw449]⟩

private def shift_11001110 : Fin 3 → ℚ := ![(17280587/16777216:ℚ), (-1167891/2097152:ℚ), (-1549159/2097152:ℚ)]

private def mixed_11001110 : ℚ := (483657/262144:ℚ)

private def form_11001110 : CornerBilinear := cornerBilinearOf 0 shift_11001110 mixed_11001110

private theorem check_11001110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11001110) (cross:=mixed_11001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11001110) (ps:=profiles) box_11001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt100 pt101 pt103 pt104 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw40,pw52,pw102] (by decide +kernel) (gx:=gap31Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private def box_11001111 : RayRectangle := box_1100111.half false true

private def pw450 := cornerPower qLo qHi (9892665/16777216:ℚ) (4329115293572,4329115293599) (by decide +kernel)

private def pw451 := cornerPower qLo qHi (6884551/16777216:ℚ) (2437060616195,2437060616221) (by decide +kernel)

private def pw452 := cornerPower qLo qHi (15273159/16777216:ℚ) (8616834629385,8616834629396) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw450,pw451,pw452,pw452]⟩

private def shift_11001111 : Fin 3 → ℚ := ![(6462277/8388608:ℚ), (35515/262144:ℚ), (-173803/2097152:ℚ)]

private def mixed_11001111 : ℚ := (25205/262144:ℚ)

private def form_11001111 : CornerBilinear := cornerBilinearOf 0 shift_11001111 mixed_11001111

private theorem check_11001111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11001111) (cross:=mixed_11001111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11001111) (ps:=profiles) box_11001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt103 pt104 pt102 pt105 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw27,pw79,pw42] (by decide +kernel) (gx:=gap32Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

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

private def pw453 := cornerPower qLo qHi (22329637/33554432:ℚ) (5244094270508,5244094270534) (by decide +kernel)

private def pw454 := cornerPower qLo qHi (19613403/33554432:ℚ) (4269643311953,4269643311981) (by decide +kernel)

private def pw455 := cornerPower qLo qHi (44779227/33554432:ℚ) (15799310016479,15799310016531) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw453,pw454,pw454,pw455]⟩

private def shift_11010 : Fin 3 → ℚ := ![(5941799/8388608:ℚ), (1765059/8388608:ℚ), (-315471/4194304:ℚ)]

private def mixed_11010 : ℚ := (160427/2097152:ℚ)

private def form_11010 : CornerBilinear := cornerBilinearOf 0 shift_11010 mixed_11010

private theorem check_11010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11010) (cross:=mixed_11010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11010) (ps:=profiles) box_11010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt91 pt33 pt106 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw160,pw62,pw91,pw16] (by decide +kernel) (gx:=gap12Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_11011 : RayRectangle := box_1101.half true true

private def pw456 := cornerPower qLo qHi (13241431/16777216:ℚ) (6872103161670,6872103161690) (by decide +kernel)

private def pw457 := cornerPower qLo qHi (11924393/16777216:ℚ) (5820710916384,5820710916408) (by decide +kernel)

private def pw458 := cornerPower qLo qHi (20313001/16777216:ℚ) (13540596073967,13540596073997) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw456,pw457,pw457,pw458]⟩

private def pw459 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def shift_11011 : Fin 3 → ℚ := ![(2764557/4194304:ℚ), (269987/1048576:ℚ), (509899/4194304:ℚ)]

private def mixed_11011 : ℚ := (-117205/1048576:ℚ)

private def form_11011 : CornerBilinear := cornerBilinearOf 0 shift_11011 mixed_11011

private theorem check_11011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11011) (cross:=mixed_11011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11011) (ps:=profiles) box_11011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt91 pt105 pt106 pt107 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw68,pw29,pw18,pw459] (by decide +kernel) (gx:=gap12Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private theorem check_1101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1101 :=
  adaptiveCornerCheck_split box_1101 true check_11010 check_11011

private theorem check_110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110 :=
  adaptiveCornerCheck_split box_110 false check_1100 check_1101

private def box_111 : RayRectangle := box_11.half true true

private def box_1110 : RayRectangle := box_111.half false false

private def box_11100 : RayRectangle := box_1110.half false false

private def box_111000 : RayRectangle := box_11100.half false false

private def pw460 := cornerPower qLo qHi (12804551/16777216:ℚ) (6516221930783,6516221930805) (by decide +kernel)

private def pw461 := cornerPower qLo qHi (6069817/16777216:ℚ) (1996038182952,1996038182977) (by decide +kernel)

private def pw462 := cornerPower qLo qHi (20749881/16777216:ℚ) (14005068791754,14005068791789) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw38,pw0,![pw460,pw461,pw462,pw461]⟩

private def shift_111000 : Fin 3 → ℚ := ![(12601657/16777216:ℚ), (14405/2097152:ℚ), (-706251/4194304:ℚ)]

private def mixed_111000 : ℚ := (7857/65536:ℚ)

private def form_111000 : CornerBilinear := cornerBilinearOf 0 shift_111000 mixed_111000

private theorem check_111000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111000) (cross:=mixed_111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111000) (ps:=profiles) box_111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt71 pt74 pt97 pt108 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw91,pw111,pw156,pw78] (by decide +kernel) (gx:=gap13Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_111001 : RayRectangle := box_11100.half false true

private def box_1110010 : RayRectangle := box_111001.half true false

private def pw463 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw464 := cornerPower qLo qHi (5224827/8388608:ℚ) (4721752336803,4721752336830) (by decide +kernel)

private def pw465 := cornerPower qLo qHi (2115205/8388608:ℚ) (1126309121717,1126309121736) (by decide +kernel)

private def pw466 := cornerPower qLo qHi (9455237/8388608:ℚ) (12088999039021,12088999039039) (by decide +kernel)

private def pw467 := cornerPower qLo qHi (4212357/8388608:ℚ) (3356101773274,3356101773302) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw38,pw463,![pw464,pw465,pw466,pw467]⟩

private def pw468 := cornerPower qLo qHi (22723955/33554432:ℚ) (5391626302182,5391626302208) (by decide +kernel)

private def pw469 := cornerPower qLo qHi (10830477/33554432:ℚ) (1665793868106,1665793868129) (by decide +kernel)

private def pw470 := cornerPower qLo qHi (35996301/33554432:ℚ) (11177740147455,11177740147466) (by decide +kernel)

private def pw471 := cornerPower qLo qHi (19219085/33554432:ℚ) (4134393781110,4134393781138) (by decide +kernel)

private def pt110 : CornerPoint qLo qHi := ⟨pw13,pw463,![pw468,pw469,pw470,pw471]⟩

private def gap35Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw14.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1110010 : Fin 3 → ℚ := ![(9552423/16777216:ℚ), (3319449/2097152:ℚ), (61087/1048576:ℚ)]

private def mixed_1110010 : ℚ := (-31739/16384:ℚ)

private def form_1110010 : CornerBilinear := cornerBilinearOf 0 shift_1110010 mixed_1110010

private theorem check_1110010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110010) (cross:=mixed_1110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110010) (ps:=profiles) box_1110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt97 pt109 pt101 pt110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw160,pw40,pw287,pw91] (by decide +kernel) (gx:=gap14Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private def box_1110011 : RayRectangle := box_111001.half true true

private def pw472 := cornerPower qLo qHi (27373847/33554432:ℚ) (7242142010418,7242142010437) (by decide +kernel)

private def pw473 := cornerPower qLo qHi (14569193/33554432:ℚ) (2665294912317,2665294912343) (by decide +kernel)

private def pw474 := cornerPower qLo qHi (39735017/33554432:ℚ) (13072947361649,13072947361675) (by decide +kernel)

private def pt111 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw472,pw473,pw474,pw473]⟩

private def gap36Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw178.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw178 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1110011 : Fin 3 → ℚ := ![(12011643/16777216:ℚ), (92799/2097152:ℚ), (-17981/131072:ℚ)]

private def mixed_1110011 : ℚ := (29951/262144:ℚ)

private def form_1110011 : CornerBilinear := cornerBilinearOf 0 shift_1110011 mixed_1110011

private theorem check_1110011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1110011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110011) (cross:=mixed_1110011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110011) (ps:=profiles) box_1110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt109 pt108 pt110 pt111 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw27,pw30,pw62] (by decide +kernel) (gx:=gap14Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private theorem check_111001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111001 :=
  adaptiveCornerCheck_split box_111001 true check_1110010 check_1110011

private theorem check_11100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11100 :=
  adaptiveCornerCheck_split box_11100 false check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half false true

private def box_111010 : RayRectangle := box_11101.half true false

private def box_1110100 : RayRectangle := box_111010.half false false

private def box_11101000 : RayRectangle := box_1110100.half true false

private def pw475 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw476 := cornerPower qLo qHi (10089991/16777216:ℚ) (4466775551134,4466775551162) (by decide +kernel)

private def pw477 := cornerPower qLo qHi (4590073/16777216:ℚ) (1281811393429,1281811393450) (by decide +kernel)

private def pw478 := cornerPower qLo qHi (17172985/16777216:ℚ) (10376458734613,10376458734619) (by decide +kernel)

private def pw479 := cornerPower qLo qHi (10881529/16777216:ℚ) (5034768949930,5034768949956) (by decide +kernel)

private def pt112 : CornerPoint qLo qHi := ⟨pw13,pw475,![pw476,pw477,pw478,pw479]⟩

private def pw480 := cornerPower qLo qHi (10424651/16777216:ℚ) (4703858302351,4703858302378) (by decide +kernel)

private def pw481 := cornerPower qLo qHi (6352565/16777216:ℚ) (2145404228456,2145404228481) (by decide +kernel)

private def pw482 := cornerPower qLo qHi (16838325/16777216:ℚ) (10057791831712,10057791831715) (by decide +kernel)

private def pw483 := cornerPower qLo qHi (12644021/16777216:ℚ) (6387216344158,6387216344180) (by decide +kernel)

private def pt113 : CornerPoint qLo qHi := ⟨pw397,pw475,![pw480,pw481,pw482,pw483]⟩

private def gap37Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw14.cert.values.hi

private theorem gap37 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11101000 : Fin 3 → ℚ := ![(21733219/16777216:ℚ), (-1877643/2097152:ℚ), (-2662317/2097152:ℚ)]

private def mixed_11101000 : ℚ := (661095/262144:ℚ)

private def form_11101000 : CornerBilinear := cornerBilinearOf 0 shift_11101000 mixed_11101000

private theorem check_11101000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101000) (cross:=mixed_11101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101000) (ps:=profiles) box_11101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt101 pt112 pt104 pt113 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw53,pw186,pw52,pw17] (by decide +kernel) (gx:=gap31Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

private def box_11101001 : RayRectangle := box_1110100.half true true

private def pw484 := cornerPower qLo qHi (24225181/33554432:ℚ) (5966985339497,5966985339520) (by decide +kernel)

private def pw485 := cornerPower qLo qHi (13523555/33554432:ℚ) (2368537432743,2368537432769) (by decide +kernel)

private def pw486 := cornerPower qLo qHi (34495075/33554432:ℚ) (10447947094959,10447947094965) (by decide +kernel)

private def pw487 := cornerPower qLo qHi (21912163/33554432:ℚ) (5089551141653,5089551141679) (by decide +kernel)

private def pt114 : CornerPoint qLo qHi := ⟨pw397,pw463,![pw484,pw485,pw486,pw487]⟩

private def gap38Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (3/4:ℚ) pw53.cert.values.hi

private theorem gap38 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_separated pw53 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11101001 : Fin 3 → ℚ := ![(2336679/16777216:ℚ), (2793681/1048576:ℚ), (1216991/2097152:ℚ)]

private def mixed_11101001 : ℚ := (-415953/131072:ℚ)

private def form_11101001 : CornerBilinear := cornerBilinearOf 0 shift_11101001 mixed_11101001

private theorem check_11101001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101001) (cross:=mixed_11101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101001) (ps:=profiles) box_11101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt112 pt110 pt113 pt114 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw178,pw186,pw28,pw91] (by decide +kernel) (gx:=gap31Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel) hx hy)

private theorem check_1110100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1110100 :=
  adaptiveCornerCheck_split box_1110100 true check_11101000 check_11101001

private def box_1110101 : RayRectangle := box_111010.half false true

private def box_11101010 : RayRectangle := box_1110101.half true false

private def pw488 := cornerPower qLo qHi (21945933/33554432:ℚ) (5101988838322,5101988838348) (by decide +kernel)

private def pw489 := cornerPower qLo qHi (15802803/33554432:ℚ) (3031742240035,3031742240062) (by decide +kernel)

private def pw490 := cornerPower qLo qHi (32580019/33554432:ℚ) (9543655738375,9543655738381) (by decide +kernel)

private def pw491 := cornerPower qLo qHi (28385715/33554432:ℚ) (7671007182913,7671007182930) (by decide +kernel)

private def pt115 : CornerPoint qLo qHi := ⟨pw3,pw475,![pw488,pw489,pw490,pw491]⟩

private def shift_11101010 : Fin 3 → ℚ := ![(11166221/8388608:ℚ), (-259673/262144:ℚ), (-2525775/2097152:ℚ)]

private def mixed_11101010 : ℚ := (615581/262144:ℚ)

private def form_11101010 : CornerBilinear := cornerBilinearOf 0 shift_11101010 mixed_11101010

private theorem check_11101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101010) (cross:=mixed_11101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101010) (ps:=profiles) box_11101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt104 pt113 pt105 pt115 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw78,pw14,pw52,pw18] (by decide +kernel) (gx:=gap32Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

private def box_11101011 : RayRectangle := box_1110101.half true true

private def pw492 := cornerPower qLo qHi (25052821/33554432:ℚ) (6293307425379,6293307425402) (by decide +kernel)

private def pw493 := cornerPower qLo qHi (16890219/33554432:ℚ) (3368988440205,3368988440233) (by decide +kernel)

private def pw494 := cornerPower qLo qHi (33667435/33554432:ℚ) (10053430156429,10053430156432) (by decide +kernel)

private def pw495 := cornerPower qLo qHi (25278827/33554432:ℚ) (6383527719532,6383527719554) (by decide +kernel)

private def pt116 : CornerPoint qLo qHi := ⟨pw3,pw463,![pw492,pw493,pw494,pw495]⟩

private def shift_11101011 : Fin 3 → ℚ := ![(20132067/16777216:ℚ), (-172217/1048576:ℚ), (-521425/524288:ℚ)]

private def mixed_11101011 : ℚ := (268991/262144:ℚ)

private def form_11101011 : CornerBilinear := cornerBilinearOf 0 shift_11101011 mixed_11101011

private theorem check_11101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101011) (cross:=mixed_11101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101011) (ps:=profiles) box_11101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt113 pt114 pt115 pt116 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw178,pw96,pw52,pw69] (by decide +kernel) (gx:=gap32Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel) hx hy)

private theorem check_1110101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1110101 :=
  adaptiveCornerCheck_split box_1110101 true check_11101010 check_11101011

private theorem check_111010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111010 :=
  adaptiveCornerCheck_split box_111010 false check_1110100 check_1110101

private def box_111011 : RayRectangle := box_11101.half true true

private def pw496 := cornerPower qLo qHi (30742075/33554432:ℚ) (8704522138173,8704522138184) (by decide +kernel)

private def pw497 := cornerPower qLo qHi (19589573/33554432:ℚ) (4261424154641,4261424154668) (by decide +kernel)

private def pw498 := cornerPower qLo qHi (36366789/33554432:ℚ) (11360631355707,11360631355719) (by decide +kernel)

private def pt117 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw496,pw497,pw498,pw497]⟩

private def shift_111011 : Fin 3 → ℚ := ![(7213717/16777216:ℚ), (1245881/1048576:ℚ), (291887/2097152:ℚ)]

private def mixed_111011 : ℚ := (-519681/524288:ℚ)

private def form_111011 : CornerBilinear := cornerBilinearOf 0 shift_111011 mixed_111011

private theorem check_111011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111011) (cross:=mixed_111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111011) (ps:=profiles) box_111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt110 pt111 pt116 pt117 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw62,pw41,pw91] (by decide +kernel) (gx:=gap11Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private theorem check_11101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11101 :=
  adaptiveCornerCheck_split box_11101 true check_111010 check_111011

private theorem check_1110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1110 :=
  adaptiveCornerCheck_split box_1110 false check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def box_11110 : RayRectangle := box_1111.half true false

private def box_111100 : RayRectangle := box_11110.half false false

private def box_1111000 : RayRectangle := box_111100.half true false

private def pw499 := cornerPower qLo qHi (11686353/16777216:ℚ) (5637623511846,5637623511871) (by decide +kernel)

private def pw500 := cornerPower qLo qHi (9285167/16777216:ℚ) (3915392500182,3915392500210) (by decide +kernel)

private def pw501 := cornerPower qLo qHi (13479471/16777216:ℚ) (7068935098721,7068935098741) (by decide +kernel)

private def pw502 := cornerPower qLo qHi (17673775/16777216:ℚ) (10860131705740,10860131705749) (by decide +kernel)

private def pt118 : CornerPoint qLo qHi := ⟨pw463,pw3,![pw499,pw500,pw501,pw502]⟩

private def pw503 := cornerPower qLo qHi (12721193/16777216:ℚ) (6449114697958,6449114697980) (by decide +kernel)

private def pw504 := cornerPower qLo qHi (10347479/16777216:ℚ) (4648786519568,4648786519595) (by decide +kernel)

private def pw505 := cornerPower qLo qHi (14541783/16777216:ℚ) (7972054961469,7972054961484) (by decide +kernel)

private def pw506 := cornerPower qLo qHi (16638935/16777216:ℚ) (9869679662701,9869679662705) (by decide +kernel)

private def pt119 : CornerPoint qLo qHi := ⟨pw463,pw475,![pw503,pw504,pw505,pw506]⟩

private def shift_1111000 : Fin 3 → ℚ := ![(6768217/8388608:ℚ), (60809/1048576:ℚ), (-245297/2097152:ℚ)]

private def mixed_1111000 : ℚ := (90923/524288:ℚ)

private def form_1111000 : CornerBilinear := cornerBilinearOf 0 shift_1111000 mixed_1111000

private theorem check_1111000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111000) (cross:=mixed_1111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111000) (ps:=profiles) box_1111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt105 pt115 pt118 pt119 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw91,pw53,pw42,pw70] (by decide +kernel) (gx:=gap35Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

private def box_1111001 : RayRectangle := box_111100.half true true

private def box_11110010 : RayRectangle := box_1111001.half false false

private def box_111100100 : RayRectangle := box_11110010.half true false

private def pw507 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (by decide +kernel)

private def pw508 := cornerPower qLo qHi (23343467/33554432:ℚ) (5626449487344,5626449487368) (by decide +kernel)

private def pw509 := cornerPower qLo qHi (16502421/33554432:ℚ) (3247214847363,3247214847391) (by decide +kernel)

private def pw510 := cornerPower qLo qHi (33279637/33554432:ℚ) (9870510296927,9870510296931) (by decide +kernel)

private def pw511 := cornerPower qLo qHi (26988181/33554432:ℚ) (7081090530221,7081090530240) (by decide +kernel)

private def pt120 : CornerPoint qLo qHi := ⟨pw3,pw507,![pw508,pw509,pw510,pw511]⟩

private def pw512 := cornerPower qLo qHi (5898307/8388608:ℚ) (5722161760594,5722161760619) (by decide +kernel)

private def pw513 := cornerPower qLo qHi (4587453/8388608:ℚ) (3841955828075,3841955828102) (by decide +kernel)

private def pw514 := cornerPower qLo qHi (7733181/8388608:ℚ) (8790236112828,8790236112838) (by decide +kernel)

private def pt121 : CornerPoint qLo qHi := ⟨pw475,pw475,![pw512,pw513,pw514,pw514]⟩

private def pw515 := cornerPower qLo qHi (24665125/33554432:ℚ) (6139648351342,6139648351365) (by decide +kernel)

private def pw516 := cornerPower qLo qHi (19375067/33554432:ℚ) (4187702856756,4187702856784) (by decide +kernel)

private def pw517 := cornerPower qLo qHi (31957979/33554432:ℚ) (9256470413733,9256470413741) (by decide +kernel)

private def pw518 := cornerPower qLo qHi (29860827/33554432:ℚ) (8312367273964,8312367273977) (by decide +kernel)

private def pt122 : CornerPoint qLo qHi := ⟨pw475,pw507,![pw515,pw516,pw517,pw518]⟩

private def gap39Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (11/16:ℚ) pw53.cert.values.hi

private theorem gap39 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((11/16:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_separated pw53 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111100100 : Fin 3 → ℚ := ![(28421283/16777216:ℚ), (-2806513/2097152:ℚ), (-825753/524288:ℚ)]

private def mixed_111100100 : ℚ := (325637/131072:ℚ)

private def form_111100100 : CornerBilinear := cornerBilinearOf 0 shift_111100100 mixed_111100100

private theorem check_111100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111100100) (cross:=mixed_111100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111100100) (ps:=profiles) box_111100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt115 pt120 pt121 pt122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw178,pw62,pw42,pw18] (by decide +kernel) (gx:=gap37Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel) hx hy)

private def box_111100101 : RayRectangle := box_11110010.half true true

private def pw519 := cornerPower qLo qHi (12867907/16777216:ℚ) (6567397875912,6567397875933) (by decide +kernel)

private def pw520 := cornerPower qLo qHi (10200765/16777216:ℚ) (4544749652594,4544749652621) (by decide +kernel)

private def pw521 := cornerPower qLo qHi (16492221/16777216:ℚ) (9732102853164,9732102853168) (by decide +kernel)

private def pw522 := cornerPower qLo qHi (14395069/16777216:ℚ) (7844951339394,7844951339410) (by decide +kernel)

private def pt123 : CornerPoint qLo qHi := ⟨pw475,pw463,![pw519,pw520,pw521,pw522]⟩

private def gap40Cap : ℚ := cornerBlendUpper qHi (11/16:ℚ) (3/4:ℚ) pw160.cert.values.hi

private theorem gap40 : MomentBlendGap criticalQ ((11/16:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_separated pw160 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111100101 : Fin 3 → ℚ := ![(45624535/16777216:ℚ), (-6249821/2097152:ℚ), (-1607719/524288:ℚ)]

private def mixed_111100101 : ℚ := (638665/131072:ℚ)

private def form_111100101 : CornerBilinear := cornerBilinearOf 0 shift_111100101 mixed_111100101

private theorem check_111100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111100101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111100101) (cross:=mixed_111100101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111100101) (ps:=profiles) box_111100101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt120 pt116 pt122 pt123 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw91,pw53,pw52,pw102] (by decide +kernel) (gx:=gap37Cap) (gy:=gap40Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel) hx hy)

private theorem check_11110010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11110010 :=
  adaptiveCornerCheck_split box_11110010 true check_111100100 check_111100101

private def box_11110011 : RayRectangle := box_1111001.half false true

private def pw523 := cornerPower qLo qHi (13668453/16777216:ℚ) (7226657860878,7226657860897) (by decide +kernel)

private def pw524 := cornerPower qLo qHi (11497371/16777216:ℚ) (5493812257577,5493812257602) (by decide +kernel)

private def pw525 := cornerPower qLo qHi (15691675/16777216:ℚ) (8994062519792,8994062519801) (by decide +kernel)

private def pt124 : CornerPoint qLo qHi := ⟨pw463,pw463,![pw523,pw524,pw525,pw525]⟩

private def shift_11110011 : Fin 3 → ℚ := ![(9672179/8388608:ℚ), (-62021/131072:ℚ), (-321441/524288:ℚ)]

private def mixed_11110011 : ℚ := (124033/131072:ℚ)

private def form_11110011 : CornerBilinear := cornerBilinearOf 0 shift_11110011 mixed_11110011

private theorem check_11110011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11110011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11110011) (cross:=mixed_11110011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11110011) (ps:=profiles) box_11110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt121 pt123 pt119 pt124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw160,pw42,pw42] (by decide +kernel) (gx:=gap38Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel) hx hy)

private theorem check_1111001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1111001 :=
  adaptiveCornerCheck_split box_1111001 false check_11110010 check_11110011

private theorem check_111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111100 :=
  adaptiveCornerCheck_split box_111100 true check_1111000 check_1111001

private def box_111101 : RayRectangle := box_11110.half false true

private def pw526 := cornerPower qLo qHi (15302889/16777216:ℚ) (8643434523386,8643434523398) (by decide +kernel)

private def pw527 := cornerPower qLo qHi (14057239/16777216:ℚ) (7555155217676,7555155217693) (by decide +kernel)

private def pw528 := cornerPower qLo qHi (18251543/16777216:ℚ) (11428189599950,11428189599964) (by decide +kernel)

private def pt125 : CornerPoint qLo qHi := ⟨pw0,pw463,![pw526,pw527,pw527,pw528]⟩

private def shift_111101 : Fin 3 → ℚ := ![(4855541/8388608:ℚ), (350395/1048576:ℚ), (176563/1048576:ℚ)]

private def mixed_111101 : ℚ := (-39679/262144:ℚ)

private def form_111101 : CornerBilinear := cornerBilinearOf 0 shift_111101 mixed_111101

private theorem check_111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111101) (cross:=mixed_111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111101) (ps:=profiles) box_111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt118 pt124 pt107 pt125 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw17,pw18,pw150] (by decide +kernel) (gx:=gap36Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private theorem check_11110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11110 :=
  adaptiveCornerCheck_split box_11110 false check_111100 check_111101

private def box_11111 : RayRectangle := box_1111.half true true

private def box_111110 : RayRectangle := box_11111.half false false

private def box_1111100 : RayRectangle := box_111110.half true false

private def box_11111000 : RayRectangle := box_1111100.half false false

private def pw529 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw530 := cornerPower qLo qHi (7082475/8388608:ℚ) (7647114079322,7647114079339) (by decide +kernel)

private def pw531 := cornerPower qLo qHi (4451861/8388608:ℚ) (3663534245215,3663534245243) (by decide +kernel)

private def pw532 := cornerPower qLo qHi (8646165/8388608:ℚ) (10490985661759,10490985661765) (by decide +kernel)

private def pw533 := cornerPower qLo qHi (5500437/8388608:ℚ) (5122570394047,5122570394073) (by decide +kernel)

private def pt126 : CornerPoint qLo qHi := ⟨pw3,pw529,![pw530,pw531,pw532,pw533]⟩

private def pw534 := cornerPower qLo qHi (14628669/16777216:ℚ) (8047682346669,8047682346684) (by decide +kernel)

private def pw535 := cornerPower qLo qHi (10537155/16777216:ℚ) (4784571827669,4784571827695) (by decide +kernel)

private def pw536 := cornerPower qLo qHi (16828611/16777216:ℚ) (10048596920196,10048596920199) (by decide +kernel)

private def pw537 := cornerPower qLo qHi (12634307/16777216:ℚ) (6379440529511,6379440529533) (by decide +kernel)

private def pt127 : CornerPoint qLo qHi := ⟨pw475,pw529,![pw534,pw535,pw536,pw537]⟩

private def gap41Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw178.cert.values.hi

private theorem gap41 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_separated pw178 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11111000 : Fin 3 → ℚ := ![(8252161/16777216:ℚ), (2880829/2097152:ℚ), (-202147/2097152:ℚ)]

private def mixed_11111000 : ℚ := (-244445/262144:ℚ)

private def form_11111000 : CornerBilinear := cornerBilinearOf 0 shift_11111000 mixed_11111000

private theorem check_11111000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11111000) (cross:=mixed_11111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11111000) (ps:=profiles) box_11111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt116 pt126 pt123 pt127 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw69,pw78,pw52,pw69] (by decide +kernel) (gx:=gap37Cap) (gy:=gap41Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel) hx hy)

private def box_11111001 : RayRectangle := box_1111100.half false true

private def box_111110010 : RayRectangle := box_11111001.half true false

private def pw538 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (by decide +kernel)

private def pw539 := cornerPower qLo qHi (27174393/33554432:ℚ) (7158684487445,7158684487464) (by decide +kernel)

private def pw540 := cornerPower qLo qHi (21060103/33554432:ℚ) (4779460597494,4779460597520) (by decide +kernel)

private def pw541 := cornerPower qLo qHi (33643015/33554432:ℚ) (10041874975943,10041874975946) (by decide +kernel)

private def pw542 := cornerPower qLo qHi (27351559/33554432:ℚ) (7232798332824,7232798332843) (by decide +kernel)

private def pt128 : CornerPoint qLo qHi := ⟨pw475,pw538,![pw539,pw540,pw541,pw542]⟩

private def pw543 := cornerPower qLo qHi (28403725/33554432:ℚ) (7678722714152,7678722714169) (by decide +kernel)

private def pw544 := cornerPower qLo qHi (24025075/33554432:ℚ) (5889053428456,5889053428480) (by decide +kernel)

private def pw545 := cornerPower qLo qHi (32413683/33554432:ℚ) (9466544225888,9466544225894) (by decide +kernel)

private def pw546 := cornerPower qLo qHi (30316531/33554432:ℚ) (8514322384485,8514322384497) (by decide +kernel)

private def pt129 : CornerPoint qLo qHi := ⟨pw463,pw538,![pw543,pw544,pw545,pw546]⟩

private def gap42Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (13/16:ℚ) pw178.cert.values.hi

private theorem gap42 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((13/16:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_separated pw178 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111110010 : Fin 3 → ℚ := ![(19307705/8388608:ℚ), (-991265/524288:ℚ), (-2248803/1048576:ℚ)]

private def mixed_111110010 : ℚ := (23235/8192:ℚ)

private def form_111110010 : CornerBilinear := cornerBilinearOf 0 shift_111110010 mixed_111110010

private theorem check_111110010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111110010) (cross:=mixed_111110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111110010) (ps:=profiles) box_111110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt123 pt128 pt124 pt129 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw69,pw29,pw52,pw18] (by decide +kernel) (gx:=gap38Cap) (gy:=gap42Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel) hx hy)

private def box_111110011 : RayRectangle := box_11111001.half true true

private def pw547 := cornerPower qLo qHi (14818001/16777216:ℚ) (8213391692397,8213391692411) (by decide +kernel)

private def pw548 := cornerPower qLo qHi (12444975/16777216:ℚ) (6228584558692,6228584558714) (by decide +kernel)

private def pw549 := cornerPower qLo qHi (16639279/16777216:ℚ) (9870003075790,9870003075794) (by decide +kernel)

private def pw550 := cornerPower qLo qHi (14542127/16777216:ℚ) (7972353866389,7972353866404) (by decide +kernel)

private def pt130 : CornerPoint qLo qHi := ⟨pw463,pw529,![pw547,pw548,pw549,pw550]⟩

private def gap43Cap : ℚ := cornerBlendUpper qHi (13/16:ℚ) (7/8:ℚ) pw68.cert.values.hi

private theorem gap43 : MomentBlendGap criticalQ ((13/16:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_separated pw68 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111110011 : Fin 3 → ℚ := ![(19530297/4194304:ℚ), (-636929/131072:ℚ), (-5287709/1048576:ℚ)]

private def mixed_111110011 : ℚ := (212667/32768:ℚ)

private def form_111110011 : CornerBilinear := cornerBilinearOf 0 shift_111110011 mixed_111110011

private theorem check_111110011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111110011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111110011) (cross:=mixed_111110011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111110011) (ps:=profiles) box_111110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt128 pt127 pt129 pt130 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw178,pw52,pw102] (by decide +kernel) (gx:=gap38Cap) (gy:=gap43Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel) hx hy)

private theorem check_11111001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11111001 :=
  adaptiveCornerCheck_split box_11111001 true check_111110010 check_111110011

private theorem check_1111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1111100 :=
  adaptiveCornerCheck_split box_1111100 false check_11111000 check_11111001

private def box_1111101 : RayRectangle := box_111110.half true true

private def box_11111010 : RayRectangle := box_1111101.half false false

private def pw551 := cornerPower qLo qHi (16179325/16777216:ℚ) (9441082402627,9441082402634) (by decide +kernel)

private def pw552 := cornerPower qLo qHi (11083651/16777216:ℚ) (5183797421298,5183797421324) (by decide +kernel)

private def pw553 := cornerPower qLo qHi (17375107/16777216:ℚ) (10570693067640,10570693067647) (by decide +kernel)

private def pt131 : CornerPoint qLo qHi := ⟨pw475,pw0,![pw551,pw552,pw553,pw552]⟩

private def gap44Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw69.cert.values.hi

private theorem gap44 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentBlendGap_rational_separated pw69 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11111010 : Fin 3 → ℚ := ![(-10253543/16777216:ℚ), (5993673/2097152:ℚ), (2441525/2097152:ℚ)]

private def mixed_11111010 : ℚ := (-689137/262144:ℚ)

private def form_11111010 : CornerBilinear := cornerBilinearOf 0 shift_11111010 mixed_11111010

private theorem check_11111010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11111010) (cross:=mixed_11111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11111010) (ps:=profiles) box_11111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt126 pt117 pt127 pt131 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw79,pw160,pw28,pw91] (by decide +kernel) (gx:=gap37Cap) (gy:=gap44Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel) hx hy)

private def box_11111011 : RayRectangle := box_1111101.half false true

private def pw554 := cornerPower qLo qHi (33462615/33554432:ℚ) (9956664446592,9956664446596) (by decide +kernel)

private def pw555 := cornerPower qLo qHi (25257641/33554432:ℚ) (6375050268148,6375050268170) (by decide +kernel)

private def pw556 := cornerPower qLo qHi (33646249/33554432:ℚ) (10043404974840,10043404974843) (by decide +kernel)

private def pt132 : CornerPoint qLo qHi := ⟨pw463,pw0,![pw554,pw555,pw556,pw555]⟩

private def shift_11111011 : Fin 3 → ℚ := ![(-14263153/16777216:ℚ), (6795595/2097152:ℚ), (2622345/2097152:ℚ)]

private def mixed_11111011 : ℚ := (-725301/262144:ℚ)

private def form_11111011 : CornerBilinear := cornerBilinearOf 0 shift_11111011 mixed_11111011

private theorem check_11111011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11111011) (cross:=mixed_11111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11111011) (ps:=profiles) box_11111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt127 pt131 pt130 pt132 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw42,pw91,pw70,pw69] (by decide +kernel) (gx:=gap38Cap) (gy:=gap44Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel) hx hy)

private theorem check_1111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1111101 :=
  adaptiveCornerCheck_split box_1111101 false check_11111010 check_11111011

private theorem check_111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111110 :=
  adaptiveCornerCheck_split box_111110 true check_1111100 check_1111101

private def box_111111 : RayRectangle := box_11111.half false true

private def box_1111110 : RayRectangle := box_111111.half true false

private def pw557 := cornerPower qLo qHi (16328435/16777216:ℚ) (9579360930311,9579360930316) (by decide +kernel)

private def pw558 := cornerPower qLo qHi (15128845/16777216:ℚ) (8488145199157,8488145199170) (by decide +kernel)

private def pw559 := cornerPower qLo qHi (17225997/16777216:ℚ) (10427273312474,10427273312480) (by decide +kernel)

private def pt133 : CornerPoint qLo qHi := ⟨pw0,pw529,![pw557,pw558,pw558,pw559]⟩

private def shift_1111110 : Fin 3 → ℚ := ![(8752787/8388608:ℚ), (-17581/131072:ℚ), (-236489/524288:ℚ)]

private def mixed_1111110 : ℚ := (62001/131072:ℚ)

private def form_1111110 : CornerBilinear := cornerBilinearOf 0 shift_1111110 mixed_1111110

private theorem check_1111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111110) (cross:=mixed_1111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111110) (ps:=profiles) box_1111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt124 pt130 pt125 pt133 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw42,pw102,pw42,pw28] (by decide +kernel) (gx:=gap36Cap) (gy:=gap41Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel) hx hy)

private def box_1111111 : RayRectangle := box_111111.half true true

private def box_11111110 : RayRectangle := box_1111111.half false false

private def box_111111100 : RayRectangle := box_11111110.half true false

private def pw560 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw561 := cornerPower qLo qHi (15690377/16777216:ℚ) (8992883367840,8992883367850) (by decide +kernel)

private def pw562 := cornerPower qLo qHi (12621175/16777216:ℚ) (6368934249594,6368934249617) (by decide +kernel)

private def pw563 := cornerPower qLo qHi (16815479/16777216:ℚ) (10036171591771,10036171591775) (by decide +kernel)

private def pw564 := cornerPower qLo qHi (13669751/16777216:ℚ) (7227745597815,7227745597834) (by decide +kernel)

private def pt134 : CornerPoint qLo qHi := ⟨pw463,pw560,![pw561,pw562,pw563,pw564]⟩

private def pw565 := cornerPower qLo qHi (15517847/16777216:ℚ) (8836659253367,8836659253378) (by decide +kernel)

private def pw566 := cornerPower qLo qHi (13842281/16777216:ℚ) (7372864282844,7372864282862) (by decide +kernel)

private def pw567 := cornerPower qLo qHi (15939433/16777216:ℚ) (9220177796860,9220177796868) (by decide +kernel)

private def pt135 : CornerPoint qLo qHi := ⟨pw529,pw529,![pw565,pw566,pw567,pw567]⟩

private def pw568 := cornerPower qLo qHi (16049917/16777216:ℚ) (9321677210799,9321677210806) (by decide +kernel)

private def pw569 := cornerPower qLo qHi (14358787/16777216:ℚ) (7813635336167,7813635336183) (by decide +kernel)

private def pw570 := cornerPower qLo qHi (16455939/16777216:ℚ) (9698190483634,9698190483639) (by decide +kernel)

private def pw571 := cornerPower qLo qHi (15407363/16777216:ℚ) (8737148776517,8737148776528) (by decide +kernel)

private def pt136 : CornerPoint qLo qHi := ⟨pw529,pw560,![pw568,pw569,pw570,pw571]⟩

private def gap45Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (15/16:ℚ) pw69.cert.values.hi

private theorem gap45 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentBlendGap_rational_separated pw69 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111111100 : Fin 3 → ℚ := ![(38568651/8388608:ℚ), (-2207777/524288:ℚ), (-597481/131072:ℚ)]

private def mixed_111111100 : ℚ := (170153/32768:ℚ)

private def form_111111100 : CornerBilinear := cornerBilinearOf 0 shift_111111100 mixed_111111100

private theorem check_111111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111111100) (cross:=mixed_111111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111111100) (ps:=profiles) box_111111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt130 pt134 pt135 pt136 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw79,pw69,pw52,pw79] (by decide +kernel) (gx:=gap41Cap) (gy:=gap45Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel) hx hy)

private def box_111111101 : RayRectangle := box_11111110.half true true

private def pw572 := cornerPower qLo qHi (16753301/16777216:ℚ) (9977416651160,9977416651163) (by decide +kernel)

private def pw573 := cornerPower qLo qHi (14703979/16777216:ℚ) (8113446710597,8113446710612) (by decide +kernel)

private def pw574 := cornerPower qLo qHi (16801131/16777216:ℚ) (10022602187411,10022602187415) (by decide +kernel)

private def pt137 : CornerPoint qLo qHi := ⟨pw529,pw0,![pw572,pw573,pw574,pw573]⟩

private def gap46Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (1:ℚ) pw18.cert.values.hi

private theorem gap46 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((1:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111111101 : Fin 3 → ℚ := ![(81697227/16777216:ℚ), (-8748323/2097152:ℚ), (-5083843/1048576:ℚ)]

private def mixed_111111101 : ℚ := (675093/131072:ℚ)

private def form_111111101 : CornerBilinear := cornerBilinearOf 0 shift_111111101 mixed_111111101

private theorem check_111111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111111101) (cross:=mixed_111111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111111101) (ps:=profiles) box_111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt134 pt132 pt136 pt137 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw42,pw102,pw52,pw18] (by decide +kernel) (gx:=gap41Cap) (gy:=gap46Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel) hx hy)

private theorem check_11111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11111110 :=
  adaptiveCornerCheck_split box_11111110 true check_111111100 check_111111101

private def box_11111111 : RayRectangle := box_1111111.half false true

private def pw575 := cornerPower qLo qHi (8675343/8388608:ℚ) (10547154512249,10547154512256) (by decide +kernel)

private def pw576 := cornerPower qLo qHi (8101873/8388608:ℚ) (9463678605749,9463678605756) (by decide +kernel)

private def pt138 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw575,pw576,pw576,pw576]⟩

private def shift_11111111 : Fin 3 → ℚ := ![(8820001/4194304:ℚ), (-1254433/1048576:ℚ), (-1679299/1048576:ℚ)]

private def mixed_11111111 : ℚ := (213203/131072:ℚ)

private def form_11111111 : CornerBilinear := cornerBilinearOf 0 shift_11111111 mixed_11111111

private theorem check_11111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11111111) (cross:=mixed_11111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11111111) (ps:=profiles) box_11111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt135 pt137 pt133 pt138 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw79,pw52,pw52] (by decide +kernel) (gx:=gap44Cap) (gy:=gap44Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel) hx hy)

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

def weights : Fin 11 → Fin 4 → ℚ := ![![(47/100:ℚ), (263/800:ℚ), (137/800:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (263/800:ℚ), (3/16:ℚ), (11/800:ℚ)], ![(47/100:ℚ), (133/400:ℚ), (3/16:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (279/800:ℚ), (121/800:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (73/200:ℚ), (121/800:ℚ), (11/800:ℚ)], ![(47/100:ℚ), (73/200:ℚ), (31/200:ℚ), (1/100:ℚ)], ![(379/800:ℚ), (263/800:ℚ), (3/16:ℚ), (1/100:ℚ)], ![(379/800:ℚ), (73/200:ℚ), (121/800:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (263/800:ℚ), (121/800:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (263/800:ℚ), (137/800:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (279/800:ℚ), (121/800:ℚ), (1/100:ℚ)]]

def coeffs : Fin 11 → Fin 3 → ℚ := ![![(99303707/500000000:ℚ), (87393653/250000000:ℚ), (225908987/500000000:ℚ)], ![(12448563/62500000:ℚ), (336881191/1000000000:ℚ), (463941801/1000000000:ℚ)], ![(49017887/250000000:ℚ), (337873889/1000000000:ℚ), (466054563/1000000000:ℚ)], ![(22433021/125000000:ℚ), (74135027/200000000:ℚ), (449860697/1000000000:ℚ)], ![(20378961/125000000:ℚ), (3730897/10000000:ℚ), (115969653/250000000:ℚ)], ![(163471423/1000000000:ℚ), (184830371/500000000:ℚ), (93373567/200000000:ℚ)], ![(195999293/1000000000:ℚ), (334706083/1000000000:ℚ), (14665457/31250000:ℚ)], ![(79959969/500000000:ℚ), (370344211/1000000000:ℚ), (469735851/1000000000:ℚ)], ![(35908293/200000000:ℚ), (177374871/500000000:ℚ), (465708793/1000000000:ℚ)], ![(89814079/500000000:ℚ), (335091027/1000000000:ℚ), (97056163/200000000:ℚ)], ![(79918053/500000000:ℚ), (71006169/200000000:ℚ), (485133049/1000000000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 11, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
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


end HlawkaSeamThinStrip110011Chart0
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 11 → Fin 4 → ℚ := ![![(47/100:ℚ), (263/800:ℚ), (137/800:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (263/800:ℚ), (3/16:ℚ), (11/800:ℚ)], ![(47/100:ℚ), (133/400:ℚ), (3/16:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (279/800:ℚ), (121/800:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (73/200:ℚ), (121/800:ℚ), (11/800:ℚ)], ![(47/100:ℚ), (73/200:ℚ), (31/200:ℚ), (1/100:ℚ)], ![(379/800:ℚ), (263/800:ℚ), (3/16:ℚ), (1/100:ℚ)], ![(379/800:ℚ), (73/200:ℚ), (121/800:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (263/800:ℚ), (121/800:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (263/800:ℚ), (137/800:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (279/800:ℚ), (121/800:ℚ), (1/100:ℚ)]]
      let A : Fin 11 → Fin 3 → ℚ := ![![(99303707/500000000:ℚ), (87393653/250000000:ℚ), (225908987/500000000:ℚ)], ![(12448563/62500000:ℚ), (336881191/1000000000:ℚ), (463941801/1000000000:ℚ)], ![(49017887/250000000:ℚ), (337873889/1000000000:ℚ), (466054563/1000000000:ℚ)], ![(22433021/125000000:ℚ), (74135027/200000000:ℚ), (449860697/1000000000:ℚ)], ![(20378961/125000000:ℚ), (3730897/10000000:ℚ), (115969653/250000000:ℚ)], ![(163471423/1000000000:ℚ), (184830371/500000000:ℚ), (93373567/200000000:ℚ)], ![(195999293/1000000000:ℚ), (334706083/1000000000:ℚ), (14665457/31250000:ℚ)], ![(79959969/500000000:ℚ), (370344211/1000000000:ℚ), (469735851/1000000000:ℚ)], ![(35908293/200000000:ℚ), (177374871/500000000:ℚ), (465708793/1000000000:ℚ)], ![(89814079/500000000:ℚ), (335091027/1000000000:ℚ), (97056163/200000000:ℚ)], ![(79918053/500000000:ℚ), (71006169/200000000:ℚ), (485133049/1000000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 11,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  obtain ⟨h,H⟩ := HlawkaSeamThinStrip110011Chart0.verified x y hx hy
  refine ⟨h,?_⟩
  intro j
  have Hj := H j
  fin_cases j <;> exact Hj


#print axioms solution

