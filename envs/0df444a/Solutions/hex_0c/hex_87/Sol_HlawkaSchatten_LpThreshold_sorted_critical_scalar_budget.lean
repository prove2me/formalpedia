-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.sorted_critical_scalar_budget
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T05:32:06.972529+00:00
-- url     : https://prove2.me/submissions/0ca11f33-d49c-44ff-a51e-285b4b87bdb2

import Theorems.hex_72.hex_05.Thm_HlawkaSchatten_LpThreshold_sorted_critical_scalar_budget_away_from_two_small_weights
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators NNReal Topology
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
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

def normalizedLogBounds (a b : ℕ) : ℕ × ℕ :=
  let lo := (a-b)*logScale/(a+b)
  let hi := ceilDiv ((a-b)*logScale) (a+b)
  let loSq := lo*lo/logScale
  let hiSq := ceilDiv (hi*hi) logScale
  (∑ j ∈ Finset.range 22, 2*lowerLogPower lo loSq j/(2*j+1),
   (∑ j ∈ Finset.range 22, ceilDiv (2*upperLogPower hi hiSq j) (2*j+1))+
           ceilDiv (9*upperLogPower hi hiSq 22) 4)

theorem normalizedLogBounds_sound (a b : ℕ) (hb : 0<b) (hba : b≤a) (hab : a≤2*b) :
    logScaled (normalizedLogBounds a b).1≤Real.log ((a:ℝ)/b) ∧
      Real.log ((a:ℝ)/b)≤logScaled (normalizedLogBounds a b).2 := by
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
  have hmainder : 2*(r^(2*22+1)/(1-r^2))≤logScaled (ceilDiv (9*upperLogPower hi us 22) 4) := by
    have hrsq : r^2≤(1/3:ℝ)^2 := by gcongr
    have hn : 0<1-r^2 := by linarith only [hrsq]
    have hp : 0≤r^(2*22+1) := pow_nonneg hr _
    have hf : (2:ℝ)/(1-r^2)≤9/4 := by
      rw [div_le_iff₀ hn]
      linarith only [hrsq]
    have hrat : 2*(r^(2*22+1)/(1-r^2)) ≤ 9*r^(2*22+1)/4 := by
      calc
        _ = (2/(1-r^2))*r^(2*22+1) := by ring
        _ ≤ (9/4)*r^(2*22+1) := mul_le_mul_of_nonneg_right hf hp
        _ = _ := by ring
    refine hrat.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (upperLogPower_sound hr hhi hus 22) (by norm_num)) (by norm_num)).trans ?_)
    exact logTerm_ceil 9 _ 4 (by decide)
  have C₁ := Real.sum_range_le_log_div hr hr₁ 22
  have C₂ := Real.log_div_le_sum_range_add hr hr₁ 22
  rw [hratio] at C₁ C₂
  have H₁ := Finset.sum_le_sum (s:=Finset.range 22) fun j _ => hLo j
  have H₂ := Finset.sum_le_sum (s:=Finset.range 22) fun j _ => hHi j
  simp only [logScaled,← Finset.sum_div,← Nat.cast_sum] at H₁ H₂
  push_cast at H₁ H₂
  have C (j : ℕ) : 2*r^(2*j+1)/(2*(j:ℝ)+1)=2*(r^(2*j+1)/(2*(j:ℝ)+1)) := by ring
  simp_rw [C,← Finset.mul_sum] at H₁ H₂
  constructor
  · change logScaled (∑ j ∈ Finset.range 22,2*lowerLogPower lo ls j/(2*j+1))≤_
    simp only [logScaled,Nat.cast_sum]
    linarith only [H₁,C₁]
  · change _≤logScaled ((∑ j ∈ Finset.range 22,ceilDiv (2*upperLogPower hi us j) (2*j+1))+
        ceilDiv (9*upperLogPower hi us 22) 4)
    simp only [logScaled,Nat.cast_add,add_div,Nat.cast_sum] at hmainder ⊢
    linarith only [H₂,C₂,hmainder]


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

theorem RatInterval.contains_mulNonneg {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) (h₁ : 0≤a.lo) (h₂ : 0≤b.lo) :
    (a.mulNonneg b).Contains (x*y) := by
  have h₁' : (0:ℝ)≤a.lo := by exact_mod_cast h₁
  have h₂' : (0:ℝ)≤b.lo := by exact_mod_cast h₂
  simp only [RatInterval.mulNonneg,RatInterval.Contains,Rat.cast_mul]
  exact ⟨mul_le_mul ha.1 hb.1 h₂' (h₁'.trans ha.1),
    mul_le_mul ha.2 hb.2 (h₂'.trans hb.1) (h₁'.trans (ha.1.trans ha.2))⟩

theorem RatInterval.contains_reciprocal {a : RatInterval} {x : ℝ}
    (ha : a.Contains x) (h₁ : 0<a.lo) : a.reciprocal.Contains (1/x) := by
  have h₁' : (0:ℝ)<a.lo := by exact_mod_cast h₁
  simp only [RatInterval.reciprocal,RatInterval.Contains,Rat.cast_div,Rat.cast_one]
  exact ⟨one_div_le_one_div_of_le (h₁'.trans_le ha.1) ha.2,one_div_le_one_div_of_le h₁' ha.1⟩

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
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

theorem signedMoment_abs_sub_bound {q x y : ℝ} (hq : 1<q) (h₂ : q≤2) :
    |signedMoment q y-signedMoment q x|≤2^(2-q)*|y-x|^(q-1) := by
  rcases le_total x y with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (signedMoment_mono hq.le h)),abs_of_nonneg (sub_nonneg.mpr h)]
    exact signedMoment_sub_bound hq h₂ h
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (signedMoment_mono hq.le h)),
      abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
    exact signedMoment_sub_bound hq h₂ h

private theorem multiply_power_sub_one {x q : ℝ} (_hx : 0≤x) (hq : 0<q) :
    x*x^(q-1)=x^q := by
  by_cases h0 : x=0
  · simp [h0,Real.zero_rpow hq.ne']
  · rw [mul_comm,← Real.rpow_add_one h0]
    congr 1
    ring

theorem moment_taylor_upper {q : ℝ} (hq : 1<q) (h₂ : q≤2) (x d : ℝ) :
    moment q (x+d)≤moment q x+q*signedMoment q x*d+2^(2-q)*moment q d := by
  let C := 2^(2-q)*moment q d
  let f := fun t : ℝ => (moment q x+q*signedMoment q x*d*t+C*t^q)-moment q (x+d*t)
  have hder (t : ℝ) :
      HasDerivAt f (C*q*t^(q-1)-q*d*(signedMoment q (x+d*t)-signedMoment q x)) t := by
    have hA := ((hasDerivAt_id t).const_mul (q*signedMoment q x*d)).const_add (moment q x)
    have hB := (Real.hasDerivAt_rpow_const (x:=t) (p:=q) (Or.inr hq.le)).const_mul C
    have hD : HasDerivAt (fun s : ℝ => x+d*s) d t := by
      simpa only [id_eq,mul_one] using ((hasDerivAt_id t).const_mul d).const_add x
    have hE := (hasDerivAt_moment hq _).comp t hD
    convert (hA.add hB).sub hE using 1 <;> first | rfl | ring
  have hf : MonotoneOn f (Icc (0:ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t _ => (hder t).continuousAt.continuousWithinAt)
      (fun t _ => (hder t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have ht₀ := (interior_subset ht : t∈Icc (0:ℝ) 1).1
    have hq₀ : 0<q := zero_lt_one.trans hq
    let g := signedMoment q (x+d*t)-signedMoment q x
    have H : |g|≤2^(2-q)*(|d|^(q-1)*t^(q-1)) := by
      have H := signedMoment_abs_sub_bound (x:=x) (y:=x+d*t) hq h₂
      simpa only [g,add_sub_cancel_left,abs_mul,abs_of_nonneg ht₀,
        Real.mul_rpow (abs_nonneg d) ht₀] using H
    have HH : q*d*g≤C*q*t^(q-1) := by
      calc
        q*d*g = q*(d*g) := by ring
        _ ≤ q*(|d| * |g|) := mul_le_mul_of_nonneg_left
          (by rw [←abs_mul]; exact le_abs_self _) hq₀.le
        _ ≤ q*(|d| * (2^(2-q)*(|d|^(q-1)*t^(q-1)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left H (abs_nonneg _)) hq₀.le
        _ = C*q*t^(q-1) := by
          dsimp [C,moment]
          calc
            _ = ((2:ℝ)^(2-q))*(|d| * |d|^(q-1))*q*t^(q-1) := by ring
            _ = _ := by rw [multiply_power_sub_one (abs_nonneg d) hq₀]
    rw [(hder t).deriv]
    exact sub_nonneg.mpr HH
  have H := hf (show (0:ℝ)∈Icc 0 1 by norm_num)
    (show (1:ℝ)∈Icc 0 1 by norm_num) zero_le_one
  simpa only [f,Real.zero_rpow (by linarith only [hq] : q≠0),mul_zero,add_zero,sub_self,
    Real.one_rpow,mul_one,sub_nonneg] using H

/-- A weighted collection of translated moments gains a power of its center gradient. -/
theorem weighted_moment_descent {ι : Type*} [Fintype ι] {q A : ℝ}
    (hq : 1<q) (h₂ : q≤2) (hA : 2^(2-q)≤A)
    (w x u : ι → ℝ) (hw : ∀ i,0≤w i) (hs : ∑ i,w i=1) (hu : ∀ i,|u i|=1) :
    let g := ∑ i,w i*u i*signedMoment q (x i)
    ∃ s : ℝ, (∑ i,w i*moment q (x i+u i*s))≤
      (∑ i,w i*moment q (x i))-(q-1)*(|g|^(q/(q-1))/A^(1/(q-1))) := by
  intro g
  let R : ℝ := 1/(q-1)
  let b := (|g|/A)^R
  let s := if 0≤g then -b else b
  have hA₀ : 0<A := (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) _).trans_le hA
  have hR : R*(q-1)=1 := by
    dsimp [R]
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr hq.ne')
  have hb : 0≤b := Real.rpow_nonneg (div_nonneg (abs_nonneg _) hA₀.le) _
  have hB : b^(q-1)=|g|/A := by
    dsimp only [b]
    rw [← Real.rpow_mul (div_nonneg (abs_nonneg _) hA₀.le),hR,Real.rpow_one]
  have hp : 0<q := zero_lt_one.trans hq
  have hP : A*b^q=|g| * b := by
    rw [← multiply_power_sub_one hb hp,hB]
    field_simp [hA₀.ne']
  have hS : |s|=b := by
    dsimp only [s]
    split <;> simp [abs_of_nonneg hb]
  have hGs : g*s= -(|g| * b) := by
    dsimp only [s]
    split
    · rw [abs_of_nonneg ‹0≤g›]; ring
    · rw [abs_of_neg (lt_of_not_ge ‹¬0≤g›)]; ring
  have hExp : R+1=q/(q-1) := by
    dsimp [R]
    field_simp [sub_ne_zero.mpr hq.ne']
    <;> ring
  have hGain : |g| * b=|g|^(q/(q-1))/A^R := by
    dsimp only [b]
    rw [Real.div_rpow (abs_nonneg _) hA₀.le,←mul_div_assoc,←hExp,mul_comm |g|]
    by_cases hg : g=0
    · have hr : 0<R+1 := by dsimp [R]; positivity
      simp [hg,Real.zero_rpow hr.ne']
    · rw [Real.rpow_add_one (abs_ne_zero.mpr hg)]
  refine ⟨s,?_⟩
  have upper (i : ι) :
      moment q (x i+u i*s)≤moment q (x i) + q*s*(u i*signedMoment q (x i))+A*b^q := by
    have H := moment_taylor_upper hq h₂ (x i) (u i*s)
    have hpw : moment q (u i*s)=b^q := by rw [moment,abs_mul,hu i,one_mul,hS]
    rw [hpw] at H
    have hPow := mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg hb q)
    linarith only [H,hPow,show q * signedMoment q (x i) * (u i*s)=q*s*(u i*signedMoment q (x i)) by ring]
  calc
    _ ≤ ∑ i,w i*(moment q (x i) + q*s*(u i*signedMoment q (x i))+A*b^q) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (upper i) (hw i)
    _ = (∑ i,w i*moment q (x i))+q*(g*s)+A*b^q := by
      simp_rw [mul_add,Finset.sum_add_distrib]
      have h (i : ι) : w i*(q*s*(u i*signedMoment q (x i)))=q*s*(w i*u i*signedMoment q (x i)) := by ring
      simp_rw [h,← Finset.mul_sum,← Finset.sum_mul,hs,one_mul]
      change _ = (∑ i,w i*moment q (x i))+q*(g*s)+A*b^q
      ring
    _ = _ := by
      rw [hGs,hP,← hGain]
      ring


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
namespace HlawkaSchatten.Threshold

set_option autoImplicit false

noncomputable def edgeMix (η : ℝ) : ℝ := (1+η)/2

noncomputable def edgeGap (q θ a b : ℝ) : ℝ :=
  θ*moment q a+(1-θ)*moment q b-moment q (θ*a+(1-θ)*b)

noncomputable def edgeLargeGap (q ε σ η t d : ℝ) : ℝ :=
  (1-ε+σ*ε)/2*edgeGap q (edgeMix η) (t-d) (t+d)+
    (1-ε-σ*ε)/2*edgeGap q (1-edgeMix η) (t-d) (t+d)

noncomputable def edgeSmallGap (q ε η a d : ℝ) : ℝ :=
  ε*edgeGap q (edgeMix η) (a-d+η*d) (a+d+η*d)

noncomputable def edgeScore (q ε σ η a t d s : ℝ) : ℝ :=
  (1-ε+σ*ε)/2*moment q (t-s)+(1-ε-σ*ε)/2*moment q (t+s)+
    ε*edgeMix η*moment q (a-d+s)+ε*(1-edgeMix η)*moment q (a+d+s)

noncomputable def edgeBudgetValue (q ε σ η a t d : ℝ) : ℝ :=
  ε*moment q a+(1-ε-σ*ε*η)/2*moment q (t+d)+
    (1-ε+σ*ε*η)/2*moment q (t-d)

theorem edge_budget_gap (q ε σ η a t d : ℝ) :
    edgeScore q ε σ η a t d (η*d)-edgeBudgetValue q ε σ η a t d=
      edgeSmallGap q ε η a d-edgeLargeGap q ε σ η t d := by
  have HA : edgeMix η*(a-d+η*d)+(1-edgeMix η)*(a+d+η*d)=a := by
    unfold edgeMix
    ring
  have HB : edgeMix η*(t-d)+(1-edgeMix η)*(t+d)=t-η*d := by
    unfold edgeMix
    ring
  have HC : (1-edgeMix η)*(t-d)+(1-(1-edgeMix η))*(t+d)=t+η*d := by
    unfold edgeMix
    ring
  simp only [edgeScore,edgeBudgetValue,edgeSmallGap,edgeLargeGap,edgeGap,HA,HB,HC]
  unfold edgeMix
  ring

theorem edge_smallGap_upper {q ε η a d : ℝ} (hq : 1<q) (hq₂ : q≤2)
    (hE : 0≤ε) (hη : |η|≤1) (hd : 0≤d) :
    edgeSmallGap q ε η a d≤ε*(1-η^2)*moment q d := by
  obtain ⟨hm,hM⟩ := abs_le.mp hη
  have h₀ : 0≤edgeMix η := by dsimp [edgeMix]; linarith only [hm]
  have h₁ : edgeMix η≤1 := by dsimp [edgeMix]; linarith only [hM]
  have H := moment_jensen_gap hq hq₂ h₀ h₁
    (show a-d+η*d≤a+d+η*d by linarith only [hd])
  have E : ((a+d+η*d)-(a-d+η*d))/2=d := by ring
  rw [E] at H
  unfold edgeSmallGap edgeGap
  refine (mul_le_mul_of_nonneg_left H hE).trans_eq ?_
  unfold edgeMix
  ring

theorem edge_largeGap_lower {q ε σ η t d : ℝ} (hq : 1<q) (hq₂ : q≤2)
    (h₀ : 0≤1-ε+σ*ε) (h₁ : 0≤1-ε-σ*ε)
    (hη : |η|≤1) (ht : 0≤t) (hd : 0≤d) (hB : 0<t+d) :
    q*(q-1)/2*(t+d)^(q-2)*(1-ε)*(1-η^2)*d^2≤edgeLargeGap q ε σ η t d := by
  obtain ⟨hm,hM⟩ := abs_le.mp hη
  have hθ₀ : 0≤edgeMix η := by dsimp [edgeMix]; linarith only [hm]
  have hθ₁ : edgeMix η≤1 := by dsimp [edgeMix]; linarith only [hM]
  have ha : |t-d|≤t+d := by
    exact abs_le.mpr ⟨by linarith only [ht],by linarith only [hd]⟩
  have hb : |t+d|≤t+d := by rw [abs_of_pos hB]
  have H := moment_jensen_gap_lower hq hq₂ hB ha hb hθ₀ hθ₁
  have G := moment_jensen_gap_lower hq hq₂ hB ha hb
    (sub_nonneg.mpr hθ₁) (by linarith only [hθ₀] : 1-edgeMix η≤1)
  have L := mul_le_mul_of_nonneg_left H (div_nonneg h₀ (by norm_num : (0:ℝ)≤2))
  have R := mul_le_mul_of_nonneg_left G (div_nonneg h₁ (by norm_num : (0:ℝ)≤2))
  unfold edgeLargeGap edgeGap
  refine le_trans ?_ (add_le_add L R)
  unfold edgeMix
  ring_nf
  exact le_rfl


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

private theorem vec_four_two {α : Type*} (a b c d : α) : (![a,b,c,d] : Fin 4 → α) 2=c := rfl
private theorem vec_four_three {α : Type*} (a b c d : α) : (![a,b,c,d] : Fin 4 → α) 3=d := rfl

noncomputable def edgeGradient (q ε σ η a t d s : ℝ) : ℝ :=
  -(1-ε+σ*ε)/2*signedMoment q (t-s)+(1-ε-σ*ε)/2*signedMoment q (t+s)+
    ε*edgeMix η*signedMoment q (a-d+s)+ε*(1-edgeMix η)*signedMoment q (a+d+s)

theorem edge_score_descent {q C ε σ η a t d s : ℝ} (hq : 1<q) (hq₂ : q≤2)
    (hC : 2^(2-q)≤C) (hE : 0≤ε) (hη : |η|≤1)
    (h₀ : 0≤1-ε+σ*ε) (h₁ : 0≤1-ε-σ*ε) :
    ∃ s', edgeScore q ε σ η a t d s'≤edgeScore q ε σ η a t d s-
      (q-1)*(|edgeGradient q ε σ η a t d s|^(q/(q-1))/C^(1/(q-1))) := by
  let w : Fin 4 → ℝ :=
    ![(1-ε+σ*ε)/2,(1-ε-σ*ε)/2,ε*edgeMix η,ε*(1-edgeMix η)]
  let x : Fin 4 → ℝ := ![t-s,t+s,a-d+s,a+d+s]
  let u : Fin 4 → ℝ := ![-1,1,1,1]
  obtain ⟨hm,hM⟩ := abs_le.mp hη
  have hθ₀ : 0≤edgeMix η := by dsimp [edgeMix]; linarith only [hm]
  have hθ₁ : edgeMix η≤1 := by dsimp [edgeMix]; linarith only [hM]
  have hW : ∀ i,0≤w i := by
    intro i
    fin_cases i
    · exact div_nonneg h₀ (by norm_num)
    · exact div_nonneg h₁ (by norm_num)
    · exact mul_nonneg hE hθ₀
    · exact mul_nonneg hE (sub_nonneg.mpr hθ₁)
  have hSum : ∑ i,w i=1 := by
    simp only [w,Fin.sum_univ_four,Matrix.cons_val_zero,Matrix.cons_val_one,
      vec_four_two,vec_four_three]
    ring
  have hU : ∀ i,|u i|=1 := by
    intro i
    fin_cases i <;> norm_num [u,Matrix.cons_val_two,Matrix.cons_val_three]
  obtain ⟨z,H⟩ := weighted_moment_descent hq hq₂ hC w x u hW hSum hU
  have E (z : ℝ) :
      (∑ i,w i*moment q (x i+u i*z))=edgeScore q ε σ η a t d (s+z) := by
    simp only [w,x,u,Fin.sum_univ_four,Matrix.cons_val_zero,Matrix.cons_val_one,
      vec_four_two,vec_four_three,edgeScore,one_mul,neg_one_mul]
    have e₀ : t-s + -z=t-(s+z) := by ring
    rw [e₀]
    simp only [add_assoc]
  have hG : (∑ i,w i*u i*signedMoment q (x i))=edgeGradient q ε σ η a t d s := by
    simp only [w,x,u,Fin.sum_univ_four,Matrix.cons_val_zero,Matrix.cons_val_one,
      vec_four_two,vec_four_three,edgeGradient]
    ring
  have E0 : (∑ i,w i*moment q (x i))=edgeScore q ε σ η a t d s := by
    simpa only [mul_zero,add_zero] using E 0
  refine ⟨s+z,?_⟩
  rw [←E z,←E0,←hG]
  exact H

theorem edge_smallGap_smooth {q ε η a d : ℝ} (hq : 1<q) (hq₂ : q≤2)
    (hE : 0≤ε) (hη : |η|≤1) (hd : 0≤d) (hA : 0 < |a|-2*d) :
    edgeSmallGap q ε η a d≤ε*(q*(q-1)/2)*(|a|-2*d)^(q-2)*(1-η^2)*d^2 := by
  obtain ⟨hm,hM⟩ := abs_le.mp hη
  have hθ₀ : 0≤edgeMix η := by dsimp [edgeMix]; linarith only [hm]
  have hθ₁ : edgeMix η≤1 := by dsimp [edgeMix]; linarith only [hM]
  have hu := mul_le_mul_of_nonneg_right hm hd
  have hv := mul_le_mul_of_nonneg_right hM hd
  have Hsign :
      (|a|-2*d≤a-d+η*d ∧ |a|-2*d≤a+d+η*d) ∨
        (a-d+η*d≤ -(|a|-2*d) ∧ a+d+η*d≤ -(|a|-2*d)) := by
    rcases le_total 0 a with H | H
    · left
      rw [abs_of_nonneg H]
      constructor <;> linarith only [hd,hu,hv]
    · right
      rw [abs_of_nonpos H]
      constructor <;> linarith only [hd,hu,hv]
  have H := moment_jensen_gap_upper_of_separation hq hq₂ hA Hsign hθ₀ hθ₁
  unfold edgeSmallGap edgeGap
  refine (mul_le_mul_of_nonneg_left H hE).trans_eq ?_
  unfold edgeMix
  ring

theorem abs_signedMoment {q x : ℝ} : |signedMoment q x|=|x|^(q-1) := by
  unfold signedMoment
  by_cases hx : 0≤x
  · rw [if_pos hx,abs_of_nonneg (Real.rpow_nonneg hx _),abs_of_nonneg hx]
  · have H : x<0 := lt_of_not_ge hx
    rw [if_neg hx,abs_neg,abs_of_nonneg (Real.rpow_nonneg (neg_nonneg.mpr H.le) _),abs_of_neg H]


end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold

set_option autoImplicit false

theorem power_sub_quadratic_upper {q e c d : ℝ} (hq : 0<q) (hq₂ : q<2)
    (he : 0<e) (hc : 0<c) (hd : 0≤d) :
    e*d^q-c*d^2≤(1-q/2)*e*(q*e/(2*c))^(q/(2-q)) := by
  let a := q*e/(2*c)
  let t := a^(1/(2-q))
  have hz : 0<2-q := sub_pos.mpr hq₂
  have ha : 0<a := by dsimp [a]; positivity
  have ht : 0<t := Real.rpow_pos_of_pos ha _
  have hT : t^(2-q)=a := by
    dsimp only [t]
    rw [←Real.rpow_mul ha.le,div_mul_cancel₀ _ hz.ne',Real.rpow_one]
  have hTq : t^q=a^(q/(2-q)) := by
    dsimp only [t]
    rw [←Real.rpow_mul ha.le]
    congr 1
    ring
  have hRatio : t^q/t^2=1/a := by
    rw [← Real.rpow_natCast t 2,←Real.rpow_sub ht]
    norm_num
    rw [show q-2= -(2-q) by ring,Real.rpow_neg ht.le,hT]
  let u := d/t
  have hu : 0≤u := div_nonneg hd ht.le
  have H := rpow_one_add_le_one_add_mul_self
    (by linarith only [sq_nonneg u] : -1≤u^2-1) (by positivity : 0≤q/2)
    (by linarith only [hq₂] : q/2≤1)
  rw [show 1+(u^2-1)=u^2 by ring,←Real.rpow_natCast u 2,←Real.rpow_mul hu] at H
  rw [show ((2:ℕ):ℝ)*(q/2)=q by push_cast; ring] at H
  rw [Real.rpow_natCast u 2] at H
  have hScaled : e*d^q≤e*t^q*(1+q/2*(u^2-1)) := by
    have H' := mul_le_mul_of_nonneg_left H (mul_nonneg he.le (Real.rpow_nonneg ht.le q))
    have hEq : t^q*u^q=d^q := by
      rw [← Real.mul_rpow ht.le hu,show t*u=d by dsimp [u]; field_simp [ht.ne']]
    calc
      _ = (e*t^q)*u^q := by rw [mul_assoc,hEq]
      _ ≤ _ := H'
  have hQuad : e*t^q*(q/2)*u^2=c*d^2 := by
    calc
      _ = (e*(q/2))*(t^q/t^2)*d^2 := by dsimp [u]; rw [div_pow]; ring
      _ = _ := by rw [hRatio]; dsimp [a]; field_simp [hc.ne',hq.ne',he.ne'] <;> ring
  have hEq : e*t^q*(1+q/2*(u^2-1))=c*d^2+(1-q/2)*e*a^(q/(2-q)) := by
    calc
      _ = e*t^q*(q/2)*u^2+(1-q/2)*e*t^q := by ring
      _ = _ := by rw [hQuad,hTq]
  rw [hEq] at hScaled
  exact sub_le_iff_le_add.mpr (by simpa only [add_comm] using hScaled)


end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold

set_option autoImplicit false

theorem signedMoment_lipschitz_separated {q B x y : ℝ} (hq : 1<q) (hq₂ : q≤2) (hB : 0<B)
    (hs : (B≤x ∧ B≤y) ∨ (x≤ -B ∧ y≤ -B)) :
    |signedMoment q y-signedMoment q x|≤(q-1)*B^(q-2)*|y-x| := by
  have positive {x y : ℝ} (hx : B≤x) (hy : B≤y) :
      |y^(q-1)-x^(q-1)|≤(q-1)*B^(q-2)*|y-x| := by
    have he := sub_nonneg.mpr hq.le
    rcases le_total x y with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow (hB.le.trans hx) h he)),
        abs_of_nonneg (sub_nonneg.mpr h)]
      exact rpow_sub_upper hq hq₂ hB hx h
    · rw [abs_sub_comm (y^(q-1)),abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow (hB.le.trans hy) h he)),
        abs_sub_comm y x,abs_of_nonneg (sub_nonneg.mpr h)]
      exact rpow_sub_upper hq hq₂ hB hy h
  unfold signedMoment
  rcases hs with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · rw [if_pos (hB.le.trans hy),if_pos (hB.le.trans hx)]
    exact positive hx hy
  · have hx₀ : ¬0≤x := not_le.mpr (hx.trans_lt (neg_lt_zero.mpr hB))
    have hy₀ : ¬0≤y := not_le.mpr (hy.trans_lt (neg_lt_zero.mpr hB))
    rw [if_neg hx₀,if_neg hy₀,neg_sub_neg]
    have H := positive (x:= -y) (y:= -x) (le_neg.mp hy) (le_neg.mp hx)
    convert H using 1 <;> first | rfl | ring

noncomputable def largeShift (q a b t s : ℝ) : ℝ :=
  a*(signedMoment q t-signedMoment q (t-s))+
    b*(signedMoment q (t+s)-signedMoment q t)

theorem largeShift_abs_power {q a b t s : ℝ} (hq : 1<q) (hq₂ : q≤2)
    (ha : 0≤a) (hb : 0≤b) (ha' : a≤1/2) (hb' : b≤1/2) :
    |largeShift q a b t s|≤|s|^(q-1) := by
  have positive {a b s : ℝ} (ha : 0≤a) (hb : 0≤b) (ha' : a≤1/2) (hb' : b≤1/2) (hs : 0≤s) :
      |largeShift q a b t s|≤s^(q-1) := by
    have A := signedMoment_mono hq.le (show t-s≤t by linarith only [hs])
    have B := signedMoment_mono hq.le (show t≤t+s by linarith only [hs])
    have h := add_nonneg (mul_nonneg ha (sub_nonneg.mpr A)) (mul_nonneg hb (sub_nonneg.mpr B))
    unfold largeShift
    rw [abs_of_nonneg h]
    have H := add_le_add (mul_le_mul_of_nonneg_right ha' (sub_nonneg.mpr A))
      (mul_le_mul_of_nonneg_right hb' (sub_nonneg.mpr B))
    have G := mul_le_mul_of_nonneg_left (signedMoment_sub_bound hq hq₂
      (show t-s≤t+s by linarith only [hs])) (by norm_num : (0:ℝ)≤1/2)
    have E : (1/2:ℝ)*((2:ℝ)^(2-q)*(t+s-(t-s))^(q-1))=s^(q-1) := by
      rw [show t+s-(t-s)=2*s by ring,Real.mul_rpow (by norm_num) hs]
      have hpow : (2:ℝ)^(2-q)*2^(q-1)=2 := by
        rw [←Real.rpow_add (by norm_num : (0:ℝ)<2),show (2-q)+(q-1)=1 by ring,
          Real.rpow_one]
      calc
        _ = (1/2:ℝ)*(2^(2-q)*2^(q-1))*s^(q-1) := by ring
        _ = _ := by rw [hpow]; ring
    rw [E] at G
    linarith only [H,G]
  rcases le_total 0 s with hs | hs
  · rw [abs_of_nonneg hs]
    exact positive ha hb ha' hb' hs
  · have E : largeShift q b a t (-s)= -(largeShift q a b t s) := by
      unfold largeShift
      rw [sub_neg_eq_add,show t+ -s=t-s by ring]
      ring
    rw [abs_of_nonpos hs]
    simpa only [E,abs_neg] using positive hb ha hb' ha' (neg_nonneg.mpr hs)

theorem largeShift_abs_smooth {q a b t d s : ℝ} (hq : 1<q) (hq₂ : q≤2)
    (ha : 0≤a) (hb : 0≤b) (hSum : a+b≤1) (hd : |s|≤d) (hT : 0<t-d) :
    |largeShift q a b t s|≤(q-1)*(t-d)^(q-2)*d := by
  obtain ⟨hlo,hhi⟩ := abs_le.mp hd
  have hd₀ := (abs_nonneg s).trans hd
  have h0 : t-d≤t := by linarith only [hd₀]
  have h1 : t-d≤t-s := by linarith only [hhi]
  have h2 : t-d≤t+s := by linarith only [hlo]
  have H := signedMoment_lipschitz_separated hq hq₂ hT (Or.inl ⟨h1,h0⟩)
  have G := signedMoment_lipschitz_separated hq hq₂ hT (Or.inl ⟨h0,h2⟩)
  rw [show t-(t-s)=s by ring] at H
  rw [add_sub_cancel_left] at G
  let C := (q-1)*(t-d)^(q-2)
  have hC : 0≤C := mul_nonneg (sub_nonneg.mpr hq.le) (Real.rpow_nonneg hT.le _)
  unfold largeShift
  calc
    _ ≤ a * |signedMoment q t-signedMoment q (t-s)| +
          b * |signedMoment q (t+s)-signedMoment q t| := by
      simpa only [abs_mul,abs_of_nonneg ha,abs_of_nonneg hb] using abs_add_le
        (a*(signedMoment q t-signedMoment q (t-s))) (b*(signedMoment q (t+s)-signedMoment q t))
    _ ≤ a*(C * |s|)+b*(C * |s|) :=
      add_le_add (mul_le_mul_of_nonneg_left H ha) (mul_le_mul_of_nonneg_left G hb)
    _ = C*((a+b) * |s|) := by ring
    _ ≤ C*d := mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (abs_nonneg _) hSum).trans hd) hC

noncomputable def smallPairGradient (q e θ a d s : ℝ) : ℝ :=
  e*θ*signedMoment q (a-d+s)+e*(1-θ)*signedMoment q (a+d+s)

private theorem smallPair_abs_arguments {a d s : ℝ} (hd : |s|≤d) :
    |a-d+s|≤|a|+2*d ∧ |a+d+s|≤|a|+2*d := by
  have hd₀ := (abs_nonneg s).trans hd
  have hminus : |a-d|≤|a|+d := by
    simpa only [sub_eq_add_neg,abs_neg,abs_of_nonneg hd₀] using abs_add_le a (-d)
  have hplus : |a+d|≤|a|+d := by simpa only [abs_of_nonneg hd₀] using abs_add_le a d
  constructor
  · exact (abs_add_le (a-d) s).trans (by linarith only [hminus,hd])
  · exact (abs_add_le (a+d) s).trans (by linarith only [hplus,hd])

private theorem weighted_pair_abs_le {a b x y C : ℝ} (ha : 0≤a) (hb : 0≤b)
    (hx : |x|≤C) (hy : |y|≤C) : |a*x+b*y|≤(a+b)*C := by
  calc
    _ ≤ a * |x| + b * |y| := by
      simpa only [abs_mul,abs_of_nonneg ha,abs_of_nonneg hb] using abs_add_le (a*x) (b*y)
    _ ≤ a*C+b*C := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = _ := by ring

theorem smallPairGradient_abs {q e θ a d s : ℝ} (hq : 1<q)
    (he : 0≤e) (hθ : 0≤θ) (hθ₁ : θ≤1) (hd : |s|≤d) :
    |smallPairGradient q e θ a d s|≤e*(|a|+2*d)^(q-1) := by
  obtain ⟨hm,hp⟩ := smallPair_abs_arguments (a:=a) hd
  have A := Real.rpow_le_rpow (abs_nonneg (a-d+s)) hm (sub_nonneg.mpr hq.le)
  have B := Real.rpow_le_rpow (abs_nonneg (a+d+s)) hp (sub_nonneg.mpr hq.le)
  rw [←abs_signedMoment (q:=q)] at A B
  unfold smallPairGradient
  have H := weighted_pair_abs_le (mul_nonneg he hθ) (mul_nonneg he (sub_nonneg.mpr hθ₁)) A B
  exact H.trans_eq (by ring)

theorem smallPairGradient_shift_smooth {q e θ a d s : ℝ} (hq : 1<q) (hq₂ : q≤2)
    (he : 0≤e) (hθ : 0≤θ) (hθ₁ : θ≤1) (hd : |s|≤d) (hA : 0 < |a|-2*d) :
    |smallPairGradient q e θ a d s-e*signedMoment q a|≤
      e*((q-1)*(|a|-2*d)^(q-2)*(2*d)) := by
  obtain ⟨hs₀,hs₁⟩ := abs_le.mp hd
  have hd₀ := (abs_nonneg s).trans hd
  have hsign (v : ℝ) (hv : |v|≤2*d) :
      ((|a|-2*d≤a ∧ |a|-2*d≤a+v) ∨
        (a≤ -(|a|-2*d) ∧ a+v≤ -(|a|-2*d))) := by
    obtain ⟨hv₀,hv₁⟩ := abs_le.mp hv
    rcases le_total 0 a with h | h
    · left; rw [abs_of_nonneg h]
      constructor <;> linarith only [hd₀,hv₀]
    · right; rw [abs_of_nonpos h]
      constructor <;> linarith only [hd₀,hv₁]
  let C := (q-1)*(|a|-2*d)^(q-2)
  have hC : 0≤C := mul_nonneg (sub_nonneg.mpr hq.le) (Real.rpow_nonneg hA.le _)
  have secant {v : ℝ} (hv : |v|≤2*d) :
      |signedMoment q (a+v)-signedMoment q a|≤C*(2*d) := by
    have H := signedMoment_lipschitz_separated hq hq₂ hA (hsign v hv)
    rw [add_sub_cancel_left] at H
    exact H.trans (mul_le_mul_of_nonneg_left hv hC)
  have e₀ : a-d+s=a+(-d+s) := by ring
  have e₁ : a+d+s=a+(d+s) := by ring
  have A := secant (v:= -d+s) (abs_le.mpr ⟨by linarith only [hs₀],by linarith only [hs₁,hd₀]⟩)
  have B := secant (v:= d+s) (abs_le.mpr ⟨by linarith only [hs₀,hd₀],by linarith only [hs₁]⟩)
  rw [←e₀] at A
  rw [←e₁] at B
  have E : smallPairGradient q e θ a d s-e*signedMoment q a=
      (e*θ)*(signedMoment q (a-d+s)-signedMoment q a)+
        (e*(1-θ))*(signedMoment q (a+d+s)-signedMoment q a) := by
    unfold smallPairGradient
    ring
  rw [E]
  have H := weighted_pair_abs_le (mul_nonneg he hθ) (mul_nonneg he (sub_nonneg.mpr hθ₁)) A B
  exact H.trans_eq (by ring)

theorem edgeGradient_split (q e σ η a t d s : ℝ) :
    edgeGradient q e σ η a t d s= -(σ*e*signedMoment q t)+
      largeShift q ((1-e+σ*e)/2) ((1-e-σ*e)/2) t s+smallPairGradient q e (edgeMix η) a d s := by
  unfold edgeGradient largeShift smallPairGradient
  ring


end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 1500000

private theorem edge_rpow_root_bound {d z u m : ℝ} (hd : 0≤d) (hz : 0<z)
    (hu : 0≤u) (hm : 0≤m) (H : d^z≤u*m) :
    d≤u^(1/z)*m^(1/z) := by
  have T := Real.rpow_le_rpow (Real.rpow_nonneg hd z) H (div_nonneg zero_le_one hz.le)
  rw [←Real.rpow_mul hd,mul_one_div_cancel hz.ne',Real.rpow_one,Real.mul_rpow hu hm] at T
  exact T

private theorem edge_fraction_bound {ε E : ℝ} (hE₀ : 0<E) (hE₁ : E<1) (hε₀ : 0≤ε) (hε : ε≤E) :
    ε/(1-ε)≤(ε/E)*(E/(1-E)) := by
  have h₀ : 0<1-E := sub_pos.mpr hE₁
  calc
    _ ≤ ε/(1-E) := div_le_div_of_nonneg_left hε₀ h₀ (sub_le_sub_left hε 1)
    _ = _ := by field_simp [hE₀.ne',h₀.ne']

theorem edge_positive_defect_local {q E ε σ η a t d D U : ℝ}
    (hq : 1<q) (hq₂ : q<2) (hE₀ : 0<E) (hE₁ : E<1) (hε₀ : 0<ε) (hε : ε≤E)
    (h₀ : 0≤1-ε+σ*ε) (h₁ : 0≤1-ε-σ*ε) (hη : |η|<1)
    (ht : 0≤t) (hd : 0≤d) (hNorm : t+d=1)
    (hD : (E/((q*(q-1)/2)*(1-E)))^(1/(2-q))≤D)
    (hU₀ : 4*D≤U) (hU₁ : 2*D+(E/(1-E))^(1/(2-q))≤U)
    (hPos : edgeLargeGap q ε σ η t d<edgeSmallGap q ε η a d) :
    d≤D*(ε/E)^(1/(2-q)) ∧ |a|≤U*(ε/E)^(1/(2-q)) := by
  let B := q*(q-1)/2
  let z := 2-q
  let u := ε/E
  have hZ : 0<z := sub_pos.mpr hq₂
  have hB : 0<B := by dsimp [B]; positivity
  have hU : 0≤u := div_nonneg hε₀.le hE₀.le
  have hW : 0<1-ε := sub_pos.mpr (hε.trans_lt hE₁)
  have hW' : 0<1-E := sub_pos.mpr hE₁
  have hη' : 0<1-η^2 := by
    obtain ⟨hm,hM⟩ := abs_lt.mp hη
    have h := mul_pos (sub_pos.mpr hM) (by linarith only [hm] : 0<1+η)
    nlinarith only [h]
  have hP : 0<q := zero_lt_one.trans hq
  have H := edge_largeGap_lower hq hq₂.le h₀ h₁ hη.le ht hd (by linarith only [hNorm])
  rw [hNorm,Real.one_rpow,mul_one] at H
  change B*(1-ε)*(1-η^2)*d^2≤_ at H
  have Hsmall := edge_smallGap_upper (a:=a) hq hq₂.le hε₀.le hη.le hd
  rw [moment,abs_of_nonneg hd] at Hsmall
  have T := (H.trans_lt hPos).trans_le Hsmall
  have hd' : 0<d := by
    rcases hd.eq_or_lt with h | h
    · rw [←h,Real.zero_rpow hP.ne'] at T
      norm_num at T
    · exact h
  have hEq : d^2=d^q*d^z := by
    rw [←Real.rpow_add hd',show q+z=2 by dsimp [z]; ring]
    exact (Real.rpow_natCast d 2).symm
  have hDpow₀ : B*(1-ε)*d^z<ε := by
    rw [hEq] at T
    have X : (B*(1-ε)*d^z)*((1-η^2)*d^q)<ε*((1-η^2)*d^q) := by
      calc
        _ = B*(1-ε)*(1-η^2)*(d^q*d^z) := by ring
        _ < ε*(1-η^2)*d^q := T
        _ = _ := by ring
    exact lt_of_mul_lt_mul_right X (mul_nonneg hη'.le (Real.rpow_nonneg hd q))
  have hDpow : d^z≤u*(E/(B*(1-E))) := by
    calc
      _ ≤ ε/(B*(1-ε)) := (le_div_iff₀ (mul_pos hB hW)).mpr (by
        linarith only [hDpow₀,show d^z*(B*(1-ε))=B*(1-ε)*d^z by ring])
      _ ≤ ε/(B*(1-E)) := div_le_div_of_nonneg_left hε₀.le (mul_pos hB hW')
        (mul_le_mul_of_nonneg_left (sub_le_sub_left hε 1) hB.le)
      _ = _ := by dsimp only [u]; field_simp [hE₀.ne',hB.ne',hW'.ne']
  have hDroot := edge_rpow_root_bound hd hZ hU (div_nonneg hE₀.le (mul_nonneg hB.le hW'.le)) hDpow
  have hn := Real.rpow_nonneg hU (1/z)
  have hFinalD : d≤D*u^(1/z) := hDroot.trans (by nlinarith only [mul_le_mul_of_nonneg_left hD hn])
  refine ⟨hFinalD,?_⟩
  by_cases hcase : |a|≤4*d
  · exact hcase.trans (by
      have H := mul_le_mul_of_nonneg_left hFinalD (by norm_num : (0:ℝ)≤4)
      have G := mul_le_mul_of_nonneg_right hU₀ hn
      nlinarith only [H,G])
  have hX : 0 < |a|-2*d := by linarith only [hcase,hd]
  have G := (H.trans_lt hPos).trans_le (edge_smallGap_smooth hq hq₂.le hε₀.le hη.le hd hX)
  have G' : 1-ε<ε*(|a|-2*d)^(q-2) := by
    have S : (1-ε)*(B*((1-η^2)*d^2))<(ε*(|a|-2*d)^(q-2))*(B*((1-η^2)*d^2)) := by
      calc
        _ = B*(1-ε)*(1-η^2)*d^2 := by ring
        _ < ε*B*(|a|-2*d)^(q-2)*(1-η^2)*d^2 := G
        _ = _ := by ring
    exact lt_of_mul_lt_mul_right S (mul_nonneg hB.le (mul_nonneg hη'.le (sq_nonneg d)))
  have HC : (|a|-2*d)^z≤u*(E/(1-E)) := by
    have hJ : 0<(|a|-2*d)^z := Real.rpow_pos_of_pos hX _
    have E₀ : (|a|-2*d)^(q-2)=((|a|-2*d)^z)⁻¹ := by
      rw [show q-2= -z by dsimp [z]; ring,Real.rpow_neg hX.le]
    rw [E₀,←div_eq_mul_inv,lt_div_iff₀ hJ] at G'
    exact ((le_div_iff₀ hW).mpr (by linarith only [G',mul_comm (1-ε) ((|a|-2*d)^z)])).trans
      (edge_fraction_bound hE₀ hE₁ hε₀.le hε)
  have HD := edge_rpow_root_bound hX.le hZ hU (div_nonneg hE₀.le hW'.le) HC
  have HF := mul_le_mul_of_nonneg_right hU₁ hn
  nlinarith only [hFinalD,HD,HF]

theorem edge_raw_excess_bound {q E ε σ η a t d M : ℝ}
    (hq : 1<q) (hq₂ : q<2) (hE₀ : 0<E) (hE₁ : E<1) (hε₀ : 0<ε) (hε : ε≤E)
    (h₀ : 0≤1-ε+σ*ε) (h₁ : 0≤1-ε-σ*ε) (hη : |η|≤1)
    (ht : 0≤t) (hd : 0≤d) (hNorm : t+d=1)
    (hConst : (1-q/2)*E*(q*E/(2*(q*(q-1)/2)*(1-E)))^(q/(2-q))≤M) :
    edgeSmallGap q ε η a d-edgeLargeGap q ε σ η t d≤
      M*(1-η^2)*(ε/E)^(2/(2-q)) := by
  let B := q*(q-1)/2
  let c := B*(1-E)
  let z := 2-q
  let u := ε/E
  have hp : 0<q := zero_lt_one.trans hq
  have hZ : 0<z := sub_pos.mpr hq₂
  have hB : 0<B := by dsimp [B]; positivity
  have hc : 0<c := mul_pos hB (sub_pos.mpr hE₁)
  have hu : 0<u := div_pos hε₀ hE₀
  have hη' : 0≤1-η^2 := by
    obtain ⟨hm,hM⟩ := abs_le.mp hη
    nlinarith only [mul_nonneg (sub_nonneg.mpr hM) (by linarith only [hm] : 0≤1+η)]
  have hL := edge_smallGap_upper (a:=a) hq hq₂.le hε₀.le hη hd
  rw [moment,abs_of_nonneg hd] at hL
  have hH := edge_largeGap_lower hq hq₂.le h₀ h₁ hη ht hd (by linarith only [hNorm])
  rw [hNorm,Real.one_rpow,mul_one] at hH
  have hH' : c*(1-η^2)*d^2≤edgeLargeGap q ε σ η t d := by
    apply le_trans _ hH
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hε 1) hB.le) hη') (sq_nonneg _)
  have hRaw : edgeSmallGap q ε η a d-edgeLargeGap q ε σ η t d≤
      (1-η^2)*(ε*d^q-c*d^2) := by
    nlinarith only [hL,hH']
  have hMax := power_sub_quadratic_upper hp hq₂ hε₀ hc hd
  have hScale : ε=E*u := by dsimp [u]; field_simp [hE₀.ne']
  have hBase : q*ε/(2*c)=u*(q*E/(2*c)) := by
    rw [hScale]
    ring
  have hPow : u*u^(q/z)=u^(2/z) := by
    rw [mul_comm,←Real.rpow_add_one hu.ne']
    congr 1
    apply (eq_div_iff hZ.ne').2
    rw [add_mul,div_mul_cancel₀ _ hZ.ne',one_mul]
    dsimp [z]
    ring
  have hFinal : (1-q/2)*ε*(q*ε/(2*c))^(q/z)≤M*u^(2/z) := by
    have hBase₀ : 0≤q*E/(2*c) := by positivity
    rw [hBase,Real.mul_rpow hu.le hBase₀]
    nth_rw 1 [hScale]
    calc
      _ = ((1-q/2)*E*(q*E/(2*c))^(q/z))*(u*u^(q/z)) := by ring
      _ ≤ _ := by
        rw [hPow]
        have hConst' : (1-q/2)*E*(q*E/(2*c))^(q/z)≤M := by
          convert hConst using 1 <;> dsimp [c,B,z] <;> ring
        exact mul_le_mul_of_nonneg_right hConst' (Real.rpow_nonneg hu.le _)
  exact hRaw.trans ((mul_le_mul_of_nonneg_left (hMax.trans hFinal) hη').trans_eq (by ring))

theorem edge_descent_gain_scaled {q E ε C ξ g M : ℝ}
    (hq : 1<q) (_hq₂ : q<2) (hE : 0<E) (hε : 0<ε) (hεE : ε≤E)
    (hC : 0<C) (hξ : 0≤ξ) (hG : ξ*ε≤|g|) (hM : 0≤M)
    (hExponent : q/(q-1)≤2/(2-q))
    (hConst : M≤(q-1)*((ξ*E)^(q/(q-1))/C^(1/(q-1)))) :
    M*(ε/E)^(2/(2-q))≤(q-1)*(|g|^(q/(q-1))/C^(1/(q-1))) := by
  let u := ε/E
  let p := q/(q-1)
  let R := 1/(q-1)
  have hu : 0<u := div_pos hε hE
  have hu₁ : u≤1 := (div_le_one hE).mpr hεE
  have hP : 0<p := div_pos (zero_lt_one.trans hq) (sub_pos.mpr hq)
  have H := Real.rpow_le_rpow_of_exponent_ge' hu.le hu₁ hP.le hExponent
  have hBase : ξ*ε=(ξ*E)*u := by dsimp [u]; field_simp [hE.ne']
  have hR : 0<C^R := Real.rpow_pos_of_pos hC _
  have hG' := Real.rpow_le_rpow (mul_nonneg hξ hε.le) hG hP.le
  change M*u^(2/(2-q))≤(q-1)*(|g|^p/C^R)
  calc
    _ ≤ M*u^p := mul_le_mul_of_nonneg_left H hM
    _ ≤ (q-1)*((ξ*E)^p/C^R)*u^p :=
      mul_le_mul_of_nonneg_right hConst (Real.rpow_nonneg hu.le _)
    _ = (q-1)*((ξ*ε)^p/C^R) := by
      rw [hBase,Real.mul_rpow (mul_nonneg hξ hE.le) hu.le]
      ring
    _ ≤ _ := by gcongr


end HlawkaSchatten.Threshold
end

section
open Set

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 1500000

noncomputable def pairAverage (q t d : ℝ) : ℝ :=
  (moment q (t+d)+moment q (t-d))/2

theorem pairAverage_nonneg (q t d : ℝ) : 0≤pairAverage q t d :=
  div_nonneg (add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _))
    (by norm_num)

theorem pairAverage_lower {q : ℝ} (hq : 1≤q) (t d : ℝ) :
    moment q t≤pairAverage q t d ∧ moment q d≤pairAverage q t d := by
  have HH : (0:ℝ)≤1/2 := by norm_num
  have Hsum : (1/2:ℝ)+(1/2:ℝ)=1 := by norm_num
  have H₀ := (moment_convex hq).2 (mem_univ (t+d)) (mem_univ (t-d)) HH HH Hsum
  have H₁ := (moment_convex hq).2 (mem_univ (t+d)) (mem_univ (-(t-d))) HH HH Hsum
  simp only [smul_eq_mul] at H₀ H₁
  rw [show (1/2:ℝ)*(t+d)+1/2*(t-d)=t by ring] at H₀
  rw [show (1/2:ℝ)*(t+d)+1/2* -(t-d)=d by ring,
    show moment q (-(t-d))=moment q (t-d) by simp only [moment,abs_neg]] at H₁
  unfold pairAverage
  constructor <;> linarith only [H₀,H₁]

theorem pairAverage_le_one_dimensions {q t d : ℝ} (hq : 1≤q) (ht : 0≤t) (hd : 0≤d)
    (H : pairAverage q t d≤1) : t≤1 ∧ d≤1 ∧ t+d≤2^(1/q) := by
  have hq₀ := zero_lt_one.trans_le hq
  have hOne {x : ℝ} (hx : 0≤x) (J : moment q x≤1) : x≤1 := by
    by_contra! h
    have HH := Real.rpow_lt_rpow (by norm_num : (0:ℝ)≤1) h hq₀
    rw [Real.one_rpow] at HH
    exact HH.not_ge (by simpa [moment,abs_of_nonneg hx] using J)
  obtain ⟨hT,hD⟩ := pairAverage_lower hq t d
  refine ⟨hOne ht (hT.trans H),hOne hd (hD.trans H),?_⟩
  have hpos : 0≤t+d := add_nonneg ht hd
  have Hpow : (t+d)^q≤2 := by
    unfold pairAverage at H
    have hM : 0≤moment q (t-d) := Real.rpow_nonneg (abs_nonneg _) _
    unfold moment at H
    change 0≤|t-d|^q at hM
    rw [abs_of_nonneg hpos] at H
    exact (by linarith only [H,hM] : (t+d)^q≤2)
  have HH := Real.rpow_le_rpow (Real.rpow_nonneg hpos q) Hpow (by positivity : 0≤1/q)
  rw [←Real.rpow_mul hpos,mul_one_div_cancel hq₀.ne',Real.rpow_one] at HH
  exact HH

noncomputable def edgeTailHigh (q E : ℝ) : ℝ :=
  (q*(q-1)/2)*(1-E)/2^((2-q)/q)

noncomputable def edgeTailLow (q E : ℝ) : ℝ :=
  max ((q*(q-1)/2)*E*2^(2-q)) (E*4^(2-q))

theorem edge_far_tail_gap {q E ε σ η a t d D M : ℝ}
    (hq : 1<q) (hq₂ : q<2) (hE₀ : 0<E) (hE₁ : E<1) (hε₀ : 0<ε) (hε : ε≤E)
    (h₀ : 0≤1-ε+σ*ε) (h₁ : 0≤1-ε-σ*ε) (hη : |η|≤1)
    (ht : 0≤t) (hd : 0≤d) (ha : |a|=1) (hAvg : pairAverage q t d≤1)
    (hD₀ : 0<D) (hD : D*(ε/E)^(1/(2-q))≤d)
    (hRate : edgeTailLow q E≤edgeTailHigh q E)
    (hNum : M≤(edgeTailHigh q E-edgeTailLow q E)*D^2) :
    M*(1-η^2)*(ε/E)^(2/(2-q))≤edgeLargeGap q ε σ η t d-edgeSmallGap q ε η a d := by
  let B := q*(q-1)/2
  let z := 2-q
  let u := ε/E
  have hz : 0<z := sub_pos.mpr hq₂
  have hq₀ := zero_lt_one.trans hq
  have hZ' : q-2= -z := by dsimp [z]; ring
  have hB : 0<B := by dsimp [B]; positivity
  have hu := div_pos hε₀ hE₀
  have hd₁ : 0<d := (mul_pos hD₀ (Real.rpow_pos_of_pos hu _)).trans_le hD
  have hη' : 0≤1-η^2 := by
    obtain ⟨hm,hM⟩ := abs_le.mp hη
    nlinarith only [mul_nonneg (sub_nonneg.mpr hM) (by linarith only [hm] : 0≤1+η)]
  have hPos : 0<t+d := add_pos_of_nonneg_of_pos ht hd₁
  obtain ⟨_,_,hRadius⟩ := pairAverage_le_one_dimensions hq.le ht hd hAvg
  have H := edge_largeGap_lower hq hq₂.le h₀ h₁ hη ht hd hPos
  have powH : 1/(2:ℝ)^(z/q)≤(t+d)^(q-2) := by
    have HH := Real.rpow_le_rpow_of_nonpos hPos hRadius (sub_nonpos.mpr hq₂.le)
    rw [←Real.rpow_mul (by norm_num : (0:ℝ)≤2),hZ',
      show 1/q * -z= -(z/q) by ring,Real.rpow_neg (by norm_num : (0:ℝ)≤2)] at HH
    simpa only [one_div,hZ'] using HH
  have hHigh : edgeTailHigh q E*(1-η^2)*d^2≤edgeLargeGap q ε σ η t d := by
    unfold edgeTailHigh
    change B*(1-E)/2^(z/q)*(1-η^2)*d^2≤_
    have H' := mul_le_mul (mul_le_mul_of_nonneg_left powH hB.le) (sub_le_sub_left hε 1)
      (sub_nonneg.mpr hE₁.le) (by positivity)
    have G := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right H' hη') (sq_nonneg d)
    refine le_trans ?_ (G.trans H)
    ring_nf
    exact le_rfl
  have hLow : edgeSmallGap q ε η a d≤edgeTailLow q E*(1-η^2)*d^2 := by
    unfold edgeTailLow
    by_cases hSmall : d≤1/4
    · have hA : 0 < |a|-2*d := by rw [ha]; linarith only [hSmall]
      have H := edge_smallGap_smooth hq hq₂.le hε₀.le hη hd hA
      have tPow : (|a|-2*d)^(q-2)≤(2:ℝ)^z := by
        have G := Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ)<1/2)
          (by rw [ha]; linarith only [hSmall] : 1/2≤|a|-2*d) (sub_nonpos.mpr hq₂.le)
        rw [hZ',one_div,Real.inv_rpow (by norm_num : (0:ℝ)≤2),
          Real.rpow_neg (by norm_num : (0:ℝ)≤2),inv_inv] at G
        simpa only [hZ'] using G
      have G := mul_le_mul (mul_le_mul_of_nonneg_right hε hB.le) tPow (Real.rpow_nonneg hA.le _)
        (mul_nonneg hE₀.le hB.le)
      have X := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right G hη') (sq_nonneg d)
      have E₀ : E*B*(2:ℝ)^z=B*E*(2:ℝ)^z := by ring
      rw [E₀] at X
      exact H.trans (X.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hη') (sq_nonneg d)))
    · have hd₄ : 1/4≤d := le_of_lt (lt_of_not_ge hSmall)
      have H := edge_smallGap_upper (a:=a) hq hq₂.le hε₀.le hη hd
      rw [moment,abs_of_nonneg hd] at H
      have powL : d^q≤4^z*d^2 := by
        have G := Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ)<1/4) hd₄ (sub_nonpos.mpr hq₂.le)
        rw [hZ',one_div,Real.inv_rpow (by norm_num : (0:ℝ)≤4),
          Real.rpow_neg (by norm_num : (0:ℝ)≤4),inv_inv] at G
        have H := mul_le_mul_of_nonneg_right G (sq_nonneg d)
        have E₀ : d^q=d^(-z)*d^2 := by
          rw [←Real.rpow_natCast d 2,←Real.rpow_add hd₁]
          congr 1
          dsimp [z]
          push_cast
          ring
        exact E₀.le.trans H
      have G := mul_le_mul (mul_le_mul_of_nonneg_right hε hη') powL
        (Real.rpow_nonneg hd _) (mul_nonneg hE₀.le hη')
      have E₀ : E*(1-η^2)*(4^z*d^2)=(E*4^z)*(1-η^2)*d^2 := by ring
      rw [E₀] at G
      exact H.trans (G.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hη') (sq_nonneg d)))
  have hSquare : D^2*u^(2/z)≤d^2 := by
    have H := pow_le_pow_left₀ (mul_nonneg hD₀.le (Real.rpow_nonneg hu.le _)) hD 2
    rw [mul_pow,←Real.rpow_natCast (u^(1/z)) 2,←Real.rpow_mul hu.le,
      show (1/z)*((2:ℕ):ℝ)=2/z by push_cast; ring] at H
    exact H
  have ZZ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNum hη')
    (Real.rpow_nonneg hu.le (2/z))
  have YY := mul_le_mul_of_nonneg_left hSquare (mul_nonneg (sub_nonneg.mpr hRate) hη')
  change M*(1-η^2)*u^(2/z)≤_
  nlinarith only [hHigh,hLow,ZZ,YY]


end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold

set_option autoImplicit false

theorem edge_moment_scale (q c x : ℝ) : moment q (c*x)=moment q c*moment q x := by
  unfold moment
  rw [abs_mul,Real.mul_rpow (abs_nonneg c) (abs_nonneg x)]

theorem edge_moment_neg (q x : ℝ) : moment q (-x)=moment q x := by
  simp only [moment,abs_neg]

theorem edgeScore_scale (q e σ η c a t d s : ℝ) :
    edgeScore q e σ η (c*a) (c*t) (c*d) (c*s)=moment q c*edgeScore q e σ η a t d s := by
  unfold edgeScore
  rw [←mul_sub,←mul_add,←mul_sub,←mul_add,←mul_add,←mul_add]
  simp only [edge_moment_scale]
  ring

theorem edgeBudgetValue_scale (q e σ η c a t d : ℝ) :
    edgeBudgetValue q e σ η (c*a) (c*t) (c*d)=moment q c*edgeBudgetValue q e σ η a t d := by
  unfold edgeBudgetValue
  rw [←mul_add,←mul_sub]
  simp only [edge_moment_scale]
  ring

theorem pairAverage_scale (q c t d : ℝ) :
    pairAverage q (c*t) (c*d)=moment q c*pairAverage q t d := by
  unfold pairAverage
  rw [←mul_add,←mul_sub]
  simp only [edge_moment_scale]
  ring

noncomputable def edgeCorrectedBudget (q e σ η γ a t d : ℝ) : ℝ :=
  edgeBudgetValue q e σ η a t d+γ*(pairAverage q t d-moment q a)

theorem edgeCorrectedBudget_scale (q e σ η γ c a t d : ℝ) :
    edgeCorrectedBudget q e σ η γ (c*a) (c*t) (c*d)=moment q c*edgeCorrectedBudget q e σ η γ a t d := by
  simp only [edgeCorrectedBudget,edgeBudgetValue_scale,pairAverage_scale,edge_moment_scale]
  ring

theorem edgeScore_flip_tail (q e σ η a t d s : ℝ) :
    edgeScore q e σ (-η) a t (-d) s=edgeScore q e σ η a t d s := by
  have E₀ : a- -d+s=a+d+s := by ring
  have E₁ : a+ -d+s=a-d+s := by ring
  have H : edgeMix (-η)=1-edgeMix η := by unfold edgeMix; ring
  simp only [edgeScore,E₀,E₁,H,sub_sub_cancel]
  ring

theorem edgeCorrectedBudget_flip_tail (q e σ η γ a t d : ℝ) :
    edgeCorrectedBudget q e σ (-η) γ a t (-d)=edgeCorrectedBudget q e σ η γ a t d := by
  have E₀ : t+ -d=t-d := by ring
  have E₁ : t- -d=t+d := by ring
  simp only [edgeCorrectedBudget,edgeBudgetValue,pairAverage,E₀,E₁]
  ring

theorem edgeScore_flip_all (q e σ η a t d s : ℝ) :
    edgeScore q e σ η (-a) (-t) (-d) (-s)=edgeScore q e σ η a t d s := by
  have H := edgeScore_scale q e σ η (-1) a t d s
  simpa only [neg_one_mul,moment,abs_neg,abs_one,Real.one_rpow,one_mul] using H

theorem edgeCorrectedBudget_flip_all (q e σ η γ a t d : ℝ) :
    edgeCorrectedBudget q e σ η γ (-a) (-t) (-d)=edgeCorrectedBudget q e σ η γ a t d := by
  have H := edgeCorrectedBudget_scale q e σ η γ (-1) a t d
  simpa only [neg_one_mul,moment,abs_neg,abs_one,Real.one_rpow,one_mul] using H

end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 1500000

private theorem edge_mix_bounds {η : ℝ} (hη : |η|≤1) : 0≤edgeMix η ∧ edgeMix η≤1 := by
  obtain ⟨hm,hM⟩ := abs_le.mp hη
  unfold edgeMix
  constructor <;> linarith

private theorem edge_shift_abs_le {η d : ℝ} (hη : |η|≤1) (hd : 0≤d) : |η*d|≤d := by
  rw [abs_mul,abs_of_nonneg hd]
  exact mul_le_of_le_one_left hd hη

private theorem edge_scale_linear_bound {q E ε d D : ℝ}
    (_hq₂ : q<2) (hE : 0<E) (hε : 0≤ε) (hεE : ε≤E)
    (hD : 0≤D) (hPow : 1≤1/(2-q)) (hd : d≤D*(ε/E)^(1/(2-q))) :
    d≤D*(ε/E) ∧ d≤D := by
  have hu : 0≤ε/E := div_nonneg hε hE.le
  have hu₁ : ε/E≤1 := (div_le_one hE).mpr hεE
  have pow := Real.rpow_le_rpow_of_exponent_ge' hu hu₁ (by norm_num : (0:ℝ)≤1) hPow
  rw [Real.rpow_one] at pow
  have h := hd.trans (mul_le_mul_of_nonneg_left pow hD)
  exact ⟨h,h.trans (mul_le_of_le_one_right hD hu₁)⟩

theorem edge_gradient_large_imbalance {q E ε σ η a t d D U k ξ : ℝ}
    (hq : 1<q) (hq₂ : q<2) (hE : 0<E) (hε : 0≤ε) (hεE : ε≤E)
    (hσ : k≤σ) (hk : 0≤k) (hη : |η|≤1)
    (hw₀ : 0≤1-ε+σ*ε) (hw₁ : 0≤1-ε-σ*ε) (hd₀ : 0≤d)
    (hNorm : t+d=1) (hD₀ : 0≤D) (hD₁ : 2*D<1) (hU : 0≤U)
    (hExponent : 1≤1/(2-q))
    (hd : d≤D*(ε/E)^(1/(2-q))) (ha : |a|≤U*(ε/E)^(1/(2-q)))
    (hNum : ξ≤k*(1-D)^(q-1)-(q-1)*D/(E*(1-2*D)^(2-q))-(U+2*D)^(q-1)) :
    ξ*ε≤|edgeGradient q ε σ η a t d (η*d)| := by
  let z := 2-q
  let r := q-1
  let u := ε/E
  let s := η*d
  let A := (1-ε+σ*ε)/2
  let B := (1-ε-σ*ε)/2
  have hR : 0≤r := sub_nonneg.mpr hq.le
  obtain ⟨hd₁,hd₂⟩ := edge_scale_linear_bound hq₂ hE hε hεE hD₀ hExponent hd
  have ha₁ : |a|≤U := (edge_scale_linear_bound hq₂ hE hε hεE hU hExponent ha).2
  have hs : |s|≤d := edge_shift_abs_le hη hd₀
  have hMid : 0<1-2*D := by linarith only [hD₁]
  have hTa : 0<t-d := by linarith only [hNorm,hd₂,hMid]
  have hn : 0≤1-D := by linarith only [hD₀,hD₁]
  have ht : 1-D≤t := by linarith only [hNorm,hd₂]
  have hwS : A+B≤1 := by dsimp [A,B]; linarith only [hε]
  have LS := largeShift_abs_smooth hq hq₂.le (div_nonneg hw₀ (by norm_num)) (div_nonneg hw₁ (by norm_num))
    hwS hs hTa
  have powL : (t-d)^(q-2)≤(1-2*D)^(q-2) :=
    Real.rpow_le_rpow_of_nonpos hMid (by linarith only [hNorm,hd₂]) (sub_nonpos.mpr hq₂.le)
  have LS' : |largeShift q A B t s|≤ε*(r*D/(E*(1-2*D)^z)) := by
    refine LS.trans ?_
    have H := mul_le_mul (mul_le_mul_of_nonneg_left powL hR) hd₁ hd₀
      (mul_nonneg hR (Real.rpow_nonneg hMid.le _))
    refine H.trans_eq ?_
    rw [show q-2= -z by dsimp [z]; ring,Real.rpow_neg hMid.le]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  obtain ⟨hθ₀,hθ₁⟩ := edge_mix_bounds hη
  have SS := smallPairGradient_abs (a:=a) hq hε hθ₀ hθ₁ hs
  have SS' : |smallPairGradient q ε (edgeMix η) a d s|≤ε*(U+2*D)^r :=
    SS.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (by positivity) (by linarith only [ha₁,hd₂]) hR) hε)
  have hJ : signedMoment q t=t^r := by rw [signedMoment,if_pos (hn.trans ht)]
  have base : k*ε*(1-D)^r≤σ*ε*t^r := by
    exact mul_le_mul (mul_le_mul_of_nonneg_right hσ hε)
      (Real.rpow_le_rpow hn ht hR) (Real.rpow_nonneg hn _) (mul_nonneg (hk.trans hσ) hε)
  have bound :=
    (le_abs_self (largeShift q A B t s+smallPairGradient q ε (edgeMix η) a d s)).trans
      ((abs_add_le _ _).trans (add_le_add LS' SS'))
  have H := mul_le_mul_of_nonneg_right hNum hε
  rw [edgeGradient_split,hJ]
  have G := le_abs_self (-(-(σ*ε*t^r)+largeShift q A B t s+
    smallPairGradient q ε (edgeMix η) a d s))
  rw [abs_neg] at G
  exact (by nlinarith only [base,bound,H] :
    ξ*ε≤ -(-(σ*ε*t^r)+largeShift q A B t s+smallPairGradient q ε (edgeMix η) a d s)).trans G

theorem edge_gradient_small_imbalance {q E ε σ η a t d D T k ξ : ℝ}
    (hq : 1<q) (hq₂ : q<2) (hE : 0<E) (hε : 0≤ε) (hεE : ε≤E)
    (hσ₀ : 0≤σ) (hσ : σ≤k) (hk : 0≤k) (hk₁ : k≤1) (hη : |η|≤1)
    (hw₀ : 0≤1-ε+σ*ε) (hw₁ : 0≤1-ε-σ*ε)
    (ht₀ : 0≤t) (ht₁ : t≤1) (hd₀ : 0≤d) (ha : |a|=1)
    (hD₀ : 0≤D) (hD₁ : 2*D<1) (hT : D<T)
    (hExponent : 1≤1/(2-q)) (hExponent' : 1≤(q-1)/(2-q))
    (hd : d≤D*(ε/E)^(1/(2-q)))
    (hNum₀ : ξ≤1-k*T^(q-1)-D^(q-1)/E-2*(q-1)*D/(1-2*D)^(2-q))
    (hNum₁ : ξ≤1-k-(q-1)*D/(E*(T-D)^(2-q))-2*(q-1)*D/(1-2*D)^(2-q)) :
    ξ*ε≤|edgeGradient q ε σ η a t d (η*d)| := by
  let z := 2-q
  let r := q-1
  let u := ε/E
  let s := η*d
  let A := (1-ε+σ*ε)/2
  let B := (1-ε-σ*ε)/2
  let SS := smallPairGradient q ε (edgeMix η) a d s
  let LS := largeShift q A B t s
  let J := signedMoment q
  let g := edgeGradient q ε σ η a t d s
  have hR : 0≤r := sub_nonneg.mpr hq.le
  have hu : 0≤u := div_nonneg hε hE.le
  have hu₁ : u≤1 := (div_le_one hE).mpr hεE
  obtain ⟨hd₁,hd₂⟩ := edge_scale_linear_bound hq₂ hE hε hεE hD₀ hExponent hd
  have hs : |s|≤d := edge_shift_abs_le hη hd₀
  have hDPos : 0<1-2*D := by linarith only [hD₁]
  have hTPos : 0<T-D := sub_pos.mpr hT
  have hTa : 0 < |a|-2*d := by rw [ha]; linarith only [hd₂,hDPos]
  have hA : 0≤A := div_nonneg hw₀ (by norm_num)
  have hB : 0≤B := div_nonneg hw₁ (by norm_num)
  have hSA : A+B≤1 := by dsimp [A,B]; linarith only [hε]
  have hLA : A≤1/2 := by
    have H := mul_le_of_le_one_left hε (hσ.trans hk₁)
    dsimp [A]
    linarith only [H]
  have hLB : B≤1/2 := by
    have H := mul_nonneg hσ₀ hε
    dsimp [B]
    linarith only [H,hε]
  obtain ⟨hθ₀,hθ₁⟩ := edge_mix_bounds hη
  have sm := smallPairGradient_shift_smooth hq hq₂.le hε hθ₀ hθ₁ hs hTa
  have sm' : |SS-ε*J a|≤ε*(2*r*D/(1-2*D)^z) := by
    have powS : (|a|-2*d)^(q-2)≤(1-2*D)^(q-2) :=
      Real.rpow_le_rpow_of_nonpos hDPos (by rw [ha]; linarith only [hd₂]) (sub_nonpos.mpr hq₂.le)
    refine sm.trans ((mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left powS hR)
      (mul_le_mul_of_nonneg_left hd₂ (by norm_num : (0:ℝ)≤2)) (by positivity)
      (mul_nonneg hR (Real.rpow_nonneg hDPos.le _))) hε).trans_eq ?_)
    rw [show q-2= -z by dsimp [z]; ring,Real.rpow_neg hDPos.le]
    ring
  have Jpos : J t=t^r := by dsimp only [J,r]; rw [signedMoment,if_pos ht₀]
  have Tabs : 0≤σ*ε*t^r := by positivity
  have hCore : ε≤|g|+σ*ε*t^r+|LS|+|SS-ε*J a| := by
    have H : |ε*J a|=ε := by
      rw [abs_mul,abs_of_nonneg hε]
      dsimp only [J]
      rw [abs_signedMoment,ha,Real.one_rpow,mul_one]
    have eq : ε*J a=g+σ*ε*t^r + -LS + -(SS-ε*J a) := by
      have eg : g= -(σ*ε*J t)+LS+SS := edgeGradient_split q ε σ η a t d s
      rw [eg,Jpos]
      ring
    rw [eq] at H
    calc
      ε = |g+σ*ε*t^r + -LS + -(SS-ε*J a)| := H.symm
      _ ≤ |g+σ*ε*t^r + -LS|+|SS-ε*J a| := by
        simpa only [abs_neg] using abs_add_le (g+σ*ε*t^r + -LS) (-(SS-ε*J a))
      _ ≤ |g|+σ*ε*t^r+|LS|+|SS-ε*J a| := by
        have h₀ := abs_add_le g (σ*ε*t^r)
        have h₁ := abs_add_le (g+σ*ε*t^r) (-LS)
        rw [abs_of_nonneg Tabs] at h₀
        rw [abs_neg] at h₁
        linarith only [h₀,h₁]
  rcases le_or_gt t T with ht | ht
  · have base : σ*ε*t^r≤k*ε*T^r :=
      mul_le_mul (mul_le_mul_of_nonneg_right hσ hε) (Real.rpow_le_rpow ht₀ ht hR)
        (Real.rpow_nonneg ht₀ _) (mul_nonneg hk hε)
    have L := largeShift_abs_power hq hq₂.le hA hB hLA hLB (t:=t) (s:=s)
    have H := Real.rpow_le_rpow_of_exponent_ge' hu hu₁ (by norm_num : (0:ℝ)≤1) hExponent'
    rw [Real.rpow_one] at H
    have hLP : |LS|≤ε*(D^r/E) := by
      calc
        _ ≤ |s|^r := L
        _ ≤ d^r := Real.rpow_le_rpow (abs_nonneg _) hs hR
        _ ≤ (D*u^(1/z))^r :=
          Real.rpow_le_rpow hd₀ hd hR
        _ = D^r*u^(r/z) := by
          rw [Real.mul_rpow hD₀ (Real.rpow_nonneg hu _),←Real.rpow_mul hu]
          congr 2
          ring
        _ ≤ D^r*u := mul_le_mul_of_nonneg_left H (Real.rpow_nonneg hD₀ _)
        _ = _ := by dsimp [u]; ring
    have N := mul_le_mul_of_nonneg_right hNum₀ hε
    change ξ*ε≤|g|
    nlinarith only [hCore,base,hLP,sm',N]
  · have base : σ*ε*t^r≤k*ε :=
      (mul_le_mul (mul_le_mul_of_nonneg_right hσ hε)
        (by simpa using Real.rpow_le_rpow ht₀ ht₁ hR) (Real.rpow_nonneg ht₀ _) (mul_nonneg hk hε)).trans_eq
        (by ring)
    have hTd : 0<t-d := by linarith only [ht,hd₂,hTPos]
    have L := largeShift_abs_smooth hq hq₂.le hA hB hSA hs hTd
    have powL : (t-d)^(q-2)≤(T-D)^(q-2) :=
      Real.rpow_le_rpow_of_nonpos hTPos (by linarith only [ht,hd₂]) (sub_nonpos.mpr hq₂.le)
    have hLP : |LS|≤ε*(r*D/(E*(T-D)^z)) := by
      refine L.trans ?_
      have H := mul_le_mul (mul_le_mul_of_nonneg_left powL hR) hd₁ hd₀
        (mul_nonneg hR (Real.rpow_nonneg hTPos.le _))
      refine H.trans_eq ?_
      rw [show q-2= -z by dsimp [z]; ring,Real.rpow_neg hTPos.le]
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    have N := mul_le_mul_of_nonneg_right hNum₁ hε
    change ξ*ε≤|g|
    nlinarith only [hCore,base,hLP,sm',N]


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


end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

private def box_0 : RatInterval := ⟨(4953/3125:ℚ), (396241/250000:ℚ)⟩

private theorem bounded_0 : box_0.Contains criticalQ := RatInterval.contains_of_endpoints (show (⟨(39624/25000:ℚ), (396241/250000:ℚ)⟩ : RatInterval).Contains criticalQ from criticalQ_rational_bounds) (by decide +kernel) (by decide +kernel)

private def box_1 : RatInterval := ⟨(1:ℚ), (1:ℚ)⟩

private theorem bounded_1 : box_1.Contains (((1:ℚ)):ℝ) := RatInterval.point_contains (1:ℚ)

private def box_2 : RatInterval := ⟨(2:ℚ), (2:ℚ)⟩

private theorem bounded_2 : box_2.Contains (((2:ℚ)):ℝ) := RatInterval.point_contains (2:ℚ)

private def box_3 : RatInterval := ⟨(7/100:ℚ), (7/100:ℚ)⟩

private theorem bounded_3 : box_3.Contains (((7/100:ℚ)):ℝ) := RatInterval.point_contains (7/100:ℚ)

private def box_4 : RatInterval := ⟨(1828/3125:ℚ), (146241/250000:ℚ)⟩

private theorem bounded_4 : box_4.Contains (criticalQ - (((1:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_0 bounded_1) (by decide +kernel) (by decide +kernel)

private def box_5 : RatInterval := ⟨(103759/250000:ℚ), (1297/3125:ℚ)⟩

private theorem bounded_5 : box_5.Contains ((((2:ℚ)):ℝ) - criticalQ) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_2 bounded_0) (by decide +kernel) (by decide +kernel)

private def box_6 : RatInterval := ⟨(3386875089749/1250000000000:ℚ), (1693453398523/625000000000:ℚ)⟩

private theorem bounded_6 : box_6.Contains (criticalQ / (criticalQ - (((1:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_0 bounded_4 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_7 : RatInterval := ⟨(4/3:ℚ), (4/3:ℚ)⟩

private theorem bounded_7 : box_7.Contains (((4/3:ℚ)):ℝ) := RatInterval.point_contains (4/3:ℚ)

private def box_8 : RatInterval := ⟨(9054084/9765625:ℚ), (57946680081/62500000000:ℚ)⟩

private theorem bounded_8 : box_8.Contains (criticalQ * (criticalQ - (((1:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_0 bounded_4 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_9 : RatInterval := ⟨(4527042/9765625:ℚ), (57946680081/125000000000:ℚ)⟩

private theorem bounded_9 : box_9.Contains ((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / (((2:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_8 bounded_2 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_10 : RatInterval := ⟨(157/12500:ℚ), (157/12500:ℚ)⟩

private theorem bounded_10 : box_10.Contains (((157/12500:ℚ)):ℝ) := RatInterval.point_contains (157/12500:ℚ)

private def box_11 : RatInterval := ⟨(63/1250:ℚ), (63/1250:ℚ)⟩

private theorem bounded_11 : box_11.Contains (((63/1250:ℚ)):ℝ) := RatInterval.point_contains (63/1250:ℚ)

private def box_12 : RatInterval := ⟨(29/50:ℚ), (29/50:ℚ)⟩

private theorem bounded_12 : box_12.Contains (((29/50:ℚ)):ℝ) := RatInterval.point_contains (29/50:ℚ)

private def box_13 : RatInterval := ⟨(29/5000000:ℚ), (29/5000000:ℚ)⟩

private theorem bounded_13 : box_13.Contains (((29/5000000:ℚ)):ℝ) := RatInterval.point_contains (29/5000000:ℚ)

private def box_14 : RatInterval := ⟨(3/500000:ℚ), (3/500000:ℚ)⟩

private theorem bounded_14 : box_14.Contains (((3/500000:ℚ)):ℝ) := RatInterval.point_contains (3/500000:ℚ)

private def box_15 : RatInterval := ⟨(17095069098269/10000000000000:ℚ), (2136898249453/1250000000000:ℚ)⟩

private theorem bounded_15 : box_15.Contains ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_1 bounded_4 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_16 : RatInterval := ⟨(56017/32768:ℚ), (28009/16384:ℚ)⟩

private theorem bounded_16 : box_16.Contains ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ))) := RatInterval.contains_of_endpoints bounded_15 (by decide +kernel) (by decide +kernel)

private def lower_17 : PowerIntervalCertificate := ⟨⟨(16352462684463/10000000000000:ℚ), (3270521249851/2000000000000:ℚ)⟩, ⟨4, 3, 0⟩, ⟨16352462684463, 10000000000000, 0⟩, ⟨3270521249851, 2000000000000, 0⟩⟩
private def upper_17 : PowerIntervalCertificate := ⟨⟨(16352462684463/10000000000000:ℚ), (3270521249851/2000000000000:ℚ)⟩, ⟨4, 3, 0⟩, ⟨16352462684463, 10000000000000, 0⟩, ⟨3270521249851, 2000000000000, 0⟩⟩

private def box_17 : RatInterval := ⟨(16352462684463/10000000000000:ℚ), (3270521249851/2000000000000:ℚ)⟩

private theorem bounded_17 : box_17.Contains ((((4/3:ℚ)):ℝ) ^ ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ)))) := RatInterval.contains_rpow_of_certificates (left:=lower_17) (right:=upper_17) bounded_7 bounded_16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def box_18 : RatInterval := ⟨(3577166789707/10000000000000:ℚ), (3577222656229/10000000000000:ℚ)⟩

private theorem bounded_18 : box_18.Contains ((criticalQ - (((1:ℚ)):ℝ)) / ((((4/3:ℚ)):ℝ) ^ ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ))))) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_4 bounded_17 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_19 : RatInterval := ⟨(4953/6250:ℚ), (396241/500000:ℚ)⟩

private theorem bounded_19 : box_19.Contains (criticalQ / (((2:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_0 bounded_2 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_20 : RatInterval := ⟨(103759/500000:ℚ), (1297/6250:ℚ)⟩

private theorem bounded_20 : box_20.Contains ((((1:ℚ)):ℝ) - (criticalQ / (((2:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_1 bounded_19) (by decide +kernel) (by decide +kernel)

private def box_21 : RatInterval := ⟨(726313/50000000:ℚ), (9079/625000:ℚ)⟩

private theorem bounded_21 : box_21.Contains (((((1:ℚ)):ℝ) - (criticalQ / (((2:ℚ)):ℝ))) * (((7/100:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_20 bounded_3 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_22 : RatInterval := ⟨(34671/312500:ℚ), (2773687/25000000:ℚ)⟩

private theorem bounded_22 : box_22.Contains (criticalQ * (((7/100:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_0 bounded_3 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_23 : RatInterval := ⟨(9054084/9765625:ℚ), (57946680081/62500000000:ℚ)⟩

private theorem bounded_23 : box_23.Contains ((((2:ℚ)):ℝ) * ((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / (((2:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_2 bounded_9 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_24 : RatInterval := ⟨(93/100:ℚ), (93/100:ℚ)⟩

private theorem bounded_24 : box_24.Contains ((((1:ℚ)):ℝ) - (((7/100:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_1 bounded_3) (by decide +kernel) (by decide +kernel)

private def box_25 : RatInterval := ⟨(210507453/244140625:ℚ), (8622465996053/10000000000000:ℚ)⟩

private theorem bounded_25 : box_25.Contains (((((2:ℚ)):ℝ) * ((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / (((2:ℚ)):ℝ))) * ((((1:ℚ)):ℝ) - (((7/100:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_23 bounded_24 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_26 : RatInterval := ⟨(1286722383721/10000000000000:ℚ), (64336883857/500000000000:ℚ)⟩

private theorem bounded_26 : box_26.Contains ((criticalQ * (((7/100:ℚ)):ℝ)) / (((((2:ℚ)):ℝ) * ((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / (((2:ℚ)):ℝ))) * ((((1:ℚ)):ℝ) - (((7/100:ℚ)):ℝ)))) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_22 bounded_25 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_27 : RatInterval := ⟨(38188126445643/10000000000000:ℚ), (19094295434613/5000000000000:ℚ)⟩

private theorem bounded_27 : box_27.Contains (criticalQ / ((((2:ℚ)):ℝ) - criticalQ)) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_0 bounded_5 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_28 : RatInterval := ⟨(250269/65536:ℚ), (250273/65536:ℚ)⟩

private theorem bounded_28 : box_28.Contains (criticalQ / ((((2:ℚ)):ℝ) - criticalQ)) := RatInterval.contains_of_endpoints bounded_27 (by decide +kernel) (by decide +kernel)

private def lower_29 : PowerIntervalCertificate := ⟨⟨(3974154447/10000000000000:ℚ), (1987325927/5000000000000:ℚ)⟩, ⟨1286722383721, 1250000000000, -3⟩, ⟨3974154447, 2441406250, -12⟩, ⟨1987325927, 1220703125, -12⟩⟩
private def upper_29 : PowerIntervalCertificate := ⟨⟨(1987167417/5000000000000:ℚ), (3974832261/10000000000000:ℚ)⟩, ⟨64336883857, 62500000000, -3⟩, ⟨1987167417, 1220703125, -12⟩, ⟨3974832261, 2441406250, -12⟩⟩

private def box_29 : RatInterval := ⟨(3974154447/10000000000000:ℚ), (3974832261/10000000000000:ℚ)⟩

private theorem bounded_29 : box_29.Contains (((criticalQ * (((7/100:ℚ)):ℝ)) / (((((2:ℚ)):ℝ) * ((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / (((2:ℚ)):ℝ))) * ((((1:ℚ)):ℝ) - (((7/100:ℚ)):ℝ)))) ^ (criticalQ / ((((2:ℚ)):ℝ) - criticalQ))) := RatInterval.contains_rpow_of_certificates (left:=lower_29) (right:=upper_29) bounded_26 bounded_28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def box_30 : RatInterval := ⟨(36081/6250000000:ℚ), (14435001/2500000000000:ℚ)⟩

private theorem bounded_30 : box_30.Contains ((((((1:ℚ)):ℝ) - (criticalQ / (((2:ℚ)):ℝ))) * (((7/100:ℚ)):ℝ)) * (((criticalQ * (((7/100:ℚ)):ℝ)) / (((((2:ℚ)):ℝ) * ((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / (((2:ℚ)):ℝ))) * ((((1:ℚ)):ℝ) - (((7/100:ℚ)):ℝ)))) ^ (criticalQ / ((((2:ℚ)):ℝ) - criticalQ)))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_21 bounded_29 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_31 : RatInterval := ⟨(12343/12500:ℚ), (12343/12500:ℚ)⟩

private theorem bounded_31 : box_31.Contains ((((1:ℚ)):ℝ) - (((157/12500:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_1 bounded_10) (by decide +kernel) (by decide +kernel)

private def lower_32 : PowerIntervalCertificate := ⟨⟨(1985267176091/2000000000000:ℚ), (2481584095579/2500000000000:ℚ)⟩, ⟨12343, 6250, -1⟩, ⟨1985267176091, 1000000000000, -1⟩, ⟨2481584095579, 1250000000000, -1⟩⟩
private def upper_32 : PowerIntervalCertificate := ⟨⟨(1985267176091/2000000000000:ℚ), (2481584095579/2500000000000:ℚ)⟩, ⟨12343, 6250, -1⟩, ⟨1985267176091, 1000000000000, -1⟩, ⟨2481584095579, 1250000000000, -1⟩⟩

private def box_32 : RatInterval := ⟨(1985267176091/2000000000000:ℚ), (2481584095579/2500000000000:ℚ)⟩

private theorem bounded_32 : box_32.Contains (((((1:ℚ)):ℝ) - (((157/12500:ℚ)):ℝ)) ^ (criticalQ - (((1:ℚ)):ℝ))) := RatInterval.contains_rpow_of_certificates (left:=lower_32) (right:=upper_32) bounded_31 bounded_4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def box_33 : RatInterval := ⟨(5757274810663/10000000000000:ℚ), (359829693859/625000000000:ℚ)⟩

private theorem bounded_33 : box_33.Contains ((((29/50:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - (((157/12500:ℚ)):ℝ)) ^ (criticalQ - (((1:ℚ)):ℝ)))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_12 bounded_32 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_34 : RatInterval := ⟨(71749/9765625:ℚ), (22959837/3125000000:ℚ)⟩

private theorem bounded_34 : box_34.Contains ((criticalQ - (((1:ℚ)):ℝ)) * (((157/12500:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_4 bounded_10 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_35 : RatInterval := ⟨(157/6250:ℚ), (157/6250:ℚ)⟩

private theorem bounded_35 : box_35.Contains ((((2:ℚ)):ℝ) * (((157/12500:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_2 bounded_10 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_36 : RatInterval := ⟨(6093/6250:ℚ), (6093/6250:ℚ)⟩

private theorem bounded_36 : box_36.Contains ((((1:ℚ)):ℝ) - ((((2:ℚ)):ℝ) * (((157/12500:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_1 bounded_35) (by decide +kernel) (by decide +kernel)

private def lower_37 : PowerIntervalCertificate := ⟨⟨(4947482812037/5000000000000:ℚ), (618435414439/625000000000:ℚ)⟩, ⟨6093, 3125, -1⟩, ⟨4947482812037, 2500000000000, -1⟩, ⟨618435414439, 312500000000, -1⟩⟩
private def upper_37 : PowerIntervalCertificate := ⟨⟨(4947482812037/5000000000000:ℚ), (618435414439/625000000000:ℚ)⟩, ⟨6093, 3125, -1⟩, ⟨4947482812037, 2500000000000, -1⟩, ⟨618435414439, 312500000000, -1⟩⟩

private def box_37 : RatInterval := ⟨(4947482812037/5000000000000:ℚ), (618435414439/625000000000:ℚ)⟩

private theorem bounded_37 : box_37.Contains (((((1:ℚ)):ℝ) - ((((2:ℚ)):ℝ) * (((157/12500:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ)) := RatInterval.contains_rpow_of_certificates (left:=lower_37) (right:=upper_37) bounded_36 bounded_5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def box_38 : RatInterval := ⟨(138529518737/2000000000000:ℚ), (173161916043/2500000000000:ℚ)⟩

private theorem bounded_38 : box_38.Contains ((((7/100:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - ((((2:ℚ)):ℝ) * (((157/12500:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_3 bounded_37 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_39 : RatInterval := ⟨(106072653963/1000000000000:ℚ), (1060733900903/10000000000000:ℚ)⟩

private theorem bounded_39 : box_39.Contains (((criticalQ - (((1:ℚ)):ℝ)) * (((157/12500:ℚ)):ℝ)) / ((((7/100:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - ((((2:ℚ)):ℝ) * (((157/12500:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ)))) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_34 bounded_38 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_40 : RatInterval := ⟨(14676690343/31250000000:ℚ), (2348274281057/5000000000000:ℚ)⟩

private theorem bounded_40 : box_40.Contains (((((29/50:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - (((157/12500:ℚ)):ℝ)) ^ (criticalQ - (((1:ℚ)):ℝ)))) - (((criticalQ - (((1:ℚ)):ℝ)) * (((157/12500:ℚ)):ℝ)) / ((((7/100:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - ((((2:ℚ)):ℝ) * (((157/12500:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ))))) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_33 bounded_39) (by decide +kernel) (by decide +kernel)

private def box_41 : RatInterval := ⟨(157/6250:ℚ), (157/6250:ℚ)⟩

private theorem bounded_41 : box_41.Contains ((((2:ℚ)):ℝ) * (((157/12500:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_2 bounded_10 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_42 : RatInterval := ⟨(236/3125:ℚ), (236/3125:ℚ)⟩

private theorem bounded_42 : box_42.Contains ((((63/1250:ℚ)):ℝ) + ((((2:ℚ)):ℝ) * (((157/12500:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_add bounded_11 bounded_41) (by decide +kernel) (by decide +kernel)

private def lower_43 : PowerIntervalCertificate := ⟨⟨(1103256902191/5000000000000:ℚ), (2206536605361/10000000000000:ℚ)⟩, ⟨3776, 3125, -4⟩, ⟨1103256902191, 625000000000, -3⟩, ⟨2206536605361, 1250000000000, -3⟩⟩
private def upper_43 : PowerIntervalCertificate := ⟨⟨(1103256902191/5000000000000:ℚ), (2206536605361/10000000000000:ℚ)⟩, ⟨3776, 3125, -4⟩, ⟨1103256902191, 625000000000, -3⟩, ⟨2206536605361, 1250000000000, -3⟩⟩

private def box_43 : RatInterval := ⟨(1103256902191/5000000000000:ℚ), (2206536605361/10000000000000:ℚ)⟩

private theorem bounded_43 : box_43.Contains (((((63/1250:ℚ)):ℝ) + ((((2:ℚ)):ℝ) * (((157/12500:ℚ)):ℝ))) ^ (criticalQ - (((1:ℚ)):ℝ))) := RatInterval.contains_rpow_of_certificates (left:=lower_43) (right:=upper_43) bounded_42 bounded_4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def box_44 : RatInterval := ⟨(2490004304399/10000000000000:ℚ), (622508689433/2500000000000:ℚ)⟩

private theorem bounded_44 : box_44.Contains ((((((29/50:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - (((157/12500:ℚ)):ℝ)) ^ (criticalQ - (((1:ℚ)):ℝ)))) - (((criticalQ - (((1:ℚ)):ℝ)) * (((157/12500:ℚ)):ℝ)) / ((((7/100:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - ((((2:ℚ)):ℝ) * (((157/12500:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ))))) - (((((63/1250:ℚ)):ℝ) + ((((2:ℚ)):ℝ) * (((157/12500:ℚ)):ℝ))) ^ (criticalQ - (((1:ℚ)):ℝ)))) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_40 bounded_43) (by decide +kernel) (by decide +kernel)

private def box_45 : RatInterval := ⟨(127/25000:ℚ), (127/25000:ℚ)⟩

private theorem bounded_45 : box_45.Contains (((127/25000:ℚ)):ℝ) := RatInterval.point_contains (127/25000:ℚ)

private def box_46 : RatInterval := ⟨(89/2000:ℚ), (89/2000:ℚ)⟩

private theorem bounded_46 : box_46.Contains (((89/2000:ℚ)):ℝ) := RatInterval.point_contains (89/2000:ℚ)

private def box_47 : RatInterval := ⟨(93/100:ℚ), (93/100:ℚ)⟩

private theorem bounded_47 : box_47.Contains ((((1:ℚ)):ℝ) - (((7/100:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_1 bounded_3) (by decide +kernel) (by decide +kernel)

private def box_48 : RatInterval := ⟨(210507453/488281250:ℚ), (4311232998027/10000000000000:ℚ)⟩

private theorem bounded_48 : box_48.Contains (((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / (((2:ℚ)):ℝ)) * ((((1:ℚ)):ℝ) - (((7/100:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_9 bounded_47 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_49 : RatInterval := ⟨(2618583135011/10000000000000:ℚ), (130930749041/500000000000:ℚ)⟩

private theorem bounded_49 : box_49.Contains (((((2:ℚ)):ℝ) - criticalQ) / criticalQ) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_5 bounded_0 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_50 : RatInterval := ⟨(17161/65536:ℚ), (8581/32768:ℚ)⟩

private theorem bounded_50 : box_50.Contains (((((2:ℚ)):ℝ) - criticalQ) / criticalQ) := RatInterval.contains_of_endpoints bounded_49 (by decide +kernel) (by decide +kernel)

private def lower_51 : PowerIntervalCertificate := ⟨⟨(11990202955203/10000000000000:ℚ), (11990329771297/10000000000000:ℚ)⟩, ⟨1, 1, 1⟩, ⟨11990202955203, 10000000000000, 0⟩, ⟨11990329771297, 10000000000000, 0⟩⟩
private def upper_51 : PowerIntervalCertificate := ⟨⟨(11990202955203/10000000000000:ℚ), (11990329771297/10000000000000:ℚ)⟩, ⟨1, 1, 1⟩, ⟨11990202955203, 10000000000000, 0⟩, ⟨11990329771297, 10000000000000, 0⟩⟩

private def box_51 : RatInterval := ⟨(11990202955203/10000000000000:ℚ), (11990329771297/10000000000000:ℚ)⟩

private theorem bounded_51 : box_51.Contains ((((2:ℚ)):ℝ) ^ (((((2:ℚ)):ℝ) - criticalQ) / criticalQ)) := RatInterval.contains_rpow_of_certificates (left:=lower_51) (right:=upper_51) bounded_2 bounded_50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def box_52 : RatInterval := ⟨(359555802023/1000000000000:ℚ), (3595629710469/10000000000000:ℚ)⟩

private theorem bounded_52 : box_52.Contains ((((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / (((2:ℚ)):ℝ)) * ((((1:ℚ)):ℝ) - (((7/100:ℚ)):ℝ))) / ((((2:ℚ)):ℝ) ^ (((((2:ℚ)):ℝ) - criticalQ) / criticalQ))) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_48 bounded_51 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_53 : RatInterval := ⟨(15844647/488281250:ℚ), (162250704227/5000000000000:ℚ)⟩

private theorem bounded_53 : box_53.Contains (((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / (((2:ℚ)):ℝ)) * (((7/100:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_9 bounded_3 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def lower_54 : PowerIntervalCertificate := ⟨⟨(666665973853/500000000000:ℚ), (6666678222463/5000000000000:ℚ)⟩, ⟨1, 1, 1⟩, ⟨666665973853, 500000000000, 0⟩, ⟨6666678222463, 5000000000000, 0⟩⟩
private def upper_54 : PowerIntervalCertificate := ⟨⟨(666665973853/500000000000:ℚ), (6666678222463/5000000000000:ℚ)⟩, ⟨1, 1, 1⟩, ⟨666665973853, 500000000000, 0⟩, ⟨6666678222463, 5000000000000, 0⟩⟩

private def box_54 : RatInterval := ⟨(666665973853/500000000000:ℚ), (6666678222463/5000000000000:ℚ)⟩

private theorem bounded_54 : box_54.Contains ((((2:ℚ)):ℝ) ^ ((((2:ℚ)):ℝ) - criticalQ)) := RatInterval.contains_rpow_of_certificates (left:=lower_54) (right:=upper_54) bounded_2 bounded_5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def box_55 : RatInterval := ⟨(216332022223/5000000000000:ℚ), (21633464729/500000000000:ℚ)⟩

private theorem bounded_55 : box_55.Contains ((((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / (((2:ℚ)):ℝ)) * (((7/100:ℚ)):ℝ)) * ((((2:ℚ)):ℝ) ^ ((((2:ℚ)):ℝ) - criticalQ))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_53 bounded_54 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_56 : RatInterval := ⟨(4:ℚ), (4:ℚ)⟩

private theorem bounded_56 : box_56.Contains (((4:ℚ)):ℝ) := RatInterval.point_contains (4:ℚ)

private def lower_57 : PowerIntervalCertificate := ⟨⟨(8888870413869/5000000000000:ℚ), (8888919704371/5000000000000:ℚ)⟩, ⟨1, 1, 2⟩, ⟨8888870413869, 5000000000000, 0⟩, ⟨8888919704371, 5000000000000, 0⟩⟩
private def upper_57 : PowerIntervalCertificate := ⟨⟨(8888870413869/5000000000000:ℚ), (8888919704371/5000000000000:ℚ)⟩, ⟨1, 1, 2⟩, ⟨8888870413869, 5000000000000, 0⟩, ⟨8888919704371, 5000000000000, 0⟩⟩

private def box_57 : RatInterval := ⟨(8888870413869/5000000000000:ℚ), (8888919704371/5000000000000:ℚ)⟩

private theorem bounded_57 : box_57.Contains ((((4:ℚ)):ℝ) ^ ((((2:ℚ)):ℝ) - criticalQ)) := RatInterval.contains_rpow_of_certificates (left:=lower_57) (right:=upper_57) bounded_56 bounded_5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def box_58 : RatInterval := ⟨(1244441857941/10000000000000:ℚ), (311112189653/2500000000000:ℚ)⟩

private theorem bounded_58 : box_58.Contains ((((7/100:ℚ)):ℝ) * ((((4:ℚ)):ℝ) ^ ((((2:ℚ)):ℝ) - criticalQ))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_3 bounded_57 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_59 : RatInterval := ⟨(1244441857941/10000000000000:ℚ), (311112189653/2500000000000:ℚ)⟩

private theorem bounded_59 : box_59.Contains (max ((((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / (((2:ℚ)):ℝ)) * (((7/100:ℚ)):ℝ)) * ((((2:ℚ)):ℝ) ^ ((((2:ℚ)):ℝ) - criticalQ))) ((((7/100:ℚ)):ℝ) * ((((4:ℚ)):ℝ) ^ ((((2:ℚ)):ℝ) - criticalQ)))) := RatInterval.contains_of_endpoints (RatInterval.contains_maximum bounded_55 bounded_58) (by decide +kernel) (by decide +kernel)

private def box_60 : RatInterval := ⟨(3656/3125:ℚ), (146241/125000:ℚ)⟩

private theorem bounded_60 : box_60.Contains ((((2:ℚ)):ℝ) * (criticalQ - (((1:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_2 bounded_4 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_61 : RatInterval := ⟨(58039/9765625:ℚ), (18572607/3125000000:ℚ)⟩

private theorem bounded_61 : box_61.Contains (((((2:ℚ)):ℝ) * (criticalQ - (((1:ℚ)):ℝ))) * (((127/25000:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_60 bounded_45 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_62 : RatInterval := ⟨(127/12500:ℚ), (127/12500:ℚ)⟩

private theorem bounded_62 : box_62.Contains ((((2:ℚ)):ℝ) * (((127/25000:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_2 bounded_45 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_63 : RatInterval := ⟨(12373/12500:ℚ), (12373/12500:ℚ)⟩

private theorem bounded_63 : box_63.Contains ((((1:ℚ)):ℝ) - ((((2:ℚ)):ℝ) * (((127/25000:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_1 bounded_62) (by decide +kernel) (by decide +kernel)

private def lower_64 : PowerIntervalCertificate := ⟨⟨(4978852976227/5000000000000:ℚ), (1244713294901/1250000000000:ℚ)⟩, ⟨12373, 6250, -1⟩, ⟨4978852976227, 2500000000000, -1⟩, ⟨1244713294901, 625000000000, -1⟩⟩
private def upper_64 : PowerIntervalCertificate := ⟨⟨(4978852976227/5000000000000:ℚ), (1244713294901/1250000000000:ℚ)⟩, ⟨12373, 6250, -1⟩, ⟨4978852976227, 2500000000000, -1⟩, ⟨1244713294901, 625000000000, -1⟩⟩

private def box_64 : RatInterval := ⟨(4978852976227/5000000000000:ℚ), (1244713294901/1250000000000:ℚ)⟩

private theorem bounded_64 : box_64.Contains (((((1:ℚ)):ℝ) - ((((2:ℚ)):ℝ) * (((127/25000:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ)) := RatInterval.contains_rpow_of_certificates (left:=lower_64) (right:=upper_64) bounded_63 bounded_5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def box_65 : RatInterval := ⟨(596843629/100000000000:ℚ), (11936954693/2000000000000:ℚ)⟩

private theorem bounded_65 : box_65.Contains ((((((2:ℚ)):ℝ) * (criticalQ - (((1:ℚ)):ℝ))) * (((127/25000:ℚ)):ℝ)) / (((((1:ℚ)):ℝ) - ((((2:ℚ)):ℝ) * (((127/25000:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ))) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_61 bounded_64 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def lower_66 : PowerIntervalCertificate := ⟨⟨(1619344555549/10000000000000:ℚ), (809682357501/5000000000000:ℚ)⟩, ⟨178, 125, -5⟩, ⟨1619344555549, 1250000000000, -3⟩, ⟨809682357501, 625000000000, -3⟩⟩
private def upper_66 : PowerIntervalCertificate := ⟨⟨(1619344555549/10000000000000:ℚ), (809682357501/5000000000000:ℚ)⟩, ⟨178, 125, -5⟩, ⟨1619344555549, 1250000000000, -3⟩, ⟨809682357501, 625000000000, -3⟩⟩

private def box_66 : RatInterval := ⟨(1619344555549/10000000000000:ℚ), (809682357501/5000000000000:ℚ)⟩

private theorem bounded_66 : box_66.Contains ((((89/2000:ℚ)):ℝ) ^ (criticalQ - (((1:ℚ)):ℝ))) := RatInterval.contains_rpow_of_certificates (left:=lower_66) (right:=upper_66) bounded_46 bounded_4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def box_67 : RatInterval := ⟨(469609921109/5000000000000:ℚ), (469615767351/5000000000000:ℚ)⟩

private theorem bounded_67 : box_67.Contains ((((29/50:ℚ)):ℝ) * ((((89/2000:ℚ)):ℝ) ^ (criticalQ - (((1:ℚ)):ℝ)))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_12 bounded_66 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_68 : RatInterval := ⟨(4530384232649/5000000000000:ℚ), (4530390078891/5000000000000:ℚ)⟩

private theorem bounded_68 : box_68.Contains ((((1:ℚ)):ℝ) - ((((29/50:ℚ)):ℝ) * ((((89/2000:ℚ)):ℝ) ^ (criticalQ - (((1:ℚ)):ℝ))))) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_1 bounded_67) (by decide +kernel) (by decide +kernel)

private def lower_69 : PowerIntervalCertificate := ⟨⟨(455001533731/10000000000000:ℚ), (113752786979/2500000000000:ℚ)⟩, ⟨4064, 3125, -8⟩, ⟨455001533731, 312500000000, -5⟩, ⟨113752786979, 78125000000, -5⟩⟩
private def upper_69 : PowerIntervalCertificate := ⟨⟨(455001533731/10000000000000:ℚ), (113752786979/2500000000000:ℚ)⟩, ⟨4064, 3125, -8⟩, ⟨455001533731, 312500000000, -5⟩, ⟨113752786979, 78125000000, -5⟩⟩

private def box_69 : RatInterval := ⟨(455001533731/10000000000000:ℚ), (113752786979/2500000000000:ℚ)⟩

private theorem bounded_69 : box_69.Contains ((((127/25000:ℚ)):ℝ) ^ (criticalQ - (((1:ℚ)):ℝ))) := RatInterval.contains_rpow_of_certificates (left:=lower_69) (right:=upper_69) bounded_45 bounded_4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def box_70 : RatInterval := ⟨(3250010955221/5000000000000:ℚ), (6500159255943/10000000000000:ℚ)⟩

private theorem bounded_70 : box_70.Contains (((((127/25000:ℚ)):ℝ) ^ (criticalQ - (((1:ℚ)):ℝ))) / (((7/100:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_69 bounded_3 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_71 : RatInterval := ⟨(512121841871/2000000000000:ℚ), (128037912367/500000000000:ℚ)⟩

private theorem bounded_71 : box_71.Contains (((((1:ℚ)):ℝ) - ((((29/50:ℚ)):ℝ) * ((((89/2000:ℚ)):ℝ) ^ (criticalQ - (((1:ℚ)):ℝ))))) - (((((127/25000:ℚ)):ℝ) ^ (criticalQ - (((1:ℚ)):ℝ))) / (((7/100:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_68 bounded_70) (by decide +kernel) (by decide +kernel)

private def box_72 : RatInterval := ⟨(250092443589/1000000000000:ℚ), (62526847111/250000000000:ℚ)⟩

private theorem bounded_72 : box_72.Contains ((((((1:ℚ)):ℝ) - ((((29/50:ℚ)):ℝ) * ((((89/2000:ℚ)):ℝ) ^ (criticalQ - (((1:ℚ)):ℝ))))) - (((((127/25000:ℚ)):ℝ) ^ (criticalQ - (((1:ℚ)):ℝ))) / (((7/100:ℚ)):ℝ))) - ((((((2:ℚ)):ℝ) * (criticalQ - (((1:ℚ)):ℝ))) * (((127/25000:ℚ)):ℝ)) / (((((1:ℚ)):ℝ) - ((((2:ℚ)):ℝ) * (((127/25000:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ)))) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_71 bounded_65) (by decide +kernel) (by decide +kernel)

private def box_73 : RatInterval := ⟨(21/50:ℚ), (21/50:ℚ)⟩

private theorem bounded_73 : box_73.Contains ((((1:ℚ)):ℝ) - (((29/50:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_1 bounded_12) (by decide +kernel) (by decide +kernel)

private def box_74 : RatInterval := ⟨(58039/19531250:ℚ), (18572607/6250000000:ℚ)⟩

private theorem bounded_74 : box_74.Contains ((criticalQ - (((1:ℚ)):ℝ)) * (((127/25000:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_4 bounded_45 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_75 : RatInterval := ⟨(1971/50000:ℚ), (1971/50000:ℚ)⟩

private theorem bounded_75 : box_75.Contains ((((89/2000:ℚ)):ℝ) - (((127/25000:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_46 bounded_45) (by decide +kernel) (by decide +kernel)

private def lower_76 : PowerIntervalCertificate := ⟨⟨(653290337221/2500000000000:ℚ), (1306597573773/5000000000000:ℚ)⟩, ⟨3942, 3125, -5⟩, ⟨653290337221, 625000000000, -2⟩, ⟨1306597573773, 1250000000000, -2⟩⟩
private def upper_76 : PowerIntervalCertificate := ⟨⟨(653290337221/2500000000000:ℚ), (1306597573773/5000000000000:ℚ)⟩, ⟨3942, 3125, -5⟩, ⟨653290337221, 625000000000, -2⟩, ⟨1306597573773, 1250000000000, -2⟩⟩

private def box_76 : RatInterval := ⟨(653290337221/2500000000000:ℚ), (1306597573773/5000000000000:ℚ)⟩

private theorem bounded_76 : box_76.Contains (((((89/2000:ℚ)):ℝ) - (((127/25000:ℚ)):ℝ)) ^ ((((2:ℚ)):ℝ) - criticalQ)) := RatInterval.contains_rpow_of_certificates (left:=lower_76) (right:=upper_76) bounded_75 bounded_5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def box_77 : RatInterval := ⟨(182921294421/10000000000000:ℚ), (182923660329/10000000000000:ℚ)⟩

private theorem bounded_77 : box_77.Contains ((((7/100:ℚ)):ℝ) * (((((89/2000:ℚ)):ℝ) - (((127/25000:ℚ)):ℝ)) ^ ((((2:ℚ)):ℝ) - criticalQ))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_3 bounded_76 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_78 : RatInterval := ⟨(1624501059433/10000000000000:ℚ), (1624533179369/10000000000000:ℚ)⟩

private theorem bounded_78 : box_78.Contains (((criticalQ - (((1:ℚ)):ℝ)) * (((127/25000:ℚ)):ℝ)) / ((((7/100:ℚ)):ℝ) * (((((89/2000:ℚ)):ℝ) - (((127/25000:ℚ)):ℝ)) ^ ((((2:ℚ)):ℝ) - criticalQ)))) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_74 bounded_77 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_79 : RatInterval := ⟨(2575466820631/10000000000000:ℚ), (2575498940567/10000000000000:ℚ)⟩

private theorem bounded_79 : box_79.Contains (((((1:ℚ)):ℝ) - (((29/50:ℚ)):ℝ)) - (((criticalQ - (((1:ℚ)):ℝ)) * (((127/25000:ℚ)):ℝ)) / ((((7/100:ℚ)):ℝ) * (((((89/2000:ℚ)):ℝ) - (((127/25000:ℚ)):ℝ)) ^ ((((2:ℚ)):ℝ) - criticalQ))))) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_73 bounded_78) (by decide +kernel) (by decide +kernel)

private def box_80 : RatInterval := ⟨(1257891023583/5000000000000:ℚ), (2515814577667/10000000000000:ℚ)⟩

private theorem bounded_80 : box_80.Contains ((((((1:ℚ)):ℝ) - (((29/50:ℚ)):ℝ)) - (((criticalQ - (((1:ℚ)):ℝ)) * (((127/25000:ℚ)):ℝ)) / ((((7/100:ℚ)):ℝ) * (((((89/2000:ℚ)):ℝ) - (((127/25000:ℚ)):ℝ)) ^ ((((2:ℚ)):ℝ) - criticalQ))))) - ((((((2:ℚ)):ℝ) * (criticalQ - (((1:ℚ)):ℝ))) * (((127/25000:ℚ)):ℝ)) / (((((1:ℚ)):ℝ) - ((((2:ℚ)):ℝ) * (((127/25000:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ)))) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_79 bounded_65) (by decide +kernel) (by decide +kernel)

private def box_81 : RatInterval := ⟨(247/1000:ℚ), (247/1000:ℚ)⟩

private theorem bounded_81 : box_81.Contains (((247/1000:ℚ)):ℝ) := RatInterval.point_contains (247/1000:ℚ)

private def box_82 : RatInterval := ⟨(24094063222821/10000000000000:ℚ), (24094295434613/10000000000000:ℚ)⟩

private theorem bounded_82 : box_82.Contains ((((1:ℚ)):ℝ) / ((((2:ℚ)):ℝ) - criticalQ)) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_1 bounded_5 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_83 : RatInterval := ⟨(14094063222821/10000000000000:ℚ), (14094295434613/10000000000000:ℚ)⟩

private theorem bounded_83 : box_83.Contains (((((1:ℚ)):ℝ) / ((((2:ℚ)):ℝ) - criticalQ)) - (((1:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_82 bounded_1) (by decide +kernel) (by decide +kernel)

private def box_84 : RatInterval := ⟨(14094063222821/10000000000000:ℚ), (14094295434613/10000000000000:ℚ)⟩

private theorem bounded_84 : box_84.Contains ((criticalQ - (((1:ℚ)):ℝ)) / ((((2:ℚ)):ℝ) - criticalQ)) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_4 bounded_5 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_85 : RatInterval := ⟨(4094063222821/10000000000000:ℚ), (4094295434613/10000000000000:ℚ)⟩

private theorem bounded_85 : box_85.Contains (((criticalQ - (((1:ℚ)):ℝ)) / ((((2:ℚ)):ℝ) - criticalQ)) - (((1:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_84 bounded_1) (by decide +kernel) (by decide +kernel)

private def box_86 : RatInterval := ⟨(48188126445643/10000000000000:ℚ), (24094295434613/5000000000000:ℚ)⟩

private theorem bounded_86 : box_86.Contains ((((2:ℚ)):ℝ) / ((((2:ℚ)):ℝ) - criticalQ)) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_2 bounded_5 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_87 : RatInterval := ⟨(843714882771/400000000000:ℚ), (10546795075617/5000000000000:ℚ)⟩

private theorem bounded_87 : box_87.Contains (((((2:ℚ)):ℝ) / ((((2:ℚ)):ℝ) - criticalQ)) - (criticalQ / (criticalQ - (((1:ℚ)):ℝ)))) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_86 bounded_6) (by decide +kernel) (by decide +kernel)

private def box_88 : RatInterval := ⟨(93/100:ℚ), (93/100:ℚ)⟩

private theorem bounded_88 : box_88.Contains ((((1:ℚ)):ℝ) - (((7/100:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_1 bounded_3) (by decide +kernel) (by decide +kernel)

private def box_89 : RatInterval := ⟨(210507453/488281250:ℚ), (4311232998027/10000000000000:ℚ)⟩

private theorem bounded_89 : box_89.Contains (((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / (((2:ℚ)):ℝ)) * ((((1:ℚ)):ℝ) - (((7/100:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_9 bounded_88 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_90 : RatInterval := ⟨(811832717369/5000000000000:ℚ), (811840317597/5000000000000:ℚ)⟩

private theorem bounded_90 : box_90.Contains ((((7/100:ℚ)):ℝ) / (((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / (((2:ℚ)):ℝ)) * ((((1:ℚ)):ℝ) - (((7/100:ℚ)):ℝ)))) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_3 bounded_89 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_91 : RatInterval := ⟨(24094063222821/10000000000000:ℚ), (24094295434613/10000000000000:ℚ)⟩

private theorem bounded_91 : box_91.Contains ((((1:ℚ)):ℝ) / ((((2:ℚ)):ℝ) - criticalQ)) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_1 bounded_5 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_92 : RatInterval := ⟨(78951/32768:ℚ), (157905/65536:ℚ)⟩

private theorem bounded_92 : box_92.Contains ((((1:ℚ)):ℝ) / ((((2:ℚ)):ℝ) - criticalQ)) := RatInterval.contains_of_endpoints bounded_91 (by decide +kernel) (by decide +kernel)

private def lower_93 : PowerIntervalCertificate := ⟨⟨(15654872327/1250000000000:ℚ), (125249401041/10000000000000:ℚ)⟩, ⟨811832717369, 625000000000, -3⟩, ⟨15654872327, 9765625000, -7⟩, ⟨125249401041, 78125000000, -7⟩⟩
private def upper_93 : PowerIntervalCertificate := ⟨⟨(3913806363/312500000000:ℚ), (62626113111/5000000000000:ℚ)⟩, ⟨811840317597, 625000000000, -3⟩, ⟨3913806363, 2441406250, -7⟩, ⟨62626113111, 39062500000, -7⟩⟩

private def box_93 : RatInterval := ⟨(15654872327/1250000000000:ℚ), (62626113111/5000000000000:ℚ)⟩

private theorem bounded_93 : box_93.Contains (((((7/100:ℚ)):ℝ) / (((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / (((2:ℚ)):ℝ)) * ((((1:ℚ)):ℝ) - (((7/100:ℚ)):ℝ)))) ^ ((((1:ℚ)):ℝ) / ((((2:ℚ)):ℝ) - criticalQ))) := RatInterval.contains_rpow_of_certificates (left:=lower_93) (right:=upper_93) bounded_90 bounded_92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def box_94 : RatInterval := ⟨(173886889/5000000000000:ℚ), (45127673/1250000000000:ℚ)⟩

private theorem bounded_94 : box_94.Contains ((((157/12500:ℚ)):ℝ) - (((((7/100:ℚ)):ℝ) / (((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / (((2:ℚ)):ℝ)) * ((((1:ℚ)):ℝ) - (((7/100:ℚ)):ℝ)))) ^ ((((1:ℚ)):ℝ) / ((((2:ℚ)):ℝ) - criticalQ)))) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_10 bounded_93) (by decide +kernel) (by decide +kernel)

private def box_95 : RatInterval := ⟨(157/3125:ℚ), (157/3125:ℚ)⟩

private theorem bounded_95 : box_95.Contains ((((4:ℚ)):ℝ) * (((157/12500:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_56 bounded_10 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_96 : RatInterval := ⟨(1/6250:ℚ), (1/6250:ℚ)⟩

private theorem bounded_96 : box_96.Contains ((((63/1250:ℚ)):ℝ) - ((((4:ℚ)):ℝ) * (((157/12500:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_11 bounded_95) (by decide +kernel) (by decide +kernel)

private def box_97 : RatInterval := ⟨(157/6250:ℚ), (157/6250:ℚ)⟩

private theorem bounded_97 : box_97.Contains ((((2:ℚ)):ℝ) * (((157/12500:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_2 bounded_10 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_98 : RatInterval := ⟨(79/3125:ℚ), (79/3125:ℚ)⟩

private theorem bounded_98 : box_98.Contains ((((63/1250:ℚ)):ℝ) - ((((2:ℚ)):ℝ) * (((157/12500:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_11 bounded_97) (by decide +kernel) (by decide +kernel)

private def box_99 : RatInterval := ⟨(93/100:ℚ), (93/100:ℚ)⟩

private theorem bounded_99 : box_99.Contains ((((1:ℚ)):ℝ) - (((7/100:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_1 bounded_3) (by decide +kernel) (by decide +kernel)

private def box_100 : RatInterval := ⟨(752688172043/10000000000000:ℚ), (188172043011/2500000000000:ℚ)⟩

private theorem bounded_100 : box_100.Contains ((((7/100:ℚ)):ℝ) / ((((1:ℚ)):ℝ) - (((7/100:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_3 bounded_99 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_101 : RatInterval := ⟨(24094063222821/10000000000000:ℚ), (24094295434613/10000000000000:ℚ)⟩

private theorem bounded_101 : box_101.Contains ((((1:ℚ)):ℝ) / ((((2:ℚ)):ℝ) - criticalQ)) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_1 bounded_5 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_102 : RatInterval := ⟨(78951/32768:ℚ), (157905/65536:ℚ)⟩

private theorem bounded_102 : box_102.Contains ((((1:ℚ)):ℝ) / ((((2:ℚ)):ℝ) - criticalQ)) := RatInterval.contains_of_endpoints bounded_101 (by decide +kernel) (by decide +kernel)

private def lower_103 : PowerIntervalCertificate := ⟨⟨(19645925449/10000000000000:ℚ), (19648251849/10000000000000:ℚ)⟩, ⟨752688172043, 625000000000, -4⟩, ⟨19645925449, 19531250000, -9⟩, ⟨19648251849, 19531250000, -9⟩⟩
private def upper_103 : PowerIntervalCertificate := ⟨⟨(19645925449/10000000000000:ℚ), (19648251849/10000000000000:ℚ)⟩, ⟨188172043011, 156250000000, -4⟩, ⟨19645925449, 19531250000, -9⟩, ⟨19648251849, 19531250000, -9⟩⟩

private def box_103 : RatInterval := ⟨(19645925449/10000000000000:ℚ), (19648251849/10000000000000:ℚ)⟩

private theorem bounded_103 : box_103.Contains (((((7/100:ℚ)):ℝ) / ((((1:ℚ)):ℝ) - (((7/100:ℚ)):ℝ))) ^ ((((1:ℚ)):ℝ) / ((((2:ℚ)):ℝ) - criticalQ))) := RatInterval.contains_rpow_of_certificates (left:=lower_103) (right:=upper_103) bounded_100 bounded_102 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def box_104 : RatInterval := ⟨(233151748151/10000000000000:ℚ), (233154074551/10000000000000:ℚ)⟩

private theorem bounded_104 : box_104.Contains (((((63/1250:ℚ)):ℝ) - ((((2:ℚ)):ℝ) * (((157/12500:ℚ)):ℝ))) - (((((7/100:ℚ)):ℝ) / ((((1:ℚ)):ℝ) - (((7/100:ℚ)):ℝ))) ^ ((((1:ℚ)):ℝ) / ((((2:ℚ)):ℝ) - criticalQ)))) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_98 bounded_103) (by decide +kernel) (by decide +kernel)

private def box_105 : RatInterval := ⟨(64999/2500000000000:ℚ), (169/6250000000:ℚ)⟩

private theorem bounded_105 : box_105.Contains ((((29/5000000:ℚ)):ℝ) - ((((((1:ℚ)):ℝ) - (criticalQ / (((2:ℚ)):ℝ))) * (((7/100:ℚ)):ℝ)) * (((criticalQ * (((7/100:ℚ)):ℝ)) / (((((2:ℚ)):ℝ) * ((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / (((2:ℚ)):ℝ))) * ((((1:ℚ)):ℝ) - (((7/100:ℚ)):ℝ)))) ^ (criticalQ / ((((2:ℚ)):ℝ) - criticalQ))))) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_13 bounded_30) (by decide +kernel) (by decide +kernel)

private def box_106 : RatInterval := ⟨(20004304399/10000000000000:ℚ), (5008689433/2500000000000:ℚ)⟩

private theorem bounded_106 : box_106.Contains (((((((29/50:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - (((157/12500:ℚ)):ℝ)) ^ (criticalQ - (((1:ℚ)):ℝ)))) - (((criticalQ - (((1:ℚ)):ℝ)) * (((157/12500:ℚ)):ℝ)) / ((((7/100:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - ((((2:ℚ)):ℝ) * (((157/12500:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ))))) - (((((63/1250:ℚ)):ℝ) + ((((2:ℚ)):ℝ) * (((157/12500:ℚ)):ℝ))) ^ (criticalQ - (((1:ℚ)):ℝ)))) - (((247/1000:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_44 bounded_81) (by decide +kernel) (by decide +kernel)

private def box_107 : RatInterval := ⟨(1729/100000:ℚ), (1729/100000:ℚ)⟩

private theorem bounded_107 : box_107.Contains ((((247/1000:ℚ)):ℝ) * (((7/100:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_81 bounded_3 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_108 : RatInterval := ⟨(177569/65536:ℚ), (44393/16384:ℚ)⟩

private theorem bounded_108 : box_108.Contains (criticalQ / (criticalQ - (((1:ℚ)):ℝ))) := RatInterval.contains_of_endpoints bounded_6 (by decide +kernel) (by decide +kernel)

private def lower_109 : PowerIntervalCertificate := ⟨⟨(5249237/312500000000:ℚ), (16800679/1000000000000:ℚ)⟩, ⟨3458, 3125, -6⟩, ⟨1343804672, 1220703125, -16⟩, ⟨268810864, 244140625, -16⟩⟩
private def upper_109 : PowerIntervalCertificate := ⟨⟨(5249237/312500000000:ℚ), (16800679/1000000000000:ℚ)⟩, ⟨3458, 3125, -6⟩, ⟨1343804672, 1220703125, -16⟩, ⟨268810864, 244140625, -16⟩⟩

private def box_109 : RatInterval := ⟨(5249237/312500000000:ℚ), (16800679/1000000000000:ℚ)⟩

private theorem bounded_109 : box_109.Contains (((((247/1000:ℚ)):ℝ) * (((7/100:ℚ)):ℝ)) ^ (criticalQ / (criticalQ - (((1:ℚ)):ℝ)))) := RatInterval.contains_rpow_of_certificates (left:=lower_109) (right:=upper_109) bounded_107 bounded_108 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def box_110 : RatInterval := ⟨(15021917/2500000000000:ℚ), (6009977/1000000000000:ℚ)⟩

private theorem bounded_110 : box_110.Contains (((criticalQ - (((1:ℚ)):ℝ)) / ((((4/3:ℚ)):ℝ) ^ ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ))))) * (((((247/1000:ℚ)):ℝ) * (((7/100:ℚ)):ℝ)) ^ (criticalQ / (criticalQ - (((1:ℚ)):ℝ))))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_18 bounded_109 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_111 : RatInterval := ⟨(521917/2500000000000:ℚ), (209977/1000000000000:ℚ)⟩

private theorem bounded_111 : box_111.Contains ((((criticalQ - (((1:ℚ)):ℝ)) / ((((4/3:ℚ)):ℝ) ^ ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ))))) * (((((247/1000:ℚ)):ℝ) * (((7/100:ℚ)):ℝ)) ^ (criticalQ / (criticalQ - (((1:ℚ)):ℝ))))) - (((29/5000000:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_110 bounded_13) (by decide +kernel) (by decide +kernel)

private def lower_112 : PowerIntervalCertificate := ⟨⟨(9801661101797/10000000000000:ℚ), (4900830798677/5000000000000:ℚ)⟩, ⟨12343, 6250, -1⟩, ⟨9801661101797, 5000000000000, -1⟩, ⟨4900830798677, 2500000000000, -1⟩⟩
private def upper_112 : PowerIntervalCertificate := ⟨⟨(9801661101797/10000000000000:ℚ), (4900830798677/5000000000000:ℚ)⟩, ⟨12343, 6250, -1⟩, ⟨9801661101797, 5000000000000, -1⟩, ⟨4900830798677, 2500000000000, -1⟩⟩

private def box_112 : RatInterval := ⟨(9801661101797/10000000000000:ℚ), (4900830798677/5000000000000:ℚ)⟩

private theorem bounded_112 : box_112.Contains (((((1:ℚ)):ℝ) - (((157/12500:ℚ)):ℝ)) ^ criticalQ) := RatInterval.contains_rpow_of_certificates (left:=lower_112) (right:=upper_112) bounded_31 bounded_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def lower_113 : PowerIntervalCertificate := ⟨⟨(87780714753/10000000000000:ℚ), (17556352767/2000000000000:ℚ)⟩, ⟨1008, 625, -5⟩, ⟨87780714753, 78125000000, -7⟩, ⟨17556352767, 15625000000, -7⟩⟩
private def upper_113 : PowerIntervalCertificate := ⟨⟨(87780714753/10000000000000:ℚ), (17556352767/2000000000000:ℚ)⟩, ⟨1008, 625, -5⟩, ⟨87780714753, 78125000000, -7⟩, ⟨17556352767, 15625000000, -7⟩⟩

private def box_113 : RatInterval := ⟨(87780714753/10000000000000:ℚ), (17556352767/2000000000000:ℚ)⟩

private theorem bounded_113 : box_113.Contains ((((63/1250:ℚ)):ℝ) ^ criticalQ) := RatInterval.contains_rpow_of_certificates (left:=lower_113) (right:=upper_113) bounded_11 bounded_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def box_114 : RatInterval := ⟨(4856939668981/5000000000000:ℚ), (9713880882601/10000000000000:ℚ)⟩

private theorem bounded_114 : box_114.Contains ((((((1:ℚ)):ℝ) - (((157/12500:ℚ)):ℝ)) ^ criticalQ) - ((((63/1250:ℚ)):ℝ) ^ criticalQ)) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_112 bounded_113) (by decide +kernel) (by decide +kernel)

private def box_115 : RatInterval := ⟨(14570819/2500000000000:ℚ), (29141643/5000000000000:ℚ)⟩

private theorem bounded_115 : box_115.Contains ((((3/500000:ℚ)):ℝ) * ((((((1:ℚ)):ℝ) - (((157/12500:ℚ)):ℝ)) ^ criticalQ) - ((((63/1250:ℚ)):ℝ) ^ criticalQ))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_14 bounded_114 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_116 : RatInterval := ⟨(70819/2500000000000:ℚ), (141643/5000000000000:ℚ)⟩

private theorem bounded_116 : box_116.Contains (((((3/500000:ℚ)):ℝ) * ((((((1:ℚ)):ℝ) - (((157/12500:ℚ)):ℝ)) ^ criticalQ) - ((((63/1250:ℚ)):ℝ) ^ criticalQ))) - (((29/5000000:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_115 bounded_13) (by decide +kernel) (by decide +kernel)

private def box_117 : RatInterval := ⟨(1175554630809/5000000000000:ℚ), (146949240783/625000000000:ℚ)⟩

private theorem bounded_117 : box_117.Contains (((((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / (((2:ℚ)):ℝ)) * ((((1:ℚ)):ℝ) - (((7/100:ℚ)):ℝ))) / ((((2:ℚ)):ℝ) ^ (((((2:ℚ)):ℝ) - criticalQ) / criticalQ))) - (max ((((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / (((2:ℚ)):ℝ)) * (((7/100:ℚ)):ℝ)) * ((((2:ℚ)):ℝ) ^ ((((2:ℚ)):ℝ) - criticalQ))) ((((7/100:ℚ)):ℝ) * ((((4:ℚ)):ℝ) ^ ((((2:ℚ)):ℝ) - criticalQ))))) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_52 bounded_59) (by decide +kernel) (by decide +kernel)

private def box_118 : RatInterval := ⟨(11943635049/10000000000000:ℚ), (11944034291/10000000000000:ℚ)⟩

private theorem bounded_118 : box_118.Contains ((((((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / (((2:ℚ)):ℝ)) * ((((1:ℚ)):ℝ) - (((7/100:ℚ)):ℝ))) / ((((2:ℚ)):ℝ) ^ (((((2:ℚ)):ℝ) - criticalQ) / criticalQ))) - (max ((((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / (((2:ℚ)):ℝ)) * (((7/100:ℚ)):ℝ)) * ((((2:ℚ)):ℝ) ^ ((((2:ℚ)):ℝ) - criticalQ))) ((((7/100:ℚ)):ℝ) * ((((4:ℚ)):ℝ) ^ ((((2:ℚ)):ℝ) - criticalQ))))) * (((127/25000:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_117 bounded_45 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_119 : RatInterval := ⟨(30336833/5000000000000:ℚ), (12135139/2000000000000:ℚ)⟩

private theorem bounded_119 : box_119.Contains (((((((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / (((2:ℚ)):ℝ)) * ((((1:ℚ)):ℝ) - (((7/100:ℚ)):ℝ))) / ((((2:ℚ)):ℝ) ^ (((((2:ℚ)):ℝ) - criticalQ) / criticalQ))) - (max ((((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / (((2:ℚ)):ℝ)) * (((7/100:ℚ)):ℝ)) * ((((2:ℚ)):ℝ) ^ ((((2:ℚ)):ℝ) - criticalQ))) ((((7/100:ℚ)):ℝ) * ((((4:ℚ)):ℝ) ^ ((((2:ℚ)):ℝ) - criticalQ))))) * (((127/25000:ℚ)):ℝ)) * (((127/25000:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_118 bounded_45 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_120 : RatInterval := ⟨(336833/5000000000000:ℚ), (135139/2000000000000:ℚ)⟩

private theorem bounded_120 : box_120.Contains ((((((((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / (((2:ℚ)):ℝ)) * ((((1:ℚ)):ℝ) - (((7/100:ℚ)):ℝ))) / ((((2:ℚ)):ℝ) ^ (((((2:ℚ)):ℝ) - criticalQ) / criticalQ))) - (max ((((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / (((2:ℚ)):ℝ)) * (((7/100:ℚ)):ℝ)) * ((((2:ℚ)):ℝ) ^ ((((2:ℚ)):ℝ) - criticalQ))) ((((7/100:ℚ)):ℝ) * ((((4:ℚ)):ℝ) ^ ((((2:ℚ)):ℝ) - criticalQ))))) * (((127/25000:ℚ)):ℝ)) * (((127/25000:ℚ)):ℝ)) - (((3/500000:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_119 bounded_14) (by decide +kernel) (by decide +kernel)

private def box_121 : RatInterval := ⟨(3092443589/1000000000000:ℚ), (776847111/250000000000:ℚ)⟩

private theorem bounded_121 : box_121.Contains (((((((1:ℚ)):ℝ) - ((((29/50:ℚ)):ℝ) * ((((89/2000:ℚ)):ℝ) ^ (criticalQ - (((1:ℚ)):ℝ))))) - (((((127/25000:ℚ)):ℝ) ^ (criticalQ - (((1:ℚ)):ℝ))) / (((7/100:ℚ)):ℝ))) - ((((((2:ℚ)):ℝ) * (criticalQ - (((1:ℚ)):ℝ))) * (((127/25000:ℚ)):ℝ)) / (((((1:ℚ)):ℝ) - ((((2:ℚ)):ℝ) * (((127/25000:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ)))) - (((247/1000:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_72 bounded_81) (by decide +kernel) (by decide +kernel)

private def box_122 : RatInterval := ⟨(22891023583/5000000000000:ℚ), (45814577667/10000000000000:ℚ)⟩

private theorem bounded_122 : box_122.Contains (((((((1:ℚ)):ℝ) - (((29/50:ℚ)):ℝ)) - (((criticalQ - (((1:ℚ)):ℝ)) * (((127/25000:ℚ)):ℝ)) / ((((7/100:ℚ)):ℝ) * (((((89/2000:ℚ)):ℝ) - (((127/25000:ℚ)):ℝ)) ^ ((((2:ℚ)):ℝ) - criticalQ))))) - ((((((2:ℚ)):ℝ) * (criticalQ - (((1:ℚ)):ℝ))) * (((127/25000:ℚ)):ℝ)) / (((((1:ℚ)):ℝ) - ((((2:ℚ)):ℝ) * (((127/25000:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ)))) - (((247/1000:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_80 bounded_81) (by decide +kernel) (by decide +kernel)

private def box_123 : RatInterval := ⟨(1729/100000:ℚ), (1729/100000:ℚ)⟩

private theorem bounded_123 : box_123.Contains ((((247/1000:ℚ)):ℝ) * (((7/100:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_81 bounded_3 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_124 : RatInterval := ⟨(177569/65536:ℚ), (44393/16384:ℚ)⟩

private theorem bounded_124 : box_124.Contains (criticalQ / (criticalQ - (((1:ℚ)):ℝ))) := RatInterval.contains_of_endpoints bounded_6 (by decide +kernel) (by decide +kernel)

private def lower_125 : PowerIntervalCertificate := ⟨⟨(5249237/312500000000:ℚ), (16800679/1000000000000:ℚ)⟩, ⟨3458, 3125, -6⟩, ⟨1343804672, 1220703125, -16⟩, ⟨268810864, 244140625, -16⟩⟩
private def upper_125 : PowerIntervalCertificate := ⟨⟨(5249237/312500000000:ℚ), (16800679/1000000000000:ℚ)⟩, ⟨3458, 3125, -6⟩, ⟨1343804672, 1220703125, -16⟩, ⟨268810864, 244140625, -16⟩⟩

private def box_125 : RatInterval := ⟨(5249237/312500000000:ℚ), (16800679/1000000000000:ℚ)⟩

private theorem bounded_125 : box_125.Contains (((((247/1000:ℚ)):ℝ) * (((7/100:ℚ)):ℝ)) ^ (criticalQ / (criticalQ - (((1:ℚ)):ℝ)))) := RatInterval.contains_rpow_of_certificates (left:=lower_125) (right:=upper_125) bounded_123 bounded_124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def box_126 : RatInterval := ⟨(15021917/2500000000000:ℚ), (6009977/1000000000000:ℚ)⟩

private theorem bounded_126 : box_126.Contains (((criticalQ - (((1:ℚ)):ℝ)) / ((((4/3:ℚ)):ℝ) ^ ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ))))) * (((((247/1000:ℚ)):ℝ) * (((7/100:ℚ)):ℝ)) ^ (criticalQ / (criticalQ - (((1:ℚ)):ℝ))))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_18 bounded_125 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_127 : RatInterval := ⟨(21917/2500000000000:ℚ), (9977/1000000000000:ℚ)⟩

private theorem bounded_127 : box_127.Contains ((((criticalQ - (((1:ℚ)):ℝ)) / ((((4/3:ℚ)):ℝ) ^ ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ))))) * (((((247/1000:ℚ)):ℝ) * (((7/100:ℚ)):ℝ)) ^ (criticalQ / (criticalQ - (((1:ℚ)):ℝ))))) - (((3/500000:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_126 bounded_14) (by decide +kernel) (by decide +kernel)

private def box_128 : RatInterval := ⟨(34997/500000:ℚ), (34997/500000:ℚ)⟩

private theorem bounded_128 : box_128.Contains ((((7/100:ℚ)):ℝ) - (((3/500000:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_3 bounded_14) (by decide +kernel) (by decide +kernel)

theorem edge_numeric_shift_scaling : 0<(((((1:ℚ)):ℝ) / ((((2:ℚ)):ℝ) - criticalQ)) - (((1:ℚ)):ℝ)) := by
  have h : (0:ℝ)<(box_83.lo:ℝ) := by norm_num [box_83]
  exact h.trans_le bounded_83.1

theorem edge_numeric_gradient_scaling : 0<(((criticalQ - (((1:ℚ)):ℝ)) / ((((2:ℚ)):ℝ) - criticalQ)) - (((1:ℚ)):ℝ)) := by
  have h : (0:ℝ)<(box_85.lo:ℝ) := by norm_num [box_85]
  exact h.trans_le bounded_85.1

theorem edge_numeric_gain_scaling : 0<(((((2:ℚ)):ℝ) / ((((2:ℚ)):ℝ) - criticalQ)) - (criticalQ / (criticalQ - (((1:ℚ)):ℝ)))) := by
  have h : (0:ℝ)<(box_87.lo:ℝ) := by norm_num [box_87]
  exact h.trans_le bounded_87.1

theorem edge_numeric_raw_positive_localization : 0<((((157/12500:ℚ)):ℝ) - (((((7/100:ℚ)):ℝ) / (((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / (((2:ℚ)):ℝ)) * ((((1:ℚ)):ℝ) - (((7/100:ℚ)):ℝ)))) ^ ((((1:ℚ)):ℝ) / ((((2:ℚ)):ℝ) - criticalQ)))) := by
  have h : (0:ℝ)<(box_94.lo:ℝ) := by norm_num [box_94]
  exact h.trans_le bounded_94.1

theorem edge_numeric_small_omitted_coordinate : 0<((((63/1250:ℚ)):ℝ) - ((((4:ℚ)):ℝ) * (((157/12500:ℚ)):ℝ))) := by
  have h : (0:ℝ)<(box_96.lo:ℝ) := by norm_num [box_96]
  exact h.trans_le bounded_96.1

theorem edge_numeric_large_omitted_coordinate : 0<(((((63/1250:ℚ)):ℝ) - ((((2:ℚ)):ℝ) * (((157/12500:ℚ)):ℝ))) - (((((7/100:ℚ)):ℝ) / ((((1:ℚ)):ℝ) - (((7/100:ℚ)):ℝ))) ^ ((((1:ℚ)):ℝ) / ((((2:ℚ)):ℝ) - criticalQ)))) := by
  have h : (0:ℝ)<(box_104.lo:ℝ) := by norm_num [box_104]
  exact h.trans_le bounded_104.1

theorem edge_numeric_raw_excess : 0<((((29/5000000:ℚ)):ℝ) - ((((((1:ℚ)):ℝ) - (criticalQ / (((2:ℚ)):ℝ))) * (((7/100:ℚ)):ℝ)) * (((criticalQ * (((7/100:ℚ)):ℝ)) / (((((2:ℚ)):ℝ) * ((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / (((2:ℚ)):ℝ))) * ((((1:ℚ)):ℝ) - (((7/100:ℚ)):ℝ)))) ^ (criticalQ / ((((2:ℚ)):ℝ) - criticalQ))))) := by
  have h : (0:ℝ)<(box_105.lo:ℝ) := by norm_num [box_105]
  exact h.trans_le bounded_105.1

theorem edge_numeric_large_imbalance_gradient : 0<(((((((29/50:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - (((157/12500:ℚ)):ℝ)) ^ (criticalQ - (((1:ℚ)):ℝ)))) - (((criticalQ - (((1:ℚ)):ℝ)) * (((157/12500:ℚ)):ℝ)) / ((((7/100:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - ((((2:ℚ)):ℝ) * (((157/12500:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ))))) - (((((63/1250:ℚ)):ℝ) + ((((2:ℚ)):ℝ) * (((157/12500:ℚ)):ℝ))) ^ (criticalQ - (((1:ℚ)):ℝ)))) - (((247/1000:ℚ)):ℝ)) := by
  have h : (0:ℝ)<(box_106.lo:ℝ) := by norm_num [box_106]
  exact h.trans_le bounded_106.1

theorem edge_numeric_large_imbalance_translation : 0<((((criticalQ - (((1:ℚ)):ℝ)) / ((((4/3:ℚ)):ℝ) ^ ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ))))) * (((((247/1000:ℚ)):ℝ) * (((7/100:ℚ)):ℝ)) ^ (criticalQ / (criticalQ - (((1:ℚ)):ℝ))))) - (((29/5000000:ℚ)):ℝ)) := by
  have h : (0:ℝ)<(box_111.lo:ℝ) := by norm_num [box_111]
  exact h.trans_le bounded_111.1

theorem edge_numeric_positive_excess_absorbed : 0<(((((3/500000:ℚ)):ℝ) * ((((((1:ℚ)):ℝ) - (((157/12500:ℚ)):ℝ)) ^ criticalQ) - ((((63/1250:ℚ)):ℝ) ^ criticalQ))) - (((29/5000000:ℚ)):ℝ)) := by
  have h : (0:ℝ)<(box_116.lo:ℝ) := by norm_num [box_116]
  exact h.trans_le bounded_116.1

theorem edge_numeric_large_tail_absorbed : 0<((((((((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / (((2:ℚ)):ℝ)) * ((((1:ℚ)):ℝ) - (((7/100:ℚ)):ℝ))) / ((((2:ℚ)):ℝ) ^ (((((2:ℚ)):ℝ) - criticalQ) / criticalQ))) - (max ((((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / (((2:ℚ)):ℝ)) * (((7/100:ℚ)):ℝ)) * ((((2:ℚ)):ℝ) ^ ((((2:ℚ)):ℝ) - criticalQ))) ((((7/100:ℚ)):ℝ) * ((((4:ℚ)):ℝ) ^ ((((2:ℚ)):ℝ) - criticalQ))))) * (((127/25000:ℚ)):ℝ)) * (((127/25000:ℚ)):ℝ)) - (((3/500000:ℚ)):ℝ)) := by
  have h : (0:ℝ)<(box_120.lo:ℝ) := by norm_num [box_120]
  exact h.trans_le bounded_120.1

theorem edge_numeric_small_imbalance_gradient_small_sum : 0<(((((((1:ℚ)):ℝ) - ((((29/50:ℚ)):ℝ) * ((((89/2000:ℚ)):ℝ) ^ (criticalQ - (((1:ℚ)):ℝ))))) - (((((127/25000:ℚ)):ℝ) ^ (criticalQ - (((1:ℚ)):ℝ))) / (((7/100:ℚ)):ℝ))) - ((((((2:ℚ)):ℝ) * (criticalQ - (((1:ℚ)):ℝ))) * (((127/25000:ℚ)):ℝ)) / (((((1:ℚ)):ℝ) - ((((2:ℚ)):ℝ) * (((127/25000:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ)))) - (((247/1000:ℚ)):ℝ)) := by
  have h : (0:ℝ)<(box_121.lo:ℝ) := by norm_num [box_121]
  exact h.trans_le bounded_121.1

theorem edge_numeric_small_imbalance_gradient_large_sum : 0<(((((((1:ℚ)):ℝ) - (((29/50:ℚ)):ℝ)) - (((criticalQ - (((1:ℚ)):ℝ)) * (((127/25000:ℚ)):ℝ)) / ((((7/100:ℚ)):ℝ) * (((((89/2000:ℚ)):ℝ) - (((127/25000:ℚ)):ℝ)) ^ ((((2:ℚ)):ℝ) - criticalQ))))) - ((((((2:ℚ)):ℝ) * (criticalQ - (((1:ℚ)):ℝ))) * (((127/25000:ℚ)):ℝ)) / (((((1:ℚ)):ℝ) - ((((2:ℚ)):ℝ) * (((127/25000:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ)))) - (((247/1000:ℚ)):ℝ)) := by
  have h : (0:ℝ)<(box_122.lo:ℝ) := by norm_num [box_122]
  exact h.trans_le bounded_122.1

theorem edge_numeric_small_imbalance_translation : 0<((((criticalQ - (((1:ℚ)):ℝ)) / ((((4/3:ℚ)):ℝ) ^ ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ))))) * (((((247/1000:ℚ)):ℝ) * (((7/100:ℚ)):ℝ)) ^ (criticalQ / (criticalQ - (((1:ℚ)):ℝ))))) - (((3/500000:ℚ)):ℝ)) := by
  have h : (0:ℝ)<(box_127.lo:ℝ) := by norm_num [box_127]
  exact h.trans_le bounded_127.1

theorem edge_numeric_coefficient_positivity : 0<((((7/100:ℚ)):ℝ) - (((3/500000:ℚ)):ℝ)) := by
  have h : (0:ℝ)<(box_128.lo:ℝ) := by norm_num [box_128]
  exact h.trans_le bounded_128.1


end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 2000000

local notation "qC" => criticalQ
local notation "edgeE" => (7/100:ℝ)
local notation "splitK" => (29/50:ℝ)
local notation "edgeXi" => (247/1000:ℝ)
local notation "rayD" => (157/12500:ℝ)
local notation "rayU" => (63/1250:ℝ)
local notation "tailD" => (127/25000:ℝ)
local notation "tailT" => (89/2000:ℝ)
local notation "rawM" => (29/5000000:ℝ)
local notation "moveM" => (3/500000:ℝ)

theorem criticalQ_between_one_two : 1<qC ∧ qC<2 := by
  obtain ⟨ha,hb⟩ := criticalQ_rational_bounds
  constructor
  · exact (by norm_num : (1:ℝ)<((39624/25000:ℚ):ℝ)).trans_le ha
  · exact hb.trans_lt (by norm_num)

private theorem critical_gradient_constant : (2:ℝ)^(2-qC)=4/3 := by
  have h₂ := (Real.log_pos (show (1:ℝ)<2 by norm_num)).ne'
  have H : (2:ℝ)^qC=3 := by
    rw [Real.rpow_def_of_pos (show (0:ℝ)<2 by norm_num),criticalQ,
      show Real.log 2*(Real.log 3/Real.log 2)=Real.log 3 by field_simp [h₂],
      Real.exp_log (show (0:ℝ)<3 by norm_num)]
  rw [Real.rpow_sub (by norm_num : (0:ℝ)<2),
    show (2:ℝ)^(2:ℝ)=4 by norm_num,H]

noncomputable def criticalEdgeTransfer (ε σ η : ℝ) : ℝ :=
  if σ≤splitK then moveM*(1-η^2)*(ε/edgeE)^(2/(2-qC)) else 0

theorem criticalEdgeTransfer_bounds {ε σ η : ℝ} (hε : 0≤ε) (hE : ε≤edgeE)
    (hη : |η|≤1) : 0≤criticalEdgeTransfer ε σ η ∧ criticalEdgeTransfer ε σ η≤ε := by
  unfold criticalEdgeTransfer
  split
  · obtain ⟨hm,hM⟩ := abs_le.mp hη
    have hη' : 0≤1-η^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hM) (by linarith only [hm] : 0≤1+η)]
    have hm₀ : (0:ℝ)≤moveM := by norm_num
    have hu : 0≤ε/edgeE := div_nonneg hε (by norm_num)
    have hu₁ : ε/edgeE≤1 := (div_le_one (by norm_num : (0:ℝ)<edgeE)).mpr hE
    have hq := criticalQ_between_one_two
    have hξ : 1≤2/(2-qC) :=
      (le_div_iff₀ (sub_pos.mpr hq.2)).mpr (by linarith only [hq.1])
    have hp := Real.rpow_le_rpow_of_exponent_ge' hu hu₁ (by norm_num : (0:ℝ)≤1) hξ
    rw [Real.rpow_one] at hp
    refine ⟨mul_nonneg (mul_nonneg hm₀ hη') (Real.rpow_nonneg hu _),?_⟩
    calc
      _ ≤ moveM*(1-η^2)*(ε/edgeE) := mul_le_mul_of_nonneg_left hp (mul_nonneg hm₀ hη')
      _ ≤ edgeE*(ε/edgeE) := mul_le_mul_of_nonneg_right (by
        have H := mul_le_mul_of_nonneg_left (show 1-η^2≤1 by nlinarith only [sq_nonneg η]) hm₀
        linarith only [H,show moveM<edgeE by norm_num]) hu
      _ = ε := by ring
  · exact ⟨le_rfl,hε⟩

private theorem edge_large_gain :
    rawM≤(qC-1)*((edgeXi*edgeE)^(qC/(qC-1))/(4/3:ℝ)^(1/(qC-1))) := by
  have H := edge_numeric_large_imbalance_translation
  push_cast at H
  linarith only [H,show (qC-1)/(4/3:ℝ)^(1/(qC-1))*(edgeXi*edgeE)^(qC/(qC-1))=
    (qC-1)*((edgeXi*edgeE)^(qC/(qC-1))/(4/3:ℝ)^(1/(qC-1))) by ring]

private theorem edge_small_gain :
    moveM≤(qC-1)*((edgeXi*edgeE)^(qC/(qC-1))/(4/3:ℝ)^(1/(qC-1))) := by
  have H := edge_numeric_small_imbalance_translation
  push_cast at H
  linarith only [H,show (qC-1)/(4/3:ℝ)^(1/(qC-1))*(edgeXi*edgeE)^(qC/(qC-1))=
    (qC-1)*((edgeXi*edgeE)^(qC/(qC-1))/(4/3:ℝ)^(1/(qC-1))) by ring]

theorem critical_edge_positive_normalized {ε σ η a t d : ℝ}
    (hε : 0<ε) (hE : ε≤edgeE) (hη : |η|<1)
    (hw₀ : 0≤1-ε+σ*ε) (hw₁ : 0≤1-ε-σ*ε)
    (ht : 0≤t) (hd : 0≤d) (hNorm : t+d=1)
    (hPos : edgeBudgetValue qC ε σ η a t d<edgeScore qC ε σ η a t d (η*d)) :
    ∃ s,edgeScore qC ε σ η a t d s≤
      edgeCorrectedBudget qC ε σ η (criticalEdgeTransfer ε σ η) a t d := by
  obtain ⟨hq,hq₂⟩ := criticalQ_between_one_two
  have hE₀ : 0<edgeE := by norm_num
  have hE₁ : edgeE<1 := by norm_num
  have hGap := edge_budget_gap qC ε σ η a t d
  have hPos' : edgeLargeGap qC ε σ η t d<edgeSmallGap qC ε η a d := by
    linarith only [hPos,hGap]
  have hExponent : 1≤1/(2-qC) := (sub_pos.mp (by
    simpa only [Rat.cast_ofNat,Rat.cast_div,Rat.cast_one] using edge_numeric_shift_scaling)).le
  have hExpGain : qC/(qC-1)≤2/(2-qC) := (sub_pos.mp (by
    simpa only [Rat.cast_ofNat,Rat.cast_div,Rat.cast_one] using edge_numeric_gain_scaling)).le
  have hD : (edgeE/((qC*(qC-1)/2)*(1-edgeE)))^(1/(2-qC))≤rayD :=
    (sub_pos.mp (by simpa only [Rat.cast_ofNat,Rat.cast_div,Rat.cast_one] using edge_numeric_raw_positive_localization)).le
  have hU : 2*rayD+(edgeE/(1-edgeE))^(1/(2-qC))≤rayU := by
    have H := edge_numeric_large_omitted_coordinate
    push_cast at H
    linarith only [H]
  obtain ⟨hDb,hAb⟩ := edge_positive_defect_local hq hq₂ hE₀ hE₁ hε hE hw₀ hw₁ hη
    ht hd hNorm hD (by norm_num : 4*rayD≤rayU) hU hPos'
  have hRaw := edge_raw_excess_bound (M:=rawM) (a:=a) hq hq₂ hE₀ hE₁ hε hE hw₀ hw₁ hη.le
    ht hd hNorm ((sub_pos.mp (by simpa only [Rat.cast_ofNat,Rat.cast_div,Rat.cast_one] using edge_numeric_raw_excess)).le)
  have hu : 0≤ε/edgeE := div_nonneg hε.le hE₀.le
  have hu₁ : ε/edgeE≤1 := (div_le_one hE₀).mpr hE
  have hp : 0≤(ε/edgeE)^(2/(2-qC)) := Real.rpow_nonneg hu _
  by_cases hσ : σ≤splitK
  · have hpow : (ε/edgeE)^(1/(2-qC))≤1 :=
      Real.rpow_le_one hu hu₁ (div_nonneg zero_le_one (sub_nonneg.mpr hq₂.le))
    have hD' : d≤rayD := hDb.trans (mul_le_of_le_one_right (by norm_num) hpow)
    have ha' : |a|≤rayU := hAb.trans (mul_le_of_le_one_right (by norm_num) hpow)
    have H : (1-rayD)^qC-rayU^qC≤pairAverage qC t d-moment qC a := by
      have H₁ := Real.rpow_le_rpow (show 0≤1-rayD by norm_num)
        (show 1-rayD≤t by linarith only [hNorm,hD']) (zero_lt_one.trans hq).le
      have H₂ := Real.rpow_le_rpow (abs_nonneg a) ha' (zero_lt_one.trans hq).le
      have H₃ := (pairAverage_lower hq.le t d).1
      rw [moment,abs_of_nonneg ht] at H₃
      exact sub_le_sub (H₁.trans H₃) H₂
    have J : rawM≤moveM*((1-rayD)^qC-rayU^qC) :=
      (sub_pos.mp (by simpa only [Rat.cast_ofNat,Rat.cast_div,Rat.cast_one] using edge_numeric_positive_excess_absorbed)).le
    have hη' : 0≤1-η^2 := by
      obtain ⟨hm,hM⟩ := abs_le.mp hη.le
      nlinarith only [mul_nonneg (sub_nonneg.mpr hM) (by linarith only [hm] : 0≤1+η)]
    have G := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (J.trans (mul_le_mul_of_nonneg_left H (by norm_num : (0:ℝ)≤moveM))) hη') hp
    refine ⟨η*d,?_⟩
    unfold edgeCorrectedBudget criticalEdgeTransfer
    rw [if_pos hσ]
    nlinarith only [hRaw,hGap,G]
  · have hGrad := edge_gradient_large_imbalance (k:=splitK) (ξ:=edgeXi) hq hq₂ hE₀ hε.le hE
      (le_of_lt (lt_of_not_ge hσ)) (by norm_num) hη.le hw₀ hw₁ hd hNorm (by norm_num)
      (by norm_num) (by norm_num) hExponent hDb hAb ((sub_pos.mp (by
        simpa only [Rat.cast_ofNat,Rat.cast_div,Rat.cast_one] using edge_numeric_large_imbalance_gradient)).le)
    have hGain := edge_descent_gain_scaled hq hq₂ hE₀ hε hE (by norm_num : (0:ℝ)<4/3)
      (by norm_num : (0:ℝ)≤edgeXi) hGrad (by norm_num : (0:ℝ)≤rawM) hExpGain edge_large_gain
    obtain ⟨s,H⟩ := edge_score_descent (a:=a) (t:=t) (d:=d) (s:=η*d)
      hq hq₂.le critical_gradient_constant.le hε.le hη.le hw₀ hw₁
    have hRaw' : rawM*(1-η^2)*(ε/edgeE)^(2/(2-qC))≤rawM*(ε/edgeE)^(2/(2-qC)) := by
      have H := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (show 1-η^2≤1 by nlinarith only [sq_nonneg η]) (by norm_num : (0:ℝ)≤rawM)) hp
      simpa only [mul_one] using H
    refine ⟨s,?_⟩
    unfold edgeCorrectedBudget criticalEdgeTransfer
    rw [if_neg hσ,zero_mul,add_zero]
    linarith only [H,hRaw.trans hRaw',hGap,hGain]

theorem critical_edge_nonpositive_normalized {ε σ η a t d : ℝ}
    (hε : 0<ε) (hE : ε≤edgeE) (hσ₀ : 0≤σ) (hσ : σ≤splitK) (hη : |η|≤1)
    (hw₀ : 0≤1-ε+σ*ε) (hw₁ : 0≤1-ε-σ*ε)
    (ht : 0≤t) (hd : 0≤d) (ha : |a|=1) (hAvg : pairAverage qC t d≤1)
    (hNeg : edgeScore qC ε σ η a t d (η*d)≤edgeBudgetValue qC ε σ η a t d) :
    ∃ s,edgeScore qC ε σ η a t d s≤
      edgeCorrectedBudget qC ε σ η (criticalEdgeTransfer ε σ η) a t d := by
  obtain ⟨hq,hq₂⟩ := criticalQ_between_one_two
  have hE₀ : 0<edgeE := by norm_num
  have hE₁ : edgeE<1 := by norm_num
  have hd₀ : 0<tailD := by norm_num
  have hTransfer : 0≤criticalEdgeTransfer ε σ η := (criticalEdgeTransfer_bounds hε.le hE hη).1
  rw [criticalEdgeTransfer,if_pos hσ] at hTransfer
  have hFloor : edgeBudgetValue qC ε σ η a t d-moveM*(1-η^2)*(ε/edgeE)^(2/(2-qC))≤
      edgeCorrectedBudget qC ε σ η (criticalEdgeTransfer ε σ η) a t d := by
    unfold edgeCorrectedBudget criticalEdgeTransfer
    rw [if_pos hσ,moment,ha,Real.one_rpow]
    have H := mul_nonneg hTransfer (pairAverage_nonneg qC t d)
    nlinarith only [H]
  by_cases hD : tailD*(ε/edgeE)^(1/(2-qC))≤d
  · have hNum : moveM≤(edgeTailHigh qC edgeE-edgeTailLow qC edgeE)*tailD^2 := by
      have H := edge_numeric_large_tail_absorbed
      push_cast at H
      unfold edgeTailHigh edgeTailLow
      nlinarith only [H]
    have hRate : edgeTailLow qC edgeE≤edgeTailHigh qC edgeE := by
      by_contra! h
      have H := mul_neg_of_neg_of_pos (sub_neg.mpr h) (sq_pos_of_pos hd₀)
      linarith only [H,hNum]
    have H := edge_far_tail_gap hq hq₂ hE₀ hE₁ hε hE hw₀ hw₁ hη ht hd ha hAvg hd₀ hD hRate hNum
    have hGap := edge_budget_gap qC ε σ η a t d
    have J : edgeScore qC ε σ η a t d (η*d)≤
        edgeBudgetValue qC ε σ η a t d-moveM*(1-η^2)*(ε/edgeE)^(2/(2-qC)) := by
      linarith only [H,hGap]
    exact ⟨η*d,J.trans hFloor⟩
  · have hD' := (lt_of_not_ge hD).le
    have hExponent : 1≤1/(2-qC) := (sub_pos.mp (by
      simpa only [Rat.cast_ofNat,Rat.cast_div,Rat.cast_one] using edge_numeric_shift_scaling)).le
    have hExponent' : 1≤(qC-1)/(2-qC) := (sub_pos.mp (by
      simpa only [Rat.cast_ofNat,Rat.cast_div,Rat.cast_one] using edge_numeric_gradient_scaling)).le
    have hExpGain : qC/(qC-1)≤2/(2-qC) := (sub_pos.mp (by
      simpa only [Rat.cast_ofNat,Rat.cast_div,Rat.cast_one] using edge_numeric_gain_scaling)).le
    obtain ⟨ht₁,_,_⟩ := pairAverage_le_one_dimensions hq.le ht hd hAvg
    have hGrad := edge_gradient_small_imbalance (ξ:=edgeXi) (k:=splitK) (T:=tailT)
      hq hq₂ hE₀ hε.le hE hσ₀ hσ (by norm_num) (by norm_num) hη hw₀ hw₁ ht ht₁ hd ha
      hd₀.le (by norm_num) (by norm_num) hExponent hExponent' hD'
      ((sub_pos.mp (by simpa only [Rat.cast_ofNat,Rat.cast_div,Rat.cast_one] using
        edge_numeric_small_imbalance_gradient_small_sum)).le)
      ((sub_pos.mp (by simpa only [Rat.cast_ofNat,Rat.cast_div,Rat.cast_one] using
        edge_numeric_small_imbalance_gradient_large_sum)).le)
    have hGain := edge_descent_gain_scaled hq hq₂ hE₀ hε hE (by norm_num : (0:ℝ)<4/3)
      (by norm_num : (0:ℝ)≤edgeXi) hGrad (by norm_num : (0:ℝ)≤moveM) hExpGain edge_small_gain
    obtain ⟨s,H⟩ := edge_score_descent (a:=a) (t:=t) (d:=d) (s:=η*d)
      hq hq₂.le critical_gradient_constant.le hε.le hη hw₀ hw₁
    have hImp : moveM*(1-η^2)*(ε/edgeE)^(2/(2-qC))≤moveM*(ε/edgeE)^(2/(2-qC)) := by
      have H := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (show 1-η^2≤1 by nlinarith only [sq_nonneg η]) (by norm_num : (0:ℝ)≤moveM))
        (Real.rpow_nonneg (div_nonneg hε.le hE₀.le) (2/(2-qC)))
      simpa only [mul_one] using H
    have J : edgeScore qC ε σ η a t d s≤
        edgeBudgetValue qC ε σ η a t d-moveM*(1-η^2)*(ε/edgeE)^(2/(2-qC)) := by
      linarith only [H,hNeg,hImp.trans hGain]
    exact ⟨s,J.trans hFloor⟩


end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 1700000

local notation "qC" => criticalQ
local notation "edgeE" => (7/100:ℝ)
local notation "splitK" => (29/50:ℝ)

private theorem edge_defect_div (q ε σ η a t d c : ℝ) (hc : c≠0) :
    edgeScore q ε σ η a t d (η*d)-edgeBudgetValue q ε σ η a t d=
      moment q c*(edgeScore q ε σ η (a/c) (t/c) (d/c) (η*(d/c))-
        edgeBudgetValue q ε σ η (a/c) (t/c) (d/c)) := by
  have adj (z : ℝ) : c*(z/c)=z := by rw [mul_comm,div_mul_cancel₀ _ hc]
  have H : c*(η*(d/c))=η*d := by rw [←mul_assoc,mul_comm c η,mul_assoc,adj]
  rw [mul_sub,←edgeScore_scale,←edgeBudgetValue_scale,adj,adj,adj,H]

private theorem edge_lift_solution {ε σ η c a t d : ℝ} (hc : c≠0)
    (H : ∃ s,edgeScore qC ε σ η (a/c) (t/c) (d/c) s≤
      edgeCorrectedBudget qC ε σ η (criticalEdgeTransfer ε σ η) (a/c) (t/c) (d/c)) :
    ∃ s,edgeScore qC ε σ η a t d s≤
      edgeCorrectedBudget qC ε σ η (criticalEdgeTransfer ε σ η) a t d := by
  obtain ⟨s,H⟩ := H
  refine ⟨c*s,?_⟩
  have G := mul_le_mul_of_nonneg_left H (Real.rpow_nonneg (abs_nonneg c) qC)
  change moment qC c*edgeScore qC ε σ η (a/c) (t/c) (d/c) s≤
    moment qC c*edgeCorrectedBudget qC ε σ η (criticalEdgeTransfer ε σ η) (a/c) (t/c) (d/c) at G
  have adj (z : ℝ) : c*(z/c)=z := by rw [mul_comm,div_mul_cancel₀ _ hc]
  simpa only [←edgeScore_scale,←edgeCorrectedBudget_scale,adj] using G

theorem critical_edge_score_nonnegative_axes {ε σ η a t d : ℝ}
    (hε : 0<ε) (hE : ε≤edgeE) (hσ₀ : 0≤σ) (hη : |η|<1)
    (hw₀ : 0≤1-ε+σ*ε) (hw₁ : 0≤1-ε-σ*ε) (ht : 0≤t) (hd : 0≤d) :
    ∃ s,edgeScore qC ε σ η a t d s≤
      edgeCorrectedBudget qC ε σ η (criticalEdgeTransfer ε σ η) a t d := by
  have hq : 0<qC := zero_lt_one.trans criticalQ_between_one_two.1
  by_cases hPos : edgeBudgetValue qC ε σ η a t d<edgeScore qC ε σ η a t d (η*d)
  · let c := t+d
    have hc : 0<c := by
      by_contra! N
      have ht' : t=0 := by dsimp [c] at N; linarith only [N,ht,hd]
      have hd' : d=0 := by dsimp [c] at N; linarith only [N,ht,hd]
      rw [ht',hd'] at hPos
      have hzero : moment qC 0=0 := by simp only [moment,abs_zero,Real.zero_rpow hq.ne']
      simp only [edgeBudgetValue,edgeScore,mul_zero,add_zero,sub_zero,hzero,zero_add] at hPos
      nlinarith only [hPos]
    have HP := sub_pos.mpr hPos
    rw [edge_defect_div qC ε σ η a t d c hc.ne'] at HP
    have hC : 0<moment qC c := Real.rpow_pos_of_pos (abs_pos.mpr hc.ne') _
    have hPos' := sub_pos.mp ((mul_pos_iff_of_pos_left hC).mp HP)
    have hN : t/c+d/c=1 := by rw [←add_div]; exact div_self hc.ne'
    exact edge_lift_solution hc.ne' (critical_edge_positive_normalized hε hE hη hw₀ hw₁
      (div_nonneg ht hc.le) (div_nonneg hd hc.le) hN hPos')
  have hNeg := le_of_not_gt hPos
  by_cases hσ : σ≤splitK
  · by_cases hA : moment qC a≤pairAverage qC t d
    · refine ⟨η*d,hNeg.trans ?_⟩
      unfold edgeCorrectedBudget
      exact le_add_of_nonneg_right (mul_nonneg
        (criticalEdgeTransfer_bounds hε.le hE hη.le).1 (sub_nonneg.mpr hA))
    have hC : 0 < |a| := by
      by_contra! hn
      have ha0 : a=0 := abs_eq_zero.mp (le_antisymm hn (abs_nonneg _))
      rw [ha0,moment,abs_zero,Real.zero_rpow hq.ne'] at hA
      exact hA (pairAverage_nonneg qC t d)
    let c := |a|
    have hm : 0<moment qC c := Real.rpow_pos_of_pos (abs_pos.mpr hC.ne') _
    have HP := sub_nonpos.mpr hNeg
    rw [edge_defect_div qC ε σ η a t d c hC.ne'] at HP
    have hn := sub_nonpos.mp (nonpos_of_mul_nonpos_right HP hm)
    have hA' : |a/c|=1 := by rw [abs_div,abs_of_pos hC]; exact div_self hC.ne'
    have hW : pairAverage qC (t/c) (d/c)≤1 := by
      have H := le_of_not_ge hA
      have hEq : moment qC a=moment qC c := by simp only [moment,c,abs_abs]
      have adj (z : ℝ) : c*(z/c)=z := by rw [mul_comm,div_mul_cancel₀ _ hC.ne']
      rw [hEq,←adj t,←adj d,pairAverage_scale] at H
      exact (le_of_mul_le_mul_left (H.trans_eq (mul_one (moment qC c)).symm) hm)
    exact edge_lift_solution hC.ne' (critical_edge_nonpositive_normalized hε hE hσ₀ hσ hη.le hw₀ hw₁
      (div_nonneg ht hC.le) (div_nonneg hd hC.le) hA' hW hn)
  · refine ⟨η*d,?_⟩
    simpa only [edgeCorrectedBudget,criticalEdgeTransfer,if_neg hσ,zero_mul,add_zero] using hNeg

theorem critical_edge_score {ε σ η a t d : ℝ}
    (hε : 0<ε) (hE : ε≤edgeE) (hσ₀ : 0≤σ) (hη : |η|<1)
    (hw₀ : 0≤1-ε+σ*ε) (hw₁ : 0≤1-ε-σ*ε) :
    ∃ s,edgeScore qC ε σ η a t d s≤
      edgeCorrectedBudget qC ε σ η (criticalEdgeTransfer ε σ η) a t d := by
  have flip : ∀ a' t' d' : ℝ, 0≤t' →
      ∃ s,edgeScore qC ε σ η a' t' d' s≤
        edgeCorrectedBudget qC ε σ η (criticalEdgeTransfer ε σ η) a' t' d' := by
    intro a' t' d' ht
    rcases le_total 0 d' with hd | hd
    · exact critical_edge_score_nonnegative_axes hε hE hσ₀ hη hw₀ hw₁ ht hd
    · have hη' : |-η|<1 := by simpa only [abs_neg] using hη
      obtain ⟨s,H⟩ := critical_edge_score_nonnegative_axes (a:=a') hε hE hσ₀ hη' hw₀ hw₁ ht
        (neg_nonneg.mpr hd)
      have EE : criticalEdgeTransfer ε σ (-η)=criticalEdgeTransfer ε σ η := by
        simp only [criticalEdgeTransfer,neg_sq]
      rw [EE,edgeScore_flip_tail,edgeCorrectedBudget_flip_tail] at H
      exact ⟨s,H⟩
  rcases le_total 0 t with ht | ht
  · exact flip a t d ht
  · obtain ⟨s,H⟩ := flip (-a) (-t) (-d) (neg_nonneg.mpr ht)
    refine ⟨-s,?_⟩
    simpa only [←edgeScore_flip_all qC ε σ η a t d (-s),neg_neg,edgeCorrectedBudget_flip_all] using H


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 1700000

private theorem vec_three_two {α : Type*} (a b c : α) : (![a,b,c] : Fin 3 → α) 2=c := rfl
private theorem budget_vec_four_two {α : Type*} (a b c d : α) : (![a,b,c,d] : Fin 4 → α) 2=c := rfl
private theorem budget_vec_four_three {α : Type*} (a b c d : α) : (![a,b,c,d] : Fin 4 → α) 3=d := rfl

/-- A critical scalar budget for all sorted interior weights near a two-active edge. -/
theorem critical_scalar_budget_two_small {w : Fin 4 → ℝ}
    (hSum : ∑ i,w i=1) (h₃ : 0<w 3) (h₃₂ : w 3≤w 2) (h₂₁ : w 2≤w 1)
    (h₁₀ : w 1≤w 0) (h₀ : w 0≤1/2) (hEdge : w 2+w 3≤7/100) :
    ScalarBudget criticalQ w 1 := by
  let e := w 2+w 3
  let σ := (w 0-w 1)/e
  let η := (w 2-w 3)/e
  let γ := criticalEdgeTransfer e σ η
  let a : Fin 3 → ℝ := ![e-γ,(1-e-σ*e*η)/2+γ/2,(1-e+σ*e*η)/2+γ/2]
  have hs := hSum
  rw [Fin.sum_univ_four] at hs
  have h₂ : 0<w 2 := h₃.trans_le h₃₂
  have h₁ : 0<w 1 := h₂.trans_le h₂₁
  have h₀' : 0<w 0 := h₁.trans_le h₁₀
  have hE : 0<e := add_pos h₂ h₃
  have σe : σ*e=w 0-w 1 := div_mul_cancel₀ _ hE.ne'
  have ηe : η*e=w 2-w 3 := div_mul_cancel₀ _ hE.ne'
  have hσ₀ : 0≤σ := div_nonneg (sub_nonneg.mpr h₁₀) hE.le
  have hσ₁ : σ≤1 := (div_le_one hE).mpr (by dsimp [e]; linarith only [hs,h₀])
  have hη : |η|<1 := by
    dsimp only [η]
    rw [abs_div,abs_of_pos hE,div_lt_one hE]
    exact abs_lt.mpr ⟨by dsimp [e]; linarith only [h₂],by dsimp [e]; linarith only [h₃]⟩
  have w₀ : (1-e+σ*e)/2=w 0 := by rw [σe]; dsimp [e]; linarith only [hs]
  have w₁ : (1-e-σ*e)/2=w 1 := by rw [σe]; dsimp [e]; linarith only [hs]
  have w₂ : e*edgeMix η=w 2 := by
    unfold edgeMix
    have H : e*((1+η)/2)=(e+η*e)/2 := by ring
    rw [H,ηe]
    dsimp [e]
    ring
  have w₃ : e*(1-edgeMix η)=w 3 := by
    calc
      _ = e-e*edgeMix η := by ring
      _ = w 3 := by rw [w₂]; dsimp [e]; ring
  have hW₀ : 0≤1-e+σ*e := by linarith only [w₀,h₀']
  have hW₁ : 0≤1-e-σ*e := by linarith only [w₁,h₁]
  have hΓ := criticalEdgeTransfer_bounds (σ:=σ) hE.le hEdge hη.le
  have hΓ₀ : 0≤γ := hΓ.1
  have hΓe : γ≤e := hΓ.2
  have hAbs : |σ*e*η|≤e := by
    rw [abs_mul,abs_of_nonneg (mul_nonneg hσ₀ hE.le)]
    exact (mul_le_of_le_one_right (mul_nonneg hσ₀ hE.le) hη.le).trans (mul_le_of_le_one_left hE.le hσ₁)
  have hε : e≤(7/100:ℝ) := hEdge
  refine ⟨a,?_,?_,?_⟩
  · intro j
    fin_cases j
    · change 0≤e-γ
      exact sub_nonneg.mpr hΓe
    · change 0≤(1-e-σ*e*η)/2+γ/2
      linarith only [(abs_le.mp hAbs).2,hε,hΓ₀]
    · change 0≤(1-e+σ*e*η)/2+γ/2
      linarith only [(abs_le.mp hAbs).1,hε,hΓ₀]
  · simp only [Fin.sum_univ_three,a,Matrix.cons_val_zero,Matrix.cons_val_one,vec_three_two]
    linarith
  · intro x
    let t := (x 1+x 2)/2
    let d := (x 1-x 2)/2
    obtain ⟨s,H⟩ := critical_edge_score (a:=x 0) (t:=t) (d:=d) hE hEdge hσ₀ hη hW₀ hW₁
    refine ⟨x 0+2*s,?_⟩
    have e₀ : ((x 0+x 1+x 2)-(x 0+2*s))/2=t-s := by dsimp [t]; ring
    have e₁ : ((x 0-x 1-x 2)-(x 0+2*s))/2= -(t+s) := by dsimp [t]; ring
    have e₂ : ((-x 0+x 1-x 2)-(x 0+2*s))/2= -(x 0-d+s) := by dsimp [d]; ring
    have e₃ : ((-x 0-x 1+x 2)-(x 0+2*s))/2= -(x 0+d+s) := by dsimp [d]; ring
    have e₄ : t+d=x 1 := by dsimp [t,d]; ring
    have e₅ : t-d=x 2 := by dsimp [t,d]; ring
    simp only [Fin.sum_univ_four,Fin.sum_univ_three,signCenters,Matrix.cons_val_zero,
      Matrix.cons_val_one,budget_vec_four_two,budget_vec_four_three,e₀,e₁,e₂,e₃,edge_moment_neg,a,vec_three_two]
    have hScore := H
    unfold edgeScore edgeCorrectedBudget edgeBudgetValue pairAverage at hScore
    rw [w₀,w₁,w₂,w₃,e₄,e₅] at hScore
    change _≤(e-γ)*moment criticalQ (x 0)+((1-e-σ*e*η)/2+γ/2)*moment criticalQ (x 1)+
      ((1-e+σ*e*η)/2+γ/2)*moment criticalQ (x 2)
    nlinarith only [hScore]


end HlawkaSchatten.Threshold
end

theorem solution :
    ∀ w : Fin 4 → ℝ, (∑ i,w i)=1 → 0<w 3 → w 3≤w 2 → w 2≤w 1 → w 1≤w 0 →
      1/4<w 0 → w 0<1/2 →
      ∃ a : Fin 3 → ℝ, (∀ j,0≤a j) ∧ (∑ j,a j)≤1 ∧
        ∀ x : Fin 3 → ℝ, ∃ h : ℝ,
          (∑ i,w i*|(![x 0+x 1+x 2,x 0-x 1-x 2,-x 0+x 1-x 2,-x 0-x 1+x 2] i-h)/2| ^
            (Real.log 3/Real.log 2)) ≤ ∑ j,a j*|x j|^(Real.log 3/Real.log 2) := by
  intro w hsum hpos h32 h21 h10 hquarter hhalf
  by_cases hed : w 2+w 3≤7/100
  · have h := HlawkaSchatten.Threshold.critical_scalar_budget_two_small
      hsum hpos h32 h21 h10 hhalf.le hed
    simpa only [HlawkaSchatten.Threshold.ScalarBudget, HlawkaSchatten.Threshold.criticalQ,
      HlawkaSchatten.Threshold.signCenters, HlawkaSchatten.Threshold.moment] using h
  · exact HlawkaSchatten.LpThreshold.sorted_critical_scalar_budget_away_from_two_small_weights w hsum hpos h32 h21 h10 hquarter hhalf (lt_of_not_ge hed)

#print axioms HlawkaSchatten.Threshold.critical_scalar_budget_two_small
#print axioms solution
