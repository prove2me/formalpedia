-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.positive_width_critical_regular_zero_weight_shell_variation_chart_0
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T14:23:11.510154+00:00
-- url     : https://prove2.me/submissions/9e2b06b7-cdf7-429c-b174-2445e4446811

import Theorems.hex_ab.hex_81.Thm_HlawkaSchatten_LpThreshold_positive_width_critical_regular_zero_weight_shell_variation_chart_0_skew_region_1011
import Theorems.hex_60.hex_83.Thm_HlawkaSchatten_LpThreshold_positive_width_critical_regular_zero_weight_shell_variation_chart_0_skew_region_111001
import Theorems.hex_e8.hex_c2.Thm_HlawkaSchatten_LpThreshold_positive_width_critical_regular_zero_weight_shell_variation_chart_0_skew_region_0
import Theorems.hex_a6.hex_27.Thm_HlawkaSchatten_LpThreshold_positive_width_critical_regular_zero_weight_shell_variation_chart_0_skew_region_1111
import Theorems.hex_0d.hex_ed.Thm_HlawkaSchatten_LpThreshold_positive_width_critical_regular_zero_weight_shell_variation_chart_0_skew_region_1100011
import Theorems.hex_9b.hex_43.Thm_HlawkaSchatten_LpThreshold_positive_width_critical_regular_zero_weight_shell_variation_chart_0_skew_region_100
import Theorems.hex_3b.hex_d6.Thm_HlawkaSchatten_LpThreshold_positive_width_critical_regular_zero_weight_shell_variation_chart_0_skew_region_1110000
import Theorems.hex_7e.hex_49.Thm_HlawkaSchatten_LpThreshold_positive_width_critical_regular_zero_weight_shell_variation_chart_0_skew_region_1010
import Theorems.hex_8f.hex_7b.Thm_HlawkaSchatten_LpThreshold_positive_width_critical_regular_zero_weight_shell_variation_chart_0_skew_region_1110001
import Theorems.hex_85.hex_62.Thm_HlawkaSchatten_LpThreshold_positive_width_critical_regular_zero_weight_shell_variation_chart_0_skew_region_11101
import Theorems.hex_13.hex_82.Thm_HlawkaSchatten_LpThreshold_positive_width_critical_regular_zero_weight_shell_variation_chart_0_skew_region_1100010
import Theorems.hex_b2.hex_34.Thm_HlawkaSchatten_LpThreshold_positive_width_critical_regular_zero_weight_shell_variation_chart_0_skew_region_1101
import Theorems.hex_70.hex_a4.Thm_HlawkaSchatten_LpThreshold_positive_width_critical_regular_zero_weight_shell_variation_chart_0_skew_region_110000
import Theorems.hex_5b.hex_b3.Thm_HlawkaSchatten_LpThreshold_positive_width_critical_regular_zero_weight_shell_variation_chart_0_skew_region_11001
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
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
open scoped BigOperators Topology
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 15000000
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


end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold
open Set Filter
open scoped BigOperators Topology
set_option autoImplicit false
def faceWeights (a b : ℝ) : Fin 3 → ℝ := ![a,b,1-a-b]
def faceDirection (a b : ℝ) : Fin 3 → ℝ := ![a,b,-a-b]

def faceCentered (u : Fin 3 → ℝ) (i : Fin 3) : ℝ := 3*u i-1
def faceQuadratic (u : Fin 3 → ℝ) : ℝ := ∑ i,(faceCentered u i)^2
def faceQuadraticSlope (u du : Fin 3 → ℝ) : ℝ := 6*(∑ i,faceCentered u i*du i)

noncomputable def cubicFaceBudget (c1 c3 c2 : ℝ) (u : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  1/3+(c1+c3*faceQuadratic u)*faceCentered u i+c2*((faceCentered u i)^2-faceQuadratic u/3)

noncomputable def cubicFaceSlope (c1 c3 c2 : ℝ) (u du : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  (c1+c3*faceQuadratic u)*(3*du i)+c3*faceQuadraticSlope u du*faceCentered u i+
    c2*(6*faceCentered u i*du i-faceQuadraticSlope u du/3)

theorem cubicFaceBudget_mass {u : Fin 3 → ℝ} (hu : ∑ i,u i=1) (c1 c3 c2 : ℝ) :
    ∑ i,cubicFaceBudget c1 c3 c2 u i=1 := by
  have hZ : ∑ i,faceCentered u i=0 := by
    simp [Fin.sum_univ_three,faceCentered] at hu ⊢
    linarith only [hu]
  unfold cubicFaceBudget
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,hZ,mul_zero,add_zero]
  change (∑ _ : Fin 3,(1:ℝ)/3)+c2*((∑ i,(faceCentered u i)^2)-(∑ _ : Fin 3,faceQuadratic u/3))=1
  simp only [Fin.sum_univ_three,faceQuadratic]
  ring

theorem cubicFaceBudget_continuous (c1 c3 c2 : ℝ) : Continuous (cubicFaceBudget c1 c3 c2) := by
  apply continuous_pi
  intro i
  simp only [cubicFaceBudget,faceQuadratic,faceCentered]
  fun_prop

theorem hasDerivAt_cubicFaceBudget {u : ℝ → Fin 3 → ℝ} {du : Fin 3 → ℝ} {s : ℝ}
    (hu : ∀ i,HasDerivAt (fun t => u t i) (du i) s) (c1 c3 c2 : ℝ) (i : Fin 3) :
    HasDerivAt (fun t => cubicFaceBudget c1 c3 c2 (u t) i)
      (cubicFaceSlope c1 c3 c2 (u s) du i) s := by
  have hZ (j : Fin 3) : HasDerivAt (fun t => faceCentered (u t) j) (3*du j) s := by
    unfold faceCentered
    exact ((hu j).const_mul 3).sub_const 1
  have hQ : HasDerivAt (fun t => faceQuadratic (u t)) (faceQuadraticSlope (u s) du) s := by
    unfold faceQuadratic faceQuadraticSlope
    rw [Finset.mul_sum]
    apply HasDerivAt.fun_sum (u:=Finset.univ)
    intro j _
    convert (hZ j).pow 2 using 1 <;> first | rfl | simp <;> ring
  have h := (((hQ.const_mul c3).const_add c1).mul (hZ i)).const_add ((1:ℝ)/3)
  have h' := (((hZ i).pow 2).sub (hQ.div_const 3)).const_mul c2
  convert h.add h' using 1 <;> first | rfl | unfold cubicFaceSlope; simp; ring

noncomputable def variationR (q : ℝ) : ℝ := 1/(q-1)
noncomputable def variationP (q : ℝ) : ℝ := variationR q+1

theorem variationR_gt_one {q : ℝ} (h₁ : 1<q) (h₂ : q<2) : 1<variationR q := by
  unfold variationR
  apply (lt_div_iff₀ (sub_pos.mpr h₁)).mpr
  linarith only [h₂]

theorem variationP_eq {q : ℝ} (hq : 1<q) : q*variationR q=variationP q := by
  unfold variationP variationR
  field_simp [sub_ne_zero.mpr hq.ne']
  ring

noncomputable def firstVariationU (u : Fin 3 → ℝ) (i j : Fin 3) (t : ℝ) : ℝ := t*u i/u j
noncomputable def firstVariationV (u : Fin 3 → ℝ) (i k : Fin 3) (t : ℝ) : ℝ := (1-t)*u i/u k

noncomputable def variationMargin (q c1 c3 c2 : ℝ) (i j k : Fin 3)
    (u : Fin 3 → ℝ) (t : ℝ) : ℝ :=
  let U := firstVariationU u i j t
  let V := firstVariationV u i k t
  let β := cubicFaceBudget c1 c3 c2 u
  β i+β j*U^(variationP q)+β k*V^(variationP q)-moment q (U^(variationR q)+V^(variationR q)-1)
end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold
open Set Filter
open scoped BigOperators Topology
set_option autoImplicit false
def regularZeroFace : Set (Fin 3 → ℝ) :=
  {u | (∑ i,u i)=1 ∧ u 2≤u 1 ∧ u 1≤u 0 ∧ 1/10≤u 2 ∧ u 0≤47/100}
end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold
open Set Filter
open scoped BigOperators Topology
set_option autoImplicit false
theorem seam_hasDerivAt_positive_power {p : ℝ} (hp : 1<p) (x : ℝ) :
    HasDerivAt (fun y : ℝ => (max 0 y)^p) (p*(max 0 x)^(p-1)) x := by
  have hp0 : p≠0 := (zero_lt_one.trans hp).ne'
  have hp1 : p-1≠0 := (sub_pos.mpr hp).ne'
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [max_eq_left h.le,Real.zero_rpow hp1,mul_zero]
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds h] with y hy
    rw [max_eq_left (show y≤0 from hy.le),Real.zero_rpow hp0]
  · rw [max_self,Real.zero_rpow hp1,mul_zero,hasDerivAt_iff_tendsto_slope_left_right]
    have hC : HasDerivAt (fun _ : ℝ => (0:ℝ)) 0 0 := hasDerivAt_const 0 0
    have hP : HasDerivAt (fun y : ℝ => y^p) 0 0 := by
      simpa only [Real.zero_rpow hp1,mul_zero] using
        (Real.hasDerivAt_rpow_const (x:=0) (p:=p) (Or.inr hp.le))
    constructor
    · refine ((hasDerivAt_iff_tendsto_slope_left_right.mp hC).1).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y (hy : y∈Iio (0:ℝ))
      simp [slope_def_field,max_eq_left (show y≤0 from (show y<0 from hy).le),Real.zero_rpow hp0]
    · refine ((hasDerivAt_iff_tendsto_slope_left_right.mp hP).2).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y (hy : y∈Ioi (0:ℝ))
      simp [slope_def_field,max_eq_right (show 0≤y from (show 0<y from hy).le)]
  · rw [max_eq_right h.le]
    apply (Real.hasDerivAt_rpow_const (Or.inr hp.le)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds h] with y hy
    rw [max_eq_right (show 0≤y from hy.le)]

def seamWingSkewX (h τ z : ℝ) : ℝ := 1-h+(1-τ)*z
def seamWingSkewY (h τ z : ℝ) : ℝ := 1-h-τ*z
end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold
open Set Filter
open scoped BigOperators Topology
set_option autoImplicit false
noncomputable def seamSkewMarginWith (q : ℝ) (β : Fin 3 → ℝ) (h τ z : ℝ) : ℝ :=
  let x := max 0 (seamWingSkewX h τ z)
  let y := max 0 (seamWingSkewY h τ z)
  β 0+β 1*y^(variationP q)+β 2*x^(variationP q)-moment q (x^(variationR q)+y^(variationR q)-1)

noncomputable def seamSkewSlopeWith (q : ℝ) (β dβ : Fin 3 → ℝ) (h τ z dh dτ dz : ℝ) : ℝ :=
  let x := max 0 (seamWingSkewX h τ z)
  let y := max 0 (seamWingSkewY h τ z)
  let dx := -dh-dτ*z+(1-τ)*dz
  let dy := -dh-dτ*z-τ*dz
  let J := signedMoment q (x^(variationR q)+y^(variationR q)-1)
  let fx := variationP q*x^(variationR q-1)*(β 2*x-J)
  let fy := variationP q*y^(variationR q-1)*(β 1*y-J)
  dβ 0*(1-x^(variationP q))+dβ 1*(y^(variationP q)-x^(variationP q))+fx*dx+fy*dy

theorem hasDerivAt_seamSkewMarginWith {q : ℝ} (hq : 1<q) (hq₂ : q<2)
    {h τ z : ℝ → ℝ} {dh dτ dz s : ℝ} (hh : HasDerivAt h dh s) (ht : HasDerivAt τ dτ s)
    (hz : HasDerivAt z dz s) {β : ℝ → Fin 3 → ℝ} {dβ : Fin 3 → ℝ}
    (hβ : ∀ i, HasDerivAt (fun v => β v i) (dβ i) s) (hSum : dβ 2= -dβ 0-dβ 1) :
    HasDerivAt (fun v => seamSkewMarginWith q (β v) (h v) (τ v) (z v))
      (seamSkewSlopeWith q (β s) dβ (h s) (τ s) (z s) dh dτ dz) s := by
  let x (v : ℝ) := seamWingSkewX (h v) (τ v) (z v)
  let y (v : ℝ) := seamWingSkewY (h v) (τ v) (z v)
  let X := max 0 (x s)
  let Y := max 0 (y s)
  let dx := -dh-dτ*(z s)+(1-τ s)*dz
  let dy := -dh-dτ*(z s)-τ s*dz
  have hx : HasDerivAt x dx s := by
    convert ((hh.const_sub 1).add ((ht.const_sub 1).mul hz)) using 1 <;>
      first | rfl | simp [dx]; ring
  have hy : HasDerivAt y dy s := by
    convert ((hh.const_sub 1).sub (ht.mul hz)) using 1 <;>
      first | rfl | simp [dy]; ring
  let r := variationR q
  let p := variationP q
  have hr : 1<r := variationR_gt_one hq hq₂
  have hp : 1<p := by change 1<r+1; linarith only [hr]
  have hpEq : q*r=p := variationP_eq hq
  have hXP := (seam_hasDerivAt_positive_power hp (x s)).comp s hx
  have hYP := (seam_hasDerivAt_positive_power hp (y s)).comp s hy
  have hXR := (seam_hasDerivAt_positive_power hr (x s)).comp s hx
  have hYR := (seam_hasDerivAt_positive_power hr (y s)).comp s hy
  have hS := (hXR.add hYR).sub_const (1:ℝ)
  have hM := (hasDerivAt_moment hq (X^r+Y^r-1)).comp s hS
  have H := (((hβ 0).add ((hβ 1).mul hYP)).add ((hβ 2).mul hXP)).sub hM
  have hZ (x : ℝ) (hx : 0≤x) : x^(p-1)=x*x^(r-1) := by
    have H : p-1=(1:ℝ)+(r-1) := by change r+1-1=1+(r-1); ring
    rw [H,Real.rpow_add' hx (by linarith only [hr]),Real.rpow_one]
  convert H using 1 <;> first | rfl | skip
  change _ = dβ 0+(dβ 1*Y^p+β s 1*(p*Y^(p-1)*dy))+(dβ 2*X^p+β s 2*(p*X^(p-1)*dx))-
      q*signedMoment q (X^r+Y^r-1)*(r*X^(r-1)*dx+r*Y^(r-1)*dy)
  rw [hZ X (le_max_left _ _),hZ Y (le_max_left _ _)]
  rw [hSum]
  change dβ 0*(1-X^p)+dβ 1*(Y^p-X^p)+
    p*X^(r-1)*(β s 2*X-signedMoment q (X^r+Y^r-1))*dx+
    p*Y^(r-1)*(β s 1*Y-signedMoment q (X^r+Y^r-1))*dy = _
  linear_combination (X^(r-1)*dx+Y^(r-1)*dy)*signedMoment q (X^r+Y^r-1)*hpEq
end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold
open Set Filter
open scoped BigOperators Topology
set_option autoImplicit false
abbrev FaceBox := Fin 3 → RatInterval

def FaceBox.Contains (b : FaceBox) (v : Fin 3 → ℝ) : Prop := ∀ i,(b i).Contains (v i)
end HlawkaSchatten.Threshold
end

section
open Set
open scoped BigOperators

namespace HlawkaSchatten.Threshold.RegularFaceSkew

set_option autoImplicit false
set_option maxHeartbeats 6000000

noncomputable def weights (h τ : ℝ) : Fin 3 → ℝ := ![1-1/(2-h),(1-τ)/(2-h),τ/(2-h)]

noncomputable def weightSlope (h τ dh dτ : ℝ) : Fin 3 → ℝ :=
  ![-dh/(2-h)^2,(1-τ)*dh/(2-h)^2-dτ/(2-h),τ*dh/(2-h)^2+dτ/(2-h)]

def rawU (h τ d : ℝ) : ℝ := 1-h+τ*d
def rawV (h τ d : ℝ) : ℝ := 1-h-(1-τ)*d

noncomputable def beta (h τ : ℝ) := cubicFaceBudget (-9411/5000) (-3523/10000) (-35747/10000) (weights h τ)

noncomputable def betaSlope (h τ dh dτ : ℝ) :=
  cubicFaceSlope (-9411/5000) (-3523/10000) (-35747/10000) (weights h τ) (weightSlope h τ dh dτ)

noncomputable def margin (q h τ d : ℝ) : ℝ :=
  seamSkewMarginWith q (beta h τ) h τ (-d)

noncomputable def slope (q h τ d dh dτ dd : ℝ) : ℝ :=
  let U := max 0 (rawU h τ d)
  let V := max 0 (rawV h τ d)
  let J := signedMoment q (U^(variationR q)+V^(variationR q)-1)
  let fU := variationP q*U^(variationR q-1)*(beta h τ 1*U-J)
  let fV := variationP q*V^(variationR q-1)*(beta h τ 2*V-J)
  let b := betaSlope h τ dh dτ
  b 0+b 1*U^(variationP q)+b 2*V^(variationP q)-dh*(fU+fV)+dτ*d*(fU+fV)+
    dd*(τ*fU-(1-τ)*fV)

theorem hasDerivAt_weights {h τ : ℝ → ℝ} {dh dτ s : ℝ} (hh : HasDerivAt h dh s)
    (hτ : HasDerivAt τ dτ s) (hne : 2-h s≠0) (i : Fin 3) :
    HasDerivAt (fun v => weights (h v) (τ v) i) (weightSlope (h s) (τ s) dh dτ i) s := by
  have hn := hh.const_sub (2:ℝ)
  fin_cases i
  · have H := ((hasDerivAt_const s (1:ℝ)).div hn hne).const_sub (1:ℝ)
    convert H using 1 <;> first | rfl | simp [weightSlope] <;> ring
  · have H := (hτ.const_sub (1:ℝ)).div hn hne
    convert H using 1 <;> first | rfl | simp [weightSlope] <;> field_simp [hne] <;> ring
  · have H := hτ.div hn hne
    convert H using 1 <;> first | rfl | simp [weightSlope,Matrix.cons_val_two] <;> field_simp [hne] <;> ring

private theorem betaSlope_sum {h τ dh dτ : ℝ} (hne : 2-h≠0) :
    betaSlope h τ dh dτ 2= -betaSlope h τ dh dτ 0-betaSlope h τ dh dτ 1 := by
  let u := weights h τ
  let v := weightSlope h τ dh dτ
  have hu : faceCentered u 0+faceCentered u 1+faceCentered u 2=0 := by
    simp [u,weights,faceCentered,Matrix.cons_val_two]
    field_simp [hne]
    ring
  have hv : v 0+v 1+v 2=0 := by
    simp [v,weightSlope,Matrix.cons_val_two]
    field_simp [hne]
    ring
  change cubicFaceSlope _ _ _ u v 2= -cubicFaceSlope _ _ _ u v 0-cubicFaceSlope _ _ _ u v 1
  simp only [cubicFaceSlope,faceQuadraticSlope,Fin.sum_univ_three]
  rw [show v 2= -v 0-v 1 by linarith only [hv],
      show faceCentered u 2= -faceCentered u 0-faceCentered u 1 by linarith only [hu]]
  ring

theorem margin_eq (q h τ d : ℝ) :
    margin q h τ d =
      beta h τ 0+beta h τ 1*(max 0 (rawU h τ d))^(variationP q)+
        beta h τ 2*(max 0 (rawV h τ d))^(variationP q)-
        moment q ((max 0 (rawU h τ d))^(variationR q)+(max 0 (rawV h τ d))^(variationR q)-1) := by
  have hu : seamWingSkewY h τ (-d)=rawU h τ d := by unfold seamWingSkewY rawU; ring
  have hv : seamWingSkewX h τ (-d)=rawV h τ d := by unfold seamWingSkewX rawV; ring
  rw [margin,seamSkewMarginWith,hu,hv,add_comm ((max 0 (rawV h τ d))^(variationR q))]

theorem hasDerivAt_margin {q : ℝ} (hq : 1<q) (hq₂ : q<2) {h τ d : ℝ → ℝ} {dh dτ dd s : ℝ}
    (hh : HasDerivAt h dh s) (hτ : HasDerivAt τ dτ s) (hd : HasDerivAt d dd s)
    (hne : 2-h s≠0) :
    HasDerivAt (fun t => margin q (h t) (τ t) (d t))
      (slope q (h s) (τ s) (d s) dh dτ dd) s := by
  have H := hasDerivAt_seamSkewMarginWith hq hq₂ hh hτ hd.neg
    (hasDerivAt_cubicFaceBudget (hasDerivAt_weights hh hτ hne)
      (-9411/5000) (-3523/10000) (-35747/10000)) (betaSlope_sum (τ:=τ s) (dh:=dh) (dτ:=dτ) hne)
  change HasDerivAt (fun v => margin q (h v) (τ v) (d v))
    (seamSkewSlopeWith q (beta (h s) (τ s)) (betaSlope (h s) (τ s) dh dτ) (h s) (τ s) (-d s) dh dτ (-dd)) s at H
  convert H using 1
  have hu : seamWingSkewY (h s) (τ s) (-d s)=rawU (h s) (τ s) (d s) := by unfold seamWingSkewY rawU; ring
  have hv : seamWingSkewX (h s) (τ s) (-d s)=rawV (h s) (τ s) (d s) := by unfold seamWingSkewX rawV; ring
  change slope q _ _ _ _ _ _=seamSkewSlopeWith q (beta (h s) (τ s)) (betaSlope (h s) (τ s) dh dτ) _ _ _ _ _ _
  rw [slope,seamSkewSlopeWith,hu,hv,add_comm ((max 0 (rawV (h s) (τ s) (d s)))^(variationR q)),betaSlope_sum hne]
  ring

theorem weightSlope_linear (h τ dh dτ : ℝ) (i : Fin 3) :
    weightSlope h τ dh dτ i=dh*weightSlope h τ 1 0 i+dτ*weightSlope h τ 0 1 i := by
  fin_cases i <;> simp [weightSlope,Matrix.cons_val_two,div_eq_mul_inv] <;> ring

theorem slope_linear (q h τ d dh dτ dd : ℝ) :
    slope q h τ d dh dτ dd=dh*slope q h τ d 1 0 0+dτ*slope q h τ d 0 1 0+
      dd*slope q h τ d 0 0 1 := by
  have hlin (i : Fin 3) : betaSlope h τ dh dτ i=dh*betaSlope h τ 1 0 i+dτ*betaSlope h τ 0 1 i := by
    simp only [betaSlope,cubicFaceSlope,faceQuadraticSlope,Fin.sum_univ_three]
    conv_lhs => simp only [weightSlope_linear h τ dh dτ]
    ring
  have zero (i : Fin 3) : betaSlope h τ 0 0 i=0 := by
    have hw (i : Fin 3) : weightSlope h τ 0 0 i=0 := by fin_cases i <;> simp [weightSlope,Matrix.cons_val_two]
    simp [betaSlope,cubicFaceSlope,faceQuadraticSlope,hw]
  simp only [slope,hlin,zero]
  ring

noncomputable def coordinates (u : Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  ![1-u 0/(1-u 0),u 2/(1-u 0),firstVariationU u 0 1 t-firstVariationV u 0 2 t]

def Domain (v : Fin 3 → ℝ) : Prop :=
  v 0≤v 1 ∧ (1/10)*(2-v 0)≤v 1 ∧ 0≤rawU (v 0) (v 1) (v 2) ∧ 0≤rawV (v 0) (v 1) (v 2)

def rootBox : FaceBox := ![⟨6/53,1/2⟩,⟨3/20,1/2⟩,⟨-6,2⟩]

theorem coordinates_domain (u : Fin 3 → ℝ) (hu : u ∈ regularZeroFace) (t : ℝ) (ht : t∈Icc 0 1) :
    rootBox.Contains (coordinates u t) ∧ Domain (coordinates u t) ∧
      margin criticalQ (coordinates u t 0) (coordinates u t 1) (coordinates u t 2)=
        variationMargin criticalQ (-9411/5000) (-3523/10000) (-35747/10000) 0 1 2 u t := by
  obtain ⟨hs,h21,h10,hl,hh⟩ := hu
  rw [Fin.sum_univ_three] at hs
  have hu0 : 1/3≤u 0 := by linarith only [hs,h21,h10]
  have hu1 : 53/200≤u 1 := by linarith only [hs,h21,hh]
  have h0 : 0<u 0 := by linarith only [hu0]
  have h1 : 0<u 1 := by linarith only [hu1]
  have h2 : 0<u 2 := by linarith only [hl]
  let n : ℝ := 1-u 0
  have hn : 0<n := by dsimp [n]; linarith only [hh]
  let h : ℝ := 1-u 0/n
  let τ : ℝ := u 2/n
  let U : ℝ := firstVariationU u 0 1 t
  let V : ℝ := firstVariationV u 0 2 t
  let d : ℝ := U-V
  have hn' : 2-h=1/n := by dsimp [h]; field_simp [hn.ne']; dsimp [n]; ring
  have huEq : weights h τ=u := by
    funext i
    fin_cases i
    · change 1-1/(2-h)=u 0
      rw [hn',one_div_one_div]; simp [n]
    · change (1-τ)/(2-h)=u 1
      rw [hn',div_div_eq_mul_div]
      dsimp [τ]
      field_simp [hn.ne']
      dsimp [n]
      linarith only [hs]
    · change τ/(2-h)=u 2
      rw [hn']
      dsimp [τ]
      field_simp [hn.ne']
  have hBalance : (1-τ)*U+τ*V=1-h := by
    have hτ' : 1-τ=u 1/n := by
      dsimp [τ]; field_simp [hn.ne']; dsimp [n]; linarith only [hs]
    rw [hτ']
    dsimp [τ,U,V,h,firstVariationU,firstVariationV]
    field_simp [hn.ne',h1.ne',h2.ne']
    ring
  have hU : rawU h τ d=U := by dsimp [rawU,d]; linear_combination -hBalance
  have hV : rawV h τ d=V := by dsimp [rawV,d]; linear_combination -hBalance
  have U0 : 0≤U := div_nonneg (mul_nonneg ht.1 h0.le) h1.le
  have V0 : 0≤V := div_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) h0.le) h2.le
  have hLo : 6/53≤h := by
    dsimp [h]; rw [le_sub_comm,div_le_iff₀ hn]; dsimp [n]; linarith only [hh]
  have hHi : h≤1/2 := by
    dsimp [h]; rw [sub_le_comm,le_div_iff₀ hn]; dsimp [n]; linarith only [hu0]
  have hτLo : (1/10)*(2-h)≤τ := by
    rw [hn',mul_one_div]; exact div_le_div_of_nonneg_right hl hn.le
  have hτHi : τ≤1/2 := by
    dsimp [τ]; rw [div_le_iff₀ hn]; dsimp [n]; linarith only [hs,h21]
  have hτOrd : h≤τ := by
    dsimp [h,τ]
    have H : (1-u 0/n)*n≤u 2 := by rw [sub_mul,one_mul,div_mul_cancel₀ _ hn.ne']; dsimp [n]; linarith only [hs,h10]
    exact (le_div_iff₀ hn).mpr H
  have hUB : U≤2 := by
    apply (div_le_iff₀ h1).mpr
    calc
      t*u 0≤1*u 0 := mul_le_mul_of_nonneg_right ht.2 h0.le
      _≤2*u 1 := by linarith only [hh,hu1]
  have hVB : V≤6 := by
    apply (div_le_iff₀ h2).mpr
    calc
      (1-t)*u 0≤1*u 0 := mul_le_mul_of_nonneg_right (by linarith only [ht.1]) h0.le
      _≤6*u 2 := by linarith only [hh,hl]
  refine ⟨?_,⟨hτOrd,hτLo,hU.symm ▸ U0,hV.symm ▸ V0⟩,?_⟩
  · intro i
    fin_cases i
    · change ((6/53:ℚ):ℝ)≤h ∧ h≤((1/2:ℚ):ℝ)
      push_cast
      exact ⟨hLo,hHi⟩
    · change ((3/20:ℚ):ℝ)≤τ ∧ τ≤((1/2:ℚ):ℝ)
      push_cast
      exact ⟨by linarith only [hHi,hτLo],hτHi⟩
    · change ((-6:ℚ):ℝ)≤d ∧ d≤((2:ℚ):ℝ)
      push_cast
      dsimp [d]
      exact ⟨by linarith only [U0,hVB],by linarith only [V0,hUB]⟩
  · change margin criticalQ h τ d= _
    rw [margin_eq,hU,hV,max_eq_right U0,max_eq_right V0]
    simp only [beta,huEq,variationMargin,U,V]


end HlawkaSchatten.Threshold.RegularFaceSkew
end

open HlawkaSchatten.Threshold HlawkaSchatten.Threshold.RegularFaceSkew

theorem solution :
    ∀ u : Fin 3 → ℝ, (∑ i,u i)=1 → u 2≤u 1 → u 1≤u 0 → 1/10≤u 2 → u 0≤47/100 →
      ∀ t : ℝ, 0≤t → t≤1 →
        let q := Real.log 3/Real.log 2
        let r := 1/(q-1)
        let z := fun l : Fin 3 => 3*u l-1
        let S := ∑ l,z l^2
        let β := fun l : Fin 3 => 1/3+(-9411/5000+(-3523/10000)*S)*z l+
          (-35747/10000)*(z l^2-S/3)
        let U := t*u 0/u 1
        let V := (1-t)*u 0/u 2
        |U^r+V^r-1|^q < β 0+β 1*U^(r+1)+β 2*V^(r+1) := by
  intro u hs h21 h10 hlo hhi t ht₀ ht₁
  obtain ⟨hBox,hDom,hEq⟩ := coordinates_domain u ⟨hs,h21,h10,hlo,hhi⟩ t ⟨ht₀,ht₁⟩
  let h := coordinates u t 0
  let τ := coordinates u t 1
  let d := coordinates u t 2
  obtain ⟨hO,hM,hU,hV⟩ := hDom
  obtain ⟨h₀,h₁⟩ := hBox 0
  obtain ⟨t₀,t₁⟩ := hBox 1
  obtain ⟨d₀,d₁⟩ := hBox 2
  change ((6/53:ℚ):ℝ)≤h at h₀
  change h≤((1/2:ℚ):ℝ) at h₁
  change ((3/20:ℚ):ℝ)≤τ at t₀
  change τ≤((1/2:ℚ):ℝ) at t₁
  change ((-6:ℚ):ℝ)≤d at d₀
  change d≤((2:ℚ):ℝ) at d₁
  push_cast at h₀ h₁ t₀ t₁ d₀ d₁
  have H : 0<margin criticalQ h τ d := by
    rw [margin_eq,max_eq_right (show 0≤rawU h τ d from hU),max_eq_right (show 0≤rawV h τ d from hV)]
    apply sub_pos.mpr
    rcases le_total d (-2:ℝ) with hSplit | hSplit
    · exact HlawkaSchatten.LpThreshold.positive_width_critical_regular_zero_weight_shell_variation_chart_0_skew_region_0 h τ d h₀ h₁ t₀ t₁ d₀ hSplit hO hM hU hV
    · rcases le_total d (0:ℝ) with hSplit1 | hSplit1
      · rcases le_total τ (13/40:ℝ) with hSplit10 | hSplit10
        · exact HlawkaSchatten.LpThreshold.positive_width_critical_regular_zero_weight_shell_variation_chart_0_skew_region_100 h τ d h₀ h₁ t₀ hSplit10 hSplit hSplit1 hO hM hU hV
        · rcases le_total d (-1:ℝ) with hSplit101 | hSplit101
          · exact HlawkaSchatten.LpThreshold.positive_width_critical_regular_zero_weight_shell_variation_chart_0_skew_region_1010 h τ d h₀ h₁ hSplit10 t₁ hSplit hSplit101 hO hM hU hV
          · exact HlawkaSchatten.LpThreshold.positive_width_critical_regular_zero_weight_shell_variation_chart_0_skew_region_1011 h τ d h₀ h₁ hSplit10 t₁ hSplit101 hSplit1 hO hM hU hV
      · rcases le_total τ (13/40:ℝ) with hSplit11 | hSplit11
        · rcases le_total d (1:ℝ) with hSplit110 | hSplit110
          · rcases le_total h (65/212:ℝ) with hSplit1100 | hSplit1100
            · rcases le_total d (1/2:ℝ) with hSplit11000 | hSplit11000
              · exact HlawkaSchatten.LpThreshold.positive_width_critical_regular_zero_weight_shell_variation_chart_0_skew_region_110000 h τ d h₀ hSplit1100 t₀ hSplit11 hSplit1 hSplit11000 hO hM hU hV
              · rcases le_total τ (19/80:ℝ) with hSplit110001 | hSplit110001
                · exact HlawkaSchatten.LpThreshold.positive_width_critical_regular_zero_weight_shell_variation_chart_0_skew_region_1100010 h τ d h₀ hSplit1100 t₀ hSplit110001 hSplit11000 hSplit110 hO hM hU hV
                · exact HlawkaSchatten.LpThreshold.positive_width_critical_regular_zero_weight_shell_variation_chart_0_skew_region_1100011 h τ d h₀ hSplit1100 hSplit110001 hSplit11 hSplit11000 hSplit110 hO hM hU hV
            · exact HlawkaSchatten.LpThreshold.positive_width_critical_regular_zero_weight_shell_variation_chart_0_skew_region_11001 h τ d hSplit1100 h₁ t₀ hSplit11 hSplit1 hSplit110 hO hM hU hV
          · exact HlawkaSchatten.LpThreshold.positive_width_critical_regular_zero_weight_shell_variation_chart_0_skew_region_1101 h τ d h₀ h₁ t₀ hSplit11 hSplit110 d₁ hO hM hU hV
        · rcases le_total h (65/212:ℝ) with hSplit111 | hSplit111
          · rcases le_total d (1:ℝ) with hSplit1110 | hSplit1110
            · rcases le_total d (1/2:ℝ) with hSplit11100 | hSplit11100
              · rcases le_total h (89/424:ℝ) with hSplit111000 | hSplit111000
                · exact HlawkaSchatten.LpThreshold.positive_width_critical_regular_zero_weight_shell_variation_chart_0_skew_region_1110000 h τ d h₀ hSplit111000 hSplit11 t₁ hSplit1 hSplit11100 hO hM hU hV
                · exact HlawkaSchatten.LpThreshold.positive_width_critical_regular_zero_weight_shell_variation_chart_0_skew_region_1110001 h τ d hSplit111000 hSplit111 hSplit11 t₁ hSplit1 hSplit11100 hO hM hU hV
              · exact HlawkaSchatten.LpThreshold.positive_width_critical_regular_zero_weight_shell_variation_chart_0_skew_region_111001 h τ d h₀ hSplit111 hSplit11 t₁ hSplit11100 hSplit1110 hO hM hU hV
            · exact HlawkaSchatten.LpThreshold.positive_width_critical_regular_zero_weight_shell_variation_chart_0_skew_region_11101 h τ d h₀ hSplit111 hSplit11 t₁ hSplit1110 d₁ hO hM hU hV
          · exact HlawkaSchatten.LpThreshold.positive_width_critical_regular_zero_weight_shell_variation_chart_0_skew_region_1111 h τ d hSplit111 h₁ hSplit11 t₁ hSplit1 d₁ hO hM hU hV
  change 0<margin criticalQ (coordinates u t 0) (coordinates u t 1) (coordinates u t 2) at H
  rw [hEq] at H
  exact sub_pos.mp H

#print axioms solution
