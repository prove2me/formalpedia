-- Prove2me | solution 1 for Hlawka310.small_row_band_9
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T16:24:10.306085+00:00
-- url     : https://prove2.me/submissions/642fab66-a02f-41fd-9d3c-af7f2a8c0d5b

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Function
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Module
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Analysis.Convex.Deriv
import Theorems.hex_71.hex_c5.Thm_Hlawka310_small_row_band_9_packet_0_1
import Theorems.hex_65.hex_61.Thm_Hlawka310_small_row_band_9_packet_2_3
import Theorems.hex_93.hex_09.Thm_Hlawka310_small_row_band_9_packet_4_5
import Theorems.hex_e9.hex_4a.Thm_Hlawka310_small_row_band_9_packet_6_7
import Theorems.hex_60.hex_50.Thm_Hlawka310_small_row_band_9_packet_8_9
import Theorems.hex_98.hex_22.Thm_Hlawka310_small_row_band_9_packet_10_11
import Theorems.hex_02.hex_c1.Thm_Hlawka310_small_row_band_9_packet_12_13
import Theorems.hex_aa.hex_9f.Thm_Hlawka310_small_row_band_9_packet_14_15
import Theorems.hex_c1.hex_b2.Thm_Hlawka310_small_row_band_9_packet_16_17_18
import Theorems.hex_b9.hex_4c.Thm_Hlawka310_small_row_band_9_packet_19_20
import Theorems.hex_ef.hex_f8.Thm_Hlawka310_small_row_band_9_packet_21_22
import Theorems.hex_0b.hex_0c.Thm_Hlawka310_small_row_band_9_packet_23_24_25
import Theorems.hex_7f.hex_9d.Thm_Hlawka310_small_row_band_9_packet_26_27_28_29
import Theorems.hex_01.hex_4a.Thm_Hlawka310_small_row_band_9_packet_30_31_32_33_34
import Theorems.hex_9a.hex_3c.Thm_Hlawka310_small_row_band_9_packet_35_36_37_38
import Theorems.hex_9c.hex_86.Thm_Hlawka310_small_row_band_9_packet_39_40

set_option Elab.async false
open scoped BigOperators

section

open scoped BigOperators

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {ι : Type*} [Fintype ι]

noncomputable def signedNormPower (p x : ℝ) : ℝ := |x|^(p-2)*x






end HlawkaSchatten.DiagonalConstruction
end

section

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 1800000







def SmallRowMomentBound (p q k wy wz ww u v w : ℝ) : Prop :=
  |signedNormPower p w-k*(signedNormPower p u+signedNormPower p v)|^q≤
    wy*|u|^p+wz*|v|^p+ww*|w|^p





end HlawkaSchatten.DiagonalConstruction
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

open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

structure RatInterval where
  lo : ℚ
  hi : ℚ

def RatInterval.Contains (I : RatInterval) (x : ℝ) : Prop := (I.lo:ℝ)≤x ∧ x≤(I.hi:ℝ)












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

open scoped BigOperators
open HlawkaSchatten.Threshold

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 2500000

structure NormRatioTriangle where
  a : Fin 3 → ℚ
  b : Fin 3 → ℚ

def NormRatioTriangle.Contains (P : NormRatioTriangle) (a b : ℝ) : Prop :=
  ∃ weight : Fin 3 → ℝ, (∀ i,0≤weight i) ∧ (∑ i,weight i)=1 ∧
    a=∑ i,weight i*(P.a i:ℝ) ∧ b=∑ i,weight i*(P.b i:ℝ)


structure SmallRowTriangleParameters where
  exponents : RatInterval
  triangle : NormRatioTriangle
  wy : ℚ
  wz : ℚ
  ww : ℚ











end HlawkaSchatten.DiagonalConstruction
end

section

open scoped BigOperators

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false

def NormRatioTriangle.replaceByMidpoint (P : NormRatioTriangle) (i j : Fin 3) : NormRatioTriangle :=
  ⟨fun k => if k=i then (P.a i+P.a j)/2 else P.a k,
   fun k => if k=i then (P.b i+P.b j)/2 else P.b k⟩

private def midpointWeights (w : Fin 3 → ℝ) (i j : Fin 3) : Fin 3 → ℝ :=
  fun k => if k=i then 2*w i else if k=j then w j-w i else w k

private theorem midpointWeights_sum (w x : Fin 3 → ℝ) {i j : Fin 3} (hij : i≠j) :
    (∑ k,midpointWeights w i j k*(if k=i then (x i+x j)/2 else x k))=∑ k,w k*x k := by
  have h (k : Fin 3) :
      midpointWeights w i j k*(if k=i then (x i+x j)/2 else x k) =
        w k*x k+(if k=i then w i*x j else 0)-(if k=j then w i*x j else 0) := by
    by_cases hi : k=i
    · subst k
      simp [midpointWeights,hij]
      ring
    · by_cases hj : k=j
      · subst k
        simp [midpointWeights,hi]
        ring
      · simp [midpointWeights,hi,hj]
  simp_rw [h,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  simp

theorem NormRatioTriangle.contains_midpoint_branch {P : NormRatioTriangle} {a b : ℝ}
    (i j : Fin 3) (hij : i≠j) (h : P.Contains a b) :
    (P.replaceByMidpoint i j).Contains a b ∨ (P.replaceByMidpoint j i).Contains a b := by
  obtain ⟨w,hw,hs,ha,hb⟩ := h
  have branch {i' j' : Fin 3} (hne : i'≠j') (hij' : w i'≤w j') :
      (P.replaceByMidpoint i' j').Contains a b := by
    refine ⟨midpointWeights w i' j',?_,?_,?_,?_⟩
    · intro k
      by_cases hk : k=i'
      · simp only [midpointWeights,if_pos hk]
        exact mul_nonneg (by norm_num) (hw i')
      · by_cases hk' : k=j'
        · simp only [midpointWeights,if_neg hk,if_pos hk',sub_nonneg.mpr hij']
        · simpa [midpointWeights,hk,hk'] using hw k
    · have H := midpointWeights_sum w (fun _ => 1) hne
      norm_num at H
      exact H.trans hs
    · rw [ha]
      have H := midpointWeights_sum w (fun k => (P.a k:ℝ)) hne
      simpa only [NormRatioTriangle.replaceByMidpoint,apply_ite Rat.cast,Rat.cast_div,
        Rat.cast_add,Rat.cast_ofNat] using H.symm
    · rw [hb]
      have H := midpointWeights_sum w (fun k => (P.b k:ℝ)) hne
      simpa only [NormRatioTriangle.replaceByMidpoint,apply_ite Rat.cast,Rat.cast_div,
        Rat.cast_add,Rat.cast_ofNat] using H.symm
  rcases le_total (w i) (w j) with hL | hR
  · exact Or.inl (branch hij hL)
  · exact Or.inr (branch hij.symm hR)

def NormRatioTriangle.orderedCorner (lowerSum upper : ℚ) : NormRatioTriangle :=
  ⟨![lowerSum-upper,lowerSum/2,upper],![upper,lowerSum/2,upper]⟩



end HlawkaSchatten.DiagonalConstruction
end

section

open HlawkaSchatten

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 2500000

local notation "k₀" => (112769/100000:ℝ)
local notation "q₀" => (401523/500000:ℝ)
local notation "r₀" => (19/500:ℝ)
local notation "strain" => (2*k₀-1+1/50)
local notation "dual(" p ")" => (1+1/(p-1:ℝ))

def smallRow310Ratios : NormRatioTriangle :=
  .orderedCorner (232871063/200761500) (519/500)

def SmallRow310MomentCertificate (p a b : ℝ) : Prop :=
  ∃ wy wz ww : ℝ, wy+wz+ww≤strain^dual(p) ∧
    ∀ u v : ℝ, SmallRowMomentBound p dual(p) k₀ wy wz ww u v (a*u+b*v)

variable {ι : Type*} [Fintype ι]




end HlawkaSchatten.DiagonalConstruction
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false

def NormRatioTriangle.SameVertices (P Q : NormRatioTriangle) : Prop :=
  (∀ i, P.a i=Q.a i) ∧ (∀ i, P.b i=Q.b i)

instance (P Q : NormRatioTriangle) : Decidable (P.SameVertices Q) := by
  unfold NormRatioTriangle.SameVertices
  infer_instance

private theorem NormRatioTriangle.contains_of_sameVertices {P Q : NormRatioTriangle} {a b : ℝ}
    (agree : P.SameVertices Q) (h : P.Contains a b) : Q.Contains a b := by
  obtain ⟨w,hn,hs,ha,hb⟩ := h
  exact ⟨w,hn,hs,by simpa only [←agree.1] using ha,by simpa only [←agree.2] using hb⟩

inductive NormRatioPartition (n : ℕ) where
  | leaf (index : Fin n)
  | split (i j : Fin 3) (left right : NormRatioPartition n)

def NormRatioPartition.check {n : ℕ} (triangles : Fin n → SmallRowTriangleParameters) :
    NormRatioPartition n → NormRatioTriangle → Bool
  | .leaf i, P => decide (P.SameVertices (triangles i).triangle)
  | .split i j left right, P =>
      decide (i≠j) && (left.check triangles (P.replaceByMidpoint i j) &&
        right.check triangles (P.replaceByMidpoint j i))

theorem NormRatioPartition.cover {n : ℕ} (triangles : Fin n → SmallRowTriangleParameters)
    (tree : NormRatioPartition n) {P : NormRatioTriangle} {a b : ℝ} (checked : tree.check triangles P=true)
    (h : P.Contains a b) : ∃ i, (triangles i).triangle.Contains a b := by
  induction tree generalizing P with
  | leaf i =>
    exact ⟨i,NormRatioTriangle.contains_of_sameVertices (of_decide_eq_true checked) h⟩
  | split i j left right ihL ihR =>
    have hChecked := Bool.and_eq_true_iff.mp checked
    have hBranches := Bool.and_eq_true_iff.mp hChecked.2
    rcases P.contains_midpoint_branch i j (of_decide_eq_true hChecked.1) h with hL | hR
    · exact ihL hBranches.1 hL
    · exact ihR hBranches.2 hR

private def strainPower : PowerIntervalCertificate :=
  powerIntervalFromScaled (63769/50000) (14244840910429,14320038143589)

theorem small_row_310_weight_threshold {p : ℝ} (hpL : (31/10:ℝ)≤p) (hpU : p≤16/5) :
    (178/125:ℝ)≤(63769/50000:ℝ)^(1+1/(p-1:ℝ)) := by
  have hp : 0<p-1 := by linarith only [hpL]
  have hL := one_div_le_one_div_of_le hp (show p-1≤(11/5:ℝ) by linarith only [hpU])
  have hU := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<21/10)
    (show (21/10:ℝ)≤p-1 by linarith only [hpL])
  have lo : ((16/11:ℚ):ℝ)≤1+1/(p-1) := by
    push_cast
    linarith only [hL]
  have hi : 1+1/(p-1)≤((31/21:ℚ):ℝ) := by
    push_cast
    linarith only [hU]
  have hPow := PowerIntervalCertificate.sound (c := strainPower) (x := 63769/50000)
    (by decide +kernel) (by decide +kernel) lo hi
  have hLow : (178/125:ℝ)≤(strainPower.values.lo:ℝ) := by
    simpa using Rat.cast_mono (K := ℝ) (show (178/125:ℚ)≤strainPower.values.lo by decide +kernel)
  simpa using hLow.trans hPow.1

theorem SmallRow310MomentCertificate.of_weight_bound {D : SmallRowTriangleParameters} {p a b : ℝ}
    (hpL : (31/10:ℝ)≤p) (hpU : p≤16/5) (hWeights : D.wy+D.wz+D.ww≤178/125)
    (hMoment : ∀ u v : ℝ, SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      D.wy D.wz D.ww u v (a*u+b*v)) : SmallRow310MomentCertificate p a b := by
  have hW : (D.wy:ℝ)+D.wz+D.ww≤178/125 := by
    simpa using Rat.cast_mono (K := ℝ) hWeights
  have hBase : (2*(112769/100000:ℝ)-1+1/50)=63769/50000 := by norm_num
  refine ⟨D.wy,D.wz,D.ww,?_,hMoment⟩
  rw [hBase]
  exact hW.trans (small_row_310_weight_threshold hpL hpU)


end HlawkaSchatten.DiagonalConstruction
end

open scoped BigOperators
open HlawkaSchatten.Threshold

namespace HlawkaSchatten.DiagonalConstruction

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000
set_option Elab.async false

private def band9Triangles : Fin 41 → SmallRowTriangleParameters := ![
  ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(3150337181/3212184000:ℚ),(6484584173/6424368000:ℚ),(519/500:ℚ)],![(519/500:ℚ),(6484584173/6424368000:ℚ),(519/500:ℚ)]⟩,(4557910273129/8000000000000:ℚ),(4020246273129/8000000000000:ℚ),(161/500:ℚ)⟩,
  ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(3150337181/3212184000:ℚ),(3150337181/3212184000:ℚ),(6484584173/6424368000:ℚ)],![(519/500:ℚ),(3150337181/3212184000:ℚ),(6484584173/6424368000:ℚ)]⟩,(4613627273129/8000000000000:ℚ),(4285059273129/8000000000000:ℚ),(27907/100000:ℚ)⟩,
  ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(2038921517/2141456000:ℚ),(3150337181/3212184000:ℚ),(3150337181/3212184000:ℚ)],![(6484584173/6424368000:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)]⟩,(4737353273129/8000000000000:ℚ),(4215561273129/8000000000000:ℚ),(55413/200000:ℚ)⟩,
  ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(296642737/321218400:ℚ),(2038921517/2141456000:ℚ),(3150337181/3212184000:ℚ)],![(519/500:ℚ),(6484584173/6424368000:ℚ),(519/500:ℚ)]⟩,(5242626273129/8000000000000:ℚ),(3675962273129/8000000000000:ℚ),(279797/1000000:ℚ)⟩,
  ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(296642737/321218400:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)],![(3150337181/3212184000:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)]⟩,(4865408273129/8000000000000:ℚ),(4569224273129/8000000000000:ℚ),(44607/200000:ℚ)⟩,
  ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(296642737/321218400:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)],![(519/500:ℚ),(3150337181/3212184000:ℚ),(3150337181/3212184000:ℚ)]⟩,(5180327273129/8000000000000:ℚ),(4187575273129/8000000000000:ℚ),(45787/200000:ℚ)⟩,
  ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(927505853/1070728000:ℚ),(296642737/321218400:ℚ),(296642737/321218400:ℚ)],![(3150337181/3212184000:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)]⟩,(5534009273129/8000000000000:ℚ),(3831921273129/8000000000000:ℚ),(2883/12500:ℚ)⟩,
  ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(5748944929/6424368000:ℚ),(296642737/321218400:ℚ),(296642737/321218400:ℚ)],![(2038921517/2141456000:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)]⟩,(5148299273129/8000000000000:ℚ),(4665619273129/8000000000000:ℚ),(21413/125000:ℚ)⟩,
  ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(927505853/1070728000:ℚ),(5748944929/6424368000:ℚ),(296642737/321218400:ℚ)],![(3150337181/3212184000:ℚ),(2038921517/2141456000:ℚ),(3150337181/3212184000:ℚ)]⟩,(5615893273129/8000000000000:ℚ),(4163709273129/8000000000000:ℚ),(87161/500000:ℚ)⟩,
  ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(927505853/1070728000:ℚ),(927505853/1070728000:ℚ),(296642737/321218400:ℚ)],![(519/500:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)]⟩,(5809432273129/8000000000000:ℚ),(3510992273129/8000000000000:ℚ),(234231/1000000:ℚ)⟩,
  ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(649651937/803046000:ℚ),(927505853/1070728000:ℚ),(927505853/1070728000:ℚ)],![(519/500:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)]⟩,(6296042273129/8000000000000:ℚ),(3471634273129/8000000000000:ℚ),(185089/1000000:ℚ)⟩,
  ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(927505853/1070728000:ℚ),(927505853/1070728000:ℚ),(296642737/321218400:ℚ)],![(296642737/321218400:ℚ),(927505853/1070728000:ℚ),(296642737/321218400:ℚ)]⟩,(5316575273129/8000000000000:ℚ),(5063799273129/8000000000000:ℚ),(52701/500000:ℚ)⟩,
  ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(649651937/803046000:ℚ),(927505853/1070728000:ℚ),(927505853/1070728000:ℚ)],![(296642737/321218400:ℚ),(927505853/1070728000:ℚ),(296642737/321218400:ℚ)]⟩,(5911418273129/8000000000000:ℚ),(5062090273129/8000000000000:ℚ),(8919/250000:ℚ)⟩,
  ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(649651937/803046000:ℚ),(649651937/803046000:ℚ),(927505853/1070728000:ℚ)],![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(927505853/1070728000:ℚ)]⟩,(5977917273129/8000000000000:ℚ),(5570565273129/8000000000000:ℚ),(-4769/125000:ℚ)⟩,
  ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(927505853/1070728000:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)],![(3150337181/3212184000:ℚ),(296642737/321218400:ℚ),(296642737/321218400:ℚ)]⟩,(5851526273129/8000000000000:ℚ),(4556198273129/8000000000000:ℚ),(54197/500000:ℚ)⟩,
  ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(649651937/803046000:ℚ),(649651937/803046000:ℚ),(927505853/1070728000:ℚ)],![(519/500:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)]⟩,(6274194273129/8000000000000:ℚ),(3969962273129/8000000000000:ℚ),(127877/1000000:ℚ)⟩,
  ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(2414697937/3212184000:ℚ),(649651937/803046000:ℚ),(649651937/803046000:ℚ)],![(3150337181/3212184000:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)]⟩,(6740032273129/8000000000000:ℚ),(3295048273129/8000000000000:ℚ),(144383/1000000:ℚ)⟩,
  ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(2414697937/3212184000:ℚ),(649651937/803046000:ℚ),(649651937/803046000:ℚ)],![(3150337181/3212184000:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)]⟩,(6673413273129/8000000000000:ℚ),(4105461273129/8000000000000:ℚ),(57927/1000000:ℚ)⟩,
  ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(371798021/535364000:ℚ),(649651937/803046000:ℚ),(2414697937/3212184000:ℚ)],![(296642737/321218400:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)]⟩,(7044103273129/8000000000000:ℚ),(4208263273129/8000000000000:ℚ),(-2377/1000000:ℚ)⟩,
  ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(2414697937/3212184000:ℚ),(649651937/803046000:ℚ),(649651937/803046000:ℚ)],![(927505853/1070728000:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)]⟩,(6231047273129/8000000000000:ℚ),(5448423273129/8000000000000:ℚ),(-8933/200000:ℚ)⟩,
  ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(371798021/535364000:ℚ),(2414697937/3212184000:ℚ),(649651937/803046000:ℚ)],![(296642737/321218400:ℚ),(927505853/1070728000:ℚ),(296642737/321218400:ℚ)]⟩,(6953753273129/8000000000000:ℚ),(4599449273129/8000000000000:ℚ),(-32213/1000000:ℚ)⟩,
  ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(371798021/535364000:ℚ),(2414697937/3212184000:ℚ),(649651937/803046000:ℚ)],![(519/500:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)]⟩,(7262174273129/8000000000000:ℚ),(2819190273129/8000000000000:ℚ),(29631/200000:ℚ)⟩,
  ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(371798021/535364000:ℚ),(371798021/535364000:ℚ),(2414697937/3212184000:ℚ)],![(519/500:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)]⟩,(7333014273129/8000000000000:ℚ),(3606134273129/8000000000000:ℚ),(9083/250000:ℚ)⟩,
  ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(409375663/642436800:ℚ),(371798021/535364000:ℚ),(371798021/535364000:ℚ)],![(3150337181/3212184000:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)]⟩,(7527935273129/8000000000000:ℚ),(3498583273129/8000000000000:ℚ),(8473/250000:ℚ)⟩,
  ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(232871063/401523000:ℚ),(409375663/642436800:ℚ),(371798021/535364000:ℚ)],![(519/500:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)]⟩,(8164996273129/8000000000000:ℚ),(2462564273129/8000000000000:ℚ),(36257/500000:ℚ)⟩,
  ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(371798021/535364000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)],![(649651937/803046000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)]⟩,(6742091273129/8000000000000:ℚ),(6464091273129/8000000000000:ℚ),(-237793/1000000:ℚ)⟩,
  ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(232871063/401523000:ℚ),(371798021/535364000:ℚ),(371798021/535364000:ℚ)],![(649651937/803046000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)]⟩,(7904588273129/8000000000000:ℚ),(6827972273129/8000000000000:ℚ),(-442761/1000000:ℚ)⟩,
  ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(232871063/401523000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)],![(649651937/803046000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)]⟩,(8157661273129/8000000000000:ℚ),(7856365273129/8000000000000:ℚ),(-618169/1000000:ℚ)⟩,
  ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(371798021/535364000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)],![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(649651937/803046000:ℚ)]⟩,(7093356273129/8000000000000:ℚ),(5727244273129/8000000000000:ℚ),(-98639/500000:ℚ)⟩,
  ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(371798021/535364000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)],![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(649651937/803046000:ℚ)]⟩,(7627763273129/8000000000000:ℚ),(5244555273129/8000000000000:ℚ),(-19423/100000:ℚ)⟩,
  ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(232871063/401523000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)],![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)]⟩,(7857030273129/8000000000000:ℚ),(4905878273129/8000000000000:ℚ),(-45763/250000:ℚ)⟩,
  ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(232871063/401523000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)],![(519/500:ℚ),(296642737/321218400:ℚ),(296642737/321218400:ℚ)]⟩,(8081458273129/8000000000000:ℚ),(3786586273129/8000000000000:ℚ),(-75139/1000000:ℚ)⟩,
  ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(747574441/1606092000:ℚ),(232871063/401523000:ℚ),(232871063/401523000:ℚ)],![(296642737/321218400:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)]⟩,(8530536273129/8000000000000:ℚ),(3206536273129/8000000000000:ℚ),(-679/12500:ℚ)⟩,
  ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(747574441/1606092000:ℚ),(232871063/401523000:ℚ),(232871063/401523000:ℚ)],![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)]⟩,(8649513273129/8000000000000:ℚ),(5323497273129/8000000000000:ℚ),(-341737/1000000:ℚ)⟩,
  ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(18788821/53536400:ℚ),(232871063/401523000:ℚ),(747574441/1606092000:ℚ)],![(649651937/803046000:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)]⟩,(9260103273129/8000000000000:ℚ),(5836351273129/8000000000000:ℚ),(-123913/250000:ℚ)⟩,
  ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(18788821/53536400:ℚ),(232871063/401523000:ℚ),(232871063/401523000:ℚ)],![(649651937/803046000:ℚ),(232871063/401523000:ℚ),(649651937/803046000:ℚ)]⟩,(9017676273129/8000000000000:ℚ),(7537428273129/8000000000000:ℚ),(-657123/1000000:ℚ)⟩,
  ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(747574441/1606092000:ℚ),(747574441/1606092000:ℚ),(232871063/401523000:ℚ)],![(519/500:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)]⟩,(8731520273129/8000000000000:ℚ),(2760056273129/8000000000000:ℚ),(-30037/1000000:ℚ)⟩,
  ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(18788821/53536400:ℚ),(747574441/1606092000:ℚ),(747574441/1606092000:ℚ)],![(519/500:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)]⟩,(9193514273129/8000000000000:ℚ),(3164050273129/8000000000000:ℚ),(-137679/1000000:ℚ)⟩,
  ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(18788821/53536400:ℚ),(18788821/53536400:ℚ),(747574441/1606092000:ℚ)],![(519/500:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)]⟩,(9165913273129/8000000000000:ℚ),(4787417273129/8000000000000:ℚ),(-334649/1000000:ℚ)⟩,
  ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(379754819/1606092000:ℚ),(18788821/53536400:ℚ),(18788821/53536400:ℚ)],![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(519/500:ℚ)]⟩,(9348070273129/8000000000000:ℚ),(4688102273129/8000000000000:ℚ),(-84091/250000:ℚ)⟩,
  ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(12240313/100380750:ℚ),(379754819/1606092000:ℚ),(18788821/53536400:ℚ)],![(519/500:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)]⟩,(9766245273129/8000000000000:ℚ),(3019781273129/8000000000000:ℚ),(-198019/1000000:ℚ)⟩]

private def band9Partition : NormRatioPartition 41 := .split 0 2 (.split 1 2 (.split 0 2 (.split 1 2 (.split 0 2 (.split 1 2 (.split 0 2 (.split 1 2 (.leaf 0) (.leaf 1)) (.split 0 1 (.leaf 2) (.leaf 3))) (.split 0 1 (.leaf 4) (.leaf 5))) (.split 0 1 (.split 1 2 (.leaf 6) (.split 0 1 (.leaf 7) (.leaf 8))) (.split 0 2 (.leaf 9) (.leaf 10)))) (.split 0 1 (.split 1 2 (.split 0 2 (.leaf 11) (.leaf 12)) (.leaf 13)) (.split 0 2 (.leaf 14) (.leaf 15)))) (.split 0 1 (.split 1 2 (.split 0 2 (.split 1 2 (.leaf 16) (.leaf 17)) (.leaf 18)) (.split 0 1 (.leaf 19) (.leaf 20))) (.split 0 2 (.split 1 2 (.leaf 21) (.leaf 22)) (.split 0 1 (.leaf 23) (.leaf 24))))) (.split 0 1 (.split 1 2 (.split 0 2 (.leaf 25) (.leaf 26)) (.leaf 27)) (.split 0 2 (.split 1 2 (.leaf 28) (.leaf 29)) (.split 0 1 (.leaf 30) (.leaf 31))))) (.split 0 1 (.split 1 2 (.split 0 2 (.split 1 2 (.leaf 32) (.leaf 33)) (.leaf 34)) (.leaf 35)) (.split 0 2 (.split 1 2 (.split 0 2 (.leaf 36) (.leaf 37)) (.leaf 38)) (.split 0 1 (.leaf 39) (.leaf 40))))

private theorem band9PartitionChecked :
    band9Partition.check band9Triangles smallRow310Ratios=true := by
  decide +kernel

private theorem band9Moment (p a b : ℝ) (hpL : (((319/100:ℚ)):ℝ)≤p) (hpU : p≤(((16/5:ℚ)):ℝ))
    (h : smallRow310Ratios.Contains a b) : SmallRow310MomentCertificate p a b := by
  have low : (31/10:ℝ)≤p := (show (31/10:ℝ)≤(((319/100:ℚ)):ℝ) by norm_num).trans hpL
  have high : p≤(16/5:ℝ) := hpU.trans (show (((16/5:ℚ)):ℝ)≤(16/5:ℝ) by norm_num)
  have hP : 2<p := (show (2:ℝ)<31/10 by norm_num).trans_le low
  obtain ⟨i,hIndex⟩ := band9Partition.cover band9Triangles band9PartitionChecked h
  fin_cases i
  · exact SmallRow310MomentCertificate.of_weight_bound
      (D := band9Triangles 0) low high (by decide +kernel)
      (fun u v => Hlawka310.small_row_band_9_packet_0_1.1 p a b u v hpL hpU hP hIndex)
  · exact SmallRow310MomentCertificate.of_weight_bound
      (D := band9Triangles 1) low high (by decide +kernel)
      (fun u v => Hlawka310.small_row_band_9_packet_0_1.2 p a b u v hpL hpU hP hIndex)
  · exact SmallRow310MomentCertificate.of_weight_bound
      (D := band9Triangles 2) low high (by decide +kernel)
      (fun u v => Hlawka310.small_row_band_9_packet_2_3.1 p a b u v hpL hpU hP hIndex)
  · exact SmallRow310MomentCertificate.of_weight_bound
      (D := band9Triangles 3) low high (by decide +kernel)
      (fun u v => Hlawka310.small_row_band_9_packet_2_3.2 p a b u v hpL hpU hP hIndex)
  · exact SmallRow310MomentCertificate.of_weight_bound
      (D := band9Triangles 4) low high (by decide +kernel)
      (fun u v => Hlawka310.small_row_band_9_packet_4_5.1 p a b u v hpL hpU hP hIndex)
  · exact SmallRow310MomentCertificate.of_weight_bound
      (D := band9Triangles 5) low high (by decide +kernel)
      (fun u v => Hlawka310.small_row_band_9_packet_4_5.2 p a b u v hpL hpU hP hIndex)
  · exact SmallRow310MomentCertificate.of_weight_bound
      (D := band9Triangles 6) low high (by decide +kernel)
      (fun u v => Hlawka310.small_row_band_9_packet_6_7.1 p a b u v hpL hpU hP hIndex)
  · exact SmallRow310MomentCertificate.of_weight_bound
      (D := band9Triangles 7) low high (by decide +kernel)
      (fun u v => Hlawka310.small_row_band_9_packet_6_7.2 p a b u v hpL hpU hP hIndex)
  · exact SmallRow310MomentCertificate.of_weight_bound
      (D := band9Triangles 8) low high (by decide +kernel)
      (fun u v => Hlawka310.small_row_band_9_packet_8_9.1 p a b u v hpL hpU hP hIndex)
  · exact SmallRow310MomentCertificate.of_weight_bound
      (D := band9Triangles 9) low high (by decide +kernel)
      (fun u v => Hlawka310.small_row_band_9_packet_8_9.2 p a b u v hpL hpU hP hIndex)
  · exact SmallRow310MomentCertificate.of_weight_bound
      (D := band9Triangles 10) low high (by decide +kernel)
      (fun u v => Hlawka310.small_row_band_9_packet_10_11.1 p a b u v hpL hpU hP hIndex)
  · exact SmallRow310MomentCertificate.of_weight_bound
      (D := band9Triangles 11) low high (by decide +kernel)
      (fun u v => Hlawka310.small_row_band_9_packet_10_11.2 p a b u v hpL hpU hP hIndex)
  · exact SmallRow310MomentCertificate.of_weight_bound
      (D := band9Triangles 12) low high (by decide +kernel)
      (fun u v => Hlawka310.small_row_band_9_packet_12_13.1 p a b u v hpL hpU hP hIndex)
  · exact SmallRow310MomentCertificate.of_weight_bound
      (D := band9Triangles 13) low high (by decide +kernel)
      (fun u v => Hlawka310.small_row_band_9_packet_12_13.2 p a b u v hpL hpU hP hIndex)
  · exact SmallRow310MomentCertificate.of_weight_bound
      (D := band9Triangles 14) low high (by decide +kernel)
      (fun u v => Hlawka310.small_row_band_9_packet_14_15.1 p a b u v hpL hpU hP hIndex)
  · exact SmallRow310MomentCertificate.of_weight_bound
      (D := band9Triangles 15) low high (by decide +kernel)
      (fun u v => Hlawka310.small_row_band_9_packet_14_15.2 p a b u v hpL hpU hP hIndex)
  · exact SmallRow310MomentCertificate.of_weight_bound
      (D := band9Triangles 16) low high (by decide +kernel)
      (fun u v => Hlawka310.small_row_band_9_packet_16_17_18.1 p a b u v hpL hpU hP hIndex)
  · exact SmallRow310MomentCertificate.of_weight_bound
      (D := band9Triangles 17) low high (by decide +kernel)
      (fun u v => Hlawka310.small_row_band_9_packet_16_17_18.2.1 p a b u v hpL hpU hP hIndex)
  · exact SmallRow310MomentCertificate.of_weight_bound
      (D := band9Triangles 18) low high (by decide +kernel)
      (fun u v => Hlawka310.small_row_band_9_packet_16_17_18.2.2 p a b u v hpL hpU hP hIndex)
  · exact SmallRow310MomentCertificate.of_weight_bound
      (D := band9Triangles 19) low high (by decide +kernel)
      (fun u v => Hlawka310.small_row_band_9_packet_19_20.1 p a b u v hpL hpU hP hIndex)
  · exact SmallRow310MomentCertificate.of_weight_bound
      (D := band9Triangles 20) low high (by decide +kernel)
      (fun u v => Hlawka310.small_row_band_9_packet_19_20.2 p a b u v hpL hpU hP hIndex)
  · exact SmallRow310MomentCertificate.of_weight_bound
      (D := band9Triangles 21) low high (by decide +kernel)
      (fun u v => Hlawka310.small_row_band_9_packet_21_22.1 p a b u v hpL hpU hP hIndex)
  · exact SmallRow310MomentCertificate.of_weight_bound
      (D := band9Triangles 22) low high (by decide +kernel)
      (fun u v => Hlawka310.small_row_band_9_packet_21_22.2 p a b u v hpL hpU hP hIndex)
  · exact SmallRow310MomentCertificate.of_weight_bound
      (D := band9Triangles 23) low high (by decide +kernel)
      (fun u v => Hlawka310.small_row_band_9_packet_23_24_25.1 p a b u v hpL hpU hP hIndex)
  · exact SmallRow310MomentCertificate.of_weight_bound
      (D := band9Triangles 24) low high (by decide +kernel)
      (fun u v => Hlawka310.small_row_band_9_packet_23_24_25.2.1 p a b u v hpL hpU hP hIndex)
  · exact SmallRow310MomentCertificate.of_weight_bound
      (D := band9Triangles 25) low high (by decide +kernel)
      (fun u v => Hlawka310.small_row_band_9_packet_23_24_25.2.2 p a b u v hpL hpU hP hIndex)
  · exact SmallRow310MomentCertificate.of_weight_bound
      (D := band9Triangles 26) low high (by decide +kernel)
      (fun u v => Hlawka310.small_row_band_9_packet_26_27_28_29.1 p a b u v hpL hpU hP hIndex)
  · exact SmallRow310MomentCertificate.of_weight_bound
      (D := band9Triangles 27) low high (by decide +kernel)
      (fun u v => Hlawka310.small_row_band_9_packet_26_27_28_29.2.1 p a b u v hpL hpU hP hIndex)
  · exact SmallRow310MomentCertificate.of_weight_bound
      (D := band9Triangles 28) low high (by decide +kernel)
      (fun u v => Hlawka310.small_row_band_9_packet_26_27_28_29.2.2.1 p a b u v hpL hpU hP hIndex)
  · exact SmallRow310MomentCertificate.of_weight_bound
      (D := band9Triangles 29) low high (by decide +kernel)
      (fun u v => Hlawka310.small_row_band_9_packet_26_27_28_29.2.2.2 p a b u v hpL hpU hP hIndex)
  · exact SmallRow310MomentCertificate.of_weight_bound
      (D := band9Triangles 30) low high (by decide +kernel)
      (fun u v => Hlawka310.small_row_band_9_packet_30_31_32_33_34.1 p a b u v hpL hpU hP hIndex)
  · exact SmallRow310MomentCertificate.of_weight_bound
      (D := band9Triangles 31) low high (by decide +kernel)
      (fun u v => Hlawka310.small_row_band_9_packet_30_31_32_33_34.2.1 p a b u v hpL hpU hP hIndex)
  · exact SmallRow310MomentCertificate.of_weight_bound
      (D := band9Triangles 32) low high (by decide +kernel)
      (fun u v => Hlawka310.small_row_band_9_packet_30_31_32_33_34.2.2.1 p a b u v hpL hpU hP hIndex)
  · exact SmallRow310MomentCertificate.of_weight_bound
      (D := band9Triangles 33) low high (by decide +kernel)
      (fun u v => Hlawka310.small_row_band_9_packet_30_31_32_33_34.2.2.2.1 p a b u v hpL hpU hP hIndex)
  · exact SmallRow310MomentCertificate.of_weight_bound
      (D := band9Triangles 34) low high (by decide +kernel)
      (fun u v => Hlawka310.small_row_band_9_packet_30_31_32_33_34.2.2.2.2 p a b u v hpL hpU hP hIndex)
  · exact SmallRow310MomentCertificate.of_weight_bound
      (D := band9Triangles 35) low high (by decide +kernel)
      (fun u v => Hlawka310.small_row_band_9_packet_35_36_37_38.1 p a b u v hpL hpU hP hIndex)
  · exact SmallRow310MomentCertificate.of_weight_bound
      (D := band9Triangles 36) low high (by decide +kernel)
      (fun u v => Hlawka310.small_row_band_9_packet_35_36_37_38.2.1 p a b u v hpL hpU hP hIndex)
  · exact SmallRow310MomentCertificate.of_weight_bound
      (D := band9Triangles 37) low high (by decide +kernel)
      (fun u v => Hlawka310.small_row_band_9_packet_35_36_37_38.2.2.1 p a b u v hpL hpU hP hIndex)
  · exact SmallRow310MomentCertificate.of_weight_bound
      (D := band9Triangles 38) low high (by decide +kernel)
      (fun u v => Hlawka310.small_row_band_9_packet_35_36_37_38.2.2.2 p a b u v hpL hpU hP hIndex)
  · exact SmallRow310MomentCertificate.of_weight_bound
      (D := band9Triangles 39) low high (by decide +kernel)
      (fun u v => Hlawka310.small_row_band_9_packet_39_40.1 p a b u v hpL hpU hP hIndex)
  · exact SmallRow310MomentCertificate.of_weight_bound
      (D := band9Triangles 40) low high (by decide +kernel)
      (fun u v => Hlawka310.small_row_band_9_packet_39_40.2 p a b u v hpL hpU hP hIndex)

end HlawkaSchatten.DiagonalConstruction

theorem solution :
  ∀ p a b : ℝ, (((319/100:ℚ)):ℝ)≤p → p≤(((16/5:ℚ)):ℝ) →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(232871063/200761500:ℚ)-(519/500:ℚ),(232871063/200761500:ℚ)/2,(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(232871063/200761500:ℚ)/2,(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    ∃ wy wz ww : ℝ, wy+wz+ww≤(2*(112769/100000:ℝ)-1+1/50)^(1+1/(p-1)) ∧
      ∀ u v : ℝ,
        let pow (x : ℝ) := |x|^(p-2)*x
        let t := a*u+b*v
        |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
          wy*|u|^p+wz*|v|^p+ww*|t|^p :=
  HlawkaSchatten.DiagonalConstruction.band9Moment

#print axioms solution
