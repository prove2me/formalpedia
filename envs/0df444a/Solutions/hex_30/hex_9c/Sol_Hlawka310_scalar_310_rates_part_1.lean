-- Prove2me | solution 1 for Hlawka310.scalar_310_rates_part_1
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T13:47:57.053053+00:00
-- url     : https://prove2.me/submissions/fce5becd-e2e9-4eef-96b0-4933781c7aef

import Definitions.hex_2f.hex_03.Def_Hlawka310ClippedReplayCore
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_0b.hex_49.Def_HlawkaSchatten_DiagonalConstruction_ScalarBounds
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_a5.hex_4e.Def_HlawkaSchatten_DiagonalConstruction_Coordinates
import Definitions.hex_db.hex_77.Def_HlawkaSchatten_DiagonalConstruction_Normalization
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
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
import Definitions.hex_40.hex_83.Def_HlawkaSchatten_DiagonalConstruction_Localization
import Definitions.hex_da.hex_a2.Def_HlawkaSchatten_DiagonalConstruction_NormHessian
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Definitions.hex_ee.hex_94.Def_HlawkaSchatten_DiagonalConstruction_BoxGeometry
import Definitions.hex_da.hex_95.Def_HlawkaSchatten_DiagonalConstruction_BoxCoordinates
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.GCongr
import Definitions.hex_14.hex_9c.Def_HlawkaSchatten_DiagonalConstruction_BoxConvexity
import Definitions.hex_67.hex_a4.Def_HlawkaSchatten_DiagonalConstruction_BoxHessian
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Module
import Definitions.hex_f6.hex_24.Def_Hlawka310RealMissionGeometry

set_option Elab.async false
open scoped BigOperators
section

open HlawkaSchatten.DiagonalConstruction

namespace HlawkaSchatten.MiddlePrimal









noncomputable def cyclicExponentRateA (p t : ℝ) : ℝ :=
  p * (t ^ p * Real.log t) / (t ^ p + 2) - Real.log (t ^ p + 2)

noncomputable def cyclicExponentRateB (p t : ℝ) : ℝ :=
  p * (2 * (|1-t| ^ p * Real.log |1-t|) + 2 ^ p * Real.log 2) /
    (2 * |1-t| ^ p + 2 ^ p) - Real.log (2 * |1-t| ^ p + 2 ^ p)

noncomputable def normalizedCyclicB (p t : ℝ) : ℝ := cyclicB p t / cyclicA p t

noncomputable def normalizedCyclicC (p t : ℝ) : ℝ := (3:ℝ)^(1/p)*|2-t|/3/cyclicA p t

noncomputable def scaledCyclicExponentRate (p t : ℝ) : ℝ :=
  let b := normalizedCyclicB p t
  let c := normalizedCyclicC p t
  let u := cyclicExponentRateA p t
  let v := cyclicExponentRateB p t
  (c*(Real.log 3+u)*(2-b)+(1-c)*b*(v-u))/(2-b)^2




noncomputable def scaledEnvelopeExponentRate (p q s : ℝ) : ℝ :=
  let M := (1+q^p)/2
  let m := scalarEnvelopeRoot p q
  let rate := (p*(q^p*Real.log q)-s*q^(p-1))/(2*M)-Real.log M
  (s*(1-m)+(1-q)*m*rate)/(2*(1-m)^2)




end HlawkaSchatten.MiddlePrimal
end

section

open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false


private theorem logScale_pos : 0<logScale := by decide

private theorem logScale_real_pos : 0<(logScale:ℝ) := by exact_mod_cast logScale_pos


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


theorem normalizedLogBounds_sound (a b : ℕ) (hb : 0<b) (hba : b≤a) (hab : a≤2*b) :
    logScaled (normalizedLogBounds a b).1≤Real.log ((a:ℝ)/b) ∧
      Real.log ((a:ℝ)/b)≤logScaled (normalizedLogBounds a b).2 :=
  normalizedLogBoundsWithTerms_sound 22 a b hb hba hab


end HlawkaSchatten.Threshold
end

section

namespace HlawkaSchatten.Threshold

set_option autoImplicit false






private theorem exact_log_two_bounds : normalizedLogBounds 2 1=logTwoIntegerBounds := by
  decide +kernel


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








end HlawkaSchatten.Threshold
end

section

open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false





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



theorem RatInterval.contains_add {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) : (a.add b).Contains (x+y) := by
  simp only [RatInterval.add,RatInterval.Contains,Rat.cast_add]
  exact ⟨add_le_add ha.1 hb.1,add_le_add ha.2 hb.2⟩

theorem RatInterval.contains_sub {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) : (a.sub b).Contains (x-y) := by
  simp only [RatInterval.sub,RatInterval.Contains,Rat.cast_sub]
  exact ⟨sub_le_sub ha.1 hb.2,sub_le_sub ha.2 hb.1⟩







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


theorem RatInterval.contains_divPos {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) (hn : 0<b.lo) :
    (a.divPos b).Contains (x/y) := by
  simpa only [RatInterval.divPos,div_eq_mul_inv,one_mul] using
    RatInterval.contains_mul ha (RatInterval.contains_reciprocal hb hn)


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

namespace HlawkaSchatten.Threshold

theorem RatInterval.contains_log_of_witnesses {a out : RatInterval} {x : ℝ}
    (h : a.Contains x) (wLo wHi : LogWitness) (hLo : wLo.Valid a.lo) (hHi : wHi.Valid a.hi)
    (bLo : out.lo ≤ (wLo.bounds.1:ℚ)/logScale)
    (bHi : (wHi.bounds.2:ℚ)/logScale ≤ out.hi) : out.Contains (Real.log x) := by
  have hPos : 0<x := (LogWitness.real_pos hLo).trans_le h.1
  have hlo : (out.lo:ℝ) ≤ (wLo.bounds.1:ℝ)/logScale := by exact_mod_cast bLo
  have hhi : (wHi.bounds.2:ℝ)/logScale ≤ (out.hi:ℝ) := by exact_mod_cast bHi
  exact ⟨hlo.trans ((LogWitness.sound hLo).1.trans (Real.log_le_log (LogWitness.real_pos hLo) h.1)),
    (Real.log_le_log hPos h.2).trans ((LogWitness.sound hHi).2.trans hhi)⟩

end HlawkaSchatten.Threshold
end

section
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold Set

namespace HlawkaSchatten.MiddlePrimal

set_option maxHeartbeats 14000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem lower310RateCell11 (p : ℝ) (ha : (1003/320 : ℝ)≤p) (hb : p≤(251/80 : ℝ)) :
    0<affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p ∧ normalizedCyclicB p (3393/4000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p)<1 ∧
    (33/10 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p) (3 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) := by
  have hpI : (⟨(1003/320:ℚ), (251/80:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (3393/4000 : ℝ)
  have h6 : (⟨(3393/4000:ℚ), (3393/4000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3393/4000:ℚ)
  let v8 : ℝ := (607/4000 : ℝ)
  have h8 : (⟨(607/4000:ℚ), (607/4000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (607/4000:ℚ)
  let v10 : ℝ := (4607/4000 : ℝ)
  have h10 : (⟨(4607/4000:ℚ), (4607/4000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4607/4000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(80/251:ℚ), (320/1003:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (401523/500000 : ℝ)
  have h14 : (⟨(401523/500000:ℚ), (401523/500000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (401523/500000:ℚ)
  let v16 : ℝ := (10/31 : ℝ)
  have h16 : (⟨(10/31:ℚ), (10/31:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (10/31:ℚ)
  let v18 : ℝ := v16 - v12
  have h18 : (⟨(110/31093:ℚ), (30/7781:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h12) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(106133213263/10000000000000:ℚ), (115666366791/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 - v20
  have h22 : (⟨(7914793633209/10000000000000:ℚ), (7924326786737/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(186463425581/312500000000:ℚ), (5969899220627/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3393/4000:ℚ) (5966829618592,5969899220627)) (right:=powerIntervalFromScaled (3393/4000:ℚ) (5966829618592,5969899220627)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ p
  have h26 : (⟨(13482216591/5000000000000:ℚ), (27123783443/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (607/4000:ℚ) (26964433182,27123783443)) (right:=powerIntervalFromScaled (607/4000:ℚ) (26964433182,27123783443)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v2 ^ p
  have h28 : (⟨(21952344087087/2500000000000:ℚ), (87999785062259/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (87809376348348,87999785062259)) (right:=powerIntervalFromScaled (2:ℚ) (87809376348348,87999785062259)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v22 ^ p
  have h30 : (⟨(4801249021377/10000000000000:ℚ), (602865196863/1250000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7914793633209/10000000000000:ℚ) (4801249021377,4804758988601)) (right:=powerIntervalFromScaled (7924326786737/10000000000000:ℚ) (4819416468792,4822921574904)) h22 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 + v2
  have h32 : (⟨(811463425581/312500000000:ℚ), (25969899220627/10000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h2) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v2 * v26
  have h34 : (⟨(13482216591/2500000000000:ℚ), (27123783443/5000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 + v28
  have h36 : (⟨(10982913151839/1250000000000:ℚ), (17610806525829/2000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_add h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 + v30
  have h38 : (⟨(14801249021377/10000000000000:ℚ), (1852865196863/1250000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v38 / v2
  have h40 : (⟨(231269515959/312500000000:ℚ), (1852865196863/2500000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v32 ^ v12
  have h42 : (⟨(13554569046991/10000000000000:ℚ), (542367646007/400000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (811463425581/312500000000:ℚ) (13554569046991,13558679807409)) (right:=powerIntervalFromScaled (25969899220627/10000000000000:ℚ) (13555079725567,13559191150175)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v36 ^ v12
  have h44 : (⟨(1249381780397/625000000000:ℚ), (20017761636267/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (10982913151839/1250000000000:ℚ) (19990108486352,20003918038029)) (right:=powerIntervalFromScaled (17610806525829/2000000000000:ℚ) (20003928744080,20017761636267)) h36 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v40 ^ v12
  have h46 : (⟨(9084290323067/10000000000000:ℚ), (1136174645681/1250000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (231269515959/312500000000:ℚ) (9084290323067,9085159330471)) (right:=powerIntervalFromScaled (1852865196863/2500000000000:ℚ) (9088531978432,9089397165448)) h40 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v42
  have h48 : (⟨(921427957287/625000000000:ℚ), (2953655194329/2000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 ^ v12
  have h50 : (⟨(567715185077/400000000000:ℚ), (3549458834889/2500000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14192879626925,14197835339556)) (right:=powerIntervalFromScaled (3:ℚ) (14192879626925,14197835339556)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v50 * v10
  have h52 : (⟨(1634664911031/1000000000000:ℚ), (8176178426167/5000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h50 h10) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 / v4
  have h54 : (⟨(544888303677/1000000000000:ℚ), (1090157123489/2000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h52 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v42
  have h56 : (⟨(4018590029759/10000000000000:ℚ), (4021364012791/10000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v48
  have h58 : (⟨(1046344805671/2000000000000:ℚ), (328572042713/625000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v0 - v46
  have h60 : (⟨(113825354319/1250000000000:ℚ), (915709676933/10000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h46) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := Real.log v6
  have h62 : (⟨(-822899376589/5000000000000:ℚ), (-1645798753177/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_log_of_witnesses h6 ⟨3393, 2000, -1⟩ ⟨3393, 2000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v24 * v62
  have h64 : (⟨(-982525269391/10000000000000:ℚ), (-982020074669/10000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h24 h62) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := p * v64
  have h66 : (⟨(-616534606543/2000000000000:ℚ), (-153900958577/500000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 / v32
  have h68 : (⟨(-47486321249/400000000000:ℚ), (-1185225689707/10000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h32 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := Real.log v32
  have h70 : (⟨(477117423311/500000000000:ℚ), (4771765260329/5000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_log_of_witnesses h32 ⟨811463425581, 625000000000, 1⟩ ⟨25969899220627, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 - v70
  have h72 : (⟨(-10730688551883/10000000000000:ℚ), (-10727574155927/10000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h68 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := Real.log v8
  have h74 : (⟨(-9427604245213/5000000000000:ℚ), (-754208339617/400000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_log_of_witnesses h8 ⟨607, 500, -3⟩ ⟨607, 500, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v26 * v74
  have h76 : (⟨(-51142459187/10000000000000:ℚ), (-50842000947/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v2 * v76
  have h78 : (⟨(-51142459187/5000000000000:ℚ), (-50842000947/5000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := Real.log v2
  have h80 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v28 * v80
  have h82 : (⟨(3043241082129/500000000000:ℚ), (60996802905791/10000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v78 + v82
  have h84 : (⟨(30381268362103/5000000000000:ℚ), (60895118903897/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_add h78 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := p * v84
  have h86 : (⟨(190452576044933/10000000000000:ℚ), (191058435560977/10000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := v86 / v36
  have h88 : (⟨(10814528895403/5000000000000:ℚ), (2718120424307/1250000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h86 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := Real.log v36
  have h90 : (⟨(10865985819763/5000000000000:ℚ), (21753655402083/10000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_log_of_witnesses h36 ⟨10982913151839, 10000000000000, 3⟩ ⟨17610806525829, 16000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := v88 - v90
  have h92 : (⟨(-124597611277/10000000000000:ℚ), (1299175493/1000000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h88 h90) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := Real.log v4
  have h94 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := v94 + v72
  have h96 : (⟨(127717167399/5000000000000:ℚ), (51709746151/2000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_of_endpoints (RatInterval.contains_add h94 h72) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v56 * v96
  have h98 : (⟨(102648587107/10000000000000:ℚ), (51985928071/5000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h56 h96) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v98 * v58
  have h100 : (⟨(13425726991/2500000000000:ℚ), (13664898063/2500000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h98 h58) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v0 - v56
  have h102 : (⟨(5978635987209/10000000000000:ℚ), (5981409970241/10000000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h56) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v102 * v48
  have h104 : (⟨(881421175209/1000000000000:ℚ), (8833511314007/10000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h102 h48) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v92 - v72
  have h106 : (⟨(212059530893/200000000000:ℚ), (10743680306813/10000000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h92 h72) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v104 * v106
  have h108 : (⟨(4672844023349/5000000000000:ℚ), (9490442154431/10000000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h106) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v100 + v108
  have h110 : (⟨(4699695477331/5000000000000:ℚ), (9545101746683/10000000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_add h100 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v58 * v58
  have h112 : (⟨(1368546815443/5000000000000:ℚ), (2763765433667/10000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h58) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v110 / v112
  have h114 : (⟨(34009365773819/10000000000000:ℚ), (8718282084849/2500000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h110 h112 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := Real.log v22
  have h116 : (⟨(-1169257364371/5000000000000:ℚ), (-2326477248847/10000000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_log_of_witnesses h22 ⟨7914793633209, 5000000000000, -1⟩ ⟨7924326786737, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := v30 * v116
  have h118 : (⟨(-1127847313849/10000000000000:ℚ), (-279249915357/2500000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h116) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := p * v118
  have h120 : (⟨(-1769310473601/5000000000000:ℚ), (-875273953447/2500000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p - v0
  have h122 : (⟨(683/320:ℚ), (171/80:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := v22 ^ v122
  have h124 : (⟨(6066170823749/10000000000000:ℚ), (6086222469997/10000000000000:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7914793633209/10000000000000:ℚ) (6066170823749,6070605515778)) (right:=powerIntervalFromScaled (7924326786737/10000000000000:ℚ) (6081799247425,6086222469997)) h22 h122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v4 * v124
  have h126 : (⟨(18198512471247/10000000000000:ℚ), (18258667409991/10000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h124) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v120 - v126
  have h128 : (⟨(-21797288357193/10000000000000:ℚ), (-4339921657007/2000000000000:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h120 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v2 * v40
  have h130 : (⟨(231269515959/156250000000:ℚ), (1852865196863/1250000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h40) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v128 / v130
  have h132 : (⟨(-7363327353561/5000000000000:ℚ), (-14639224916209/10000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h128 h130 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := Real.log v40
  have h134 : (⟨(-3010207030087/10000000000000:ℚ), (-299557535807/1000000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_log_of_witnesses h40 ⟨231269515959, 156250000000, -1⟩ ⟨1852865196863, 1250000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := v132 - v134
  have h136 : (⟨(-2932769837263/2500000000000:ℚ), (-5814508943061/5000000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h132 h134) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v4 * v60
  have h138 : (⟨(341476062957/1250000000000:ℚ), (2747129030799/10000000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h60) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v0 - v22
  have h140 : (⟨(2075673213263/10000000000000:ℚ), (2085206366791/10000000000000:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h22) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v140 * v46
  have h142 : (⟨(1885601808509/10000000000000:ℚ), (1895326883969/10000000000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h140 h46) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v136
  have h144 : (⟨(-277927875853/1250000000000:ℚ), (-87710788629/400000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h136) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v138 + v144
  have h146 : (⟨(1985880847/39062500000:ℚ), (277179657537/5000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_add h138 h144) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v60 * v60
  have h148 : (⟨(82919752229/10000000000000:ℚ), (83852421243/10000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v2 * v148
  have h150 : (⟨(82919752229/5000000000000:ℚ), (83852421243/5000000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h148) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v146 / v150
  have h152 : (⟨(15157150184093/5000000000000:ℚ), (33427458486793/10000000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h146 h150 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h22Lo : (7914793633209/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  have h48Hi : v48≤(2953655194329/2000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h46Hi : v46≤(1136174645681/1250000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.2
  have h114Lo : (34009365773819/10000000000000 : ℝ)≤v114 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h114.1
  have h152Hi : v152≤(33427458486793/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h152.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(7914793633209/10000000000000 : ℝ)).trans_le h22Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (2953655194329/2000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h46Hi.trans_lt (by norm_num : (1136174645681/1250000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (33/10 : ℝ)≤(34009365773819/10000000000000 : ℝ)).trans h114Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h152Hi.trans ((by norm_num : (33427458486793/10000000000000 : ℝ)≤(34009365773819/10000000000000 : ℝ)).trans h114Lo))
theorem lower310RateCell12 (p : ℝ) (ha : (251/80 : ℝ)≤p) (hb : p≤(201/64 : ℝ)) :
    0<affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p ∧ normalizedCyclicB p (3393/4000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p)<1 ∧
    (33/10 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p) (3 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) := by
  have hpI : (⟨(251/80:ℚ), (201/64:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (3393/4000 : ℝ)
  have h6 : (⟨(3393/4000:ℚ), (3393/4000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3393/4000:ℚ)
  let v8 : ℝ := (607/4000 : ℝ)
  have h8 : (⟨(607/4000:ℚ), (607/4000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (607/4000:ℚ)
  let v10 : ℝ := (4607/4000 : ℝ)
  have h10 : (⟨(4607/4000:ℚ), (4607/4000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4607/4000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(64/201:ℚ), (80/251:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (401523/500000 : ℝ)
  have h14 : (⟨(401523/500000:ℚ), (401523/500000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (401523/500000:ℚ)
  let v16 : ℝ := (10/31 : ℝ)
  have h16 : (⟨(10/31:ℚ), (10/31:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (10/31:ℚ)
  let v18 : ℝ := v16 - v12
  have h18 : (⟨(30/7781:ℚ), (26/6231:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h12) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(11566636679/1000000000000:ℚ), (125180548869/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 - v20
  have h22 : (⟨(7905279451131/10000000000000:ℚ), (791479363321/1000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(5963761594887/10000000000000:ℚ), (1193365923719/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3393/4000:ℚ) (5963761594887,5966829618595)) (right:=powerIntervalFromScaled (3393/4000:ℚ) (5963761594887,5966829618595)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ p
  have h26 : (⟨(5361203819/2000000000000:ℚ), (5392886637/2000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (607/4000:ℚ) (26806019095,26964433185)) (right:=powerIntervalFromScaled (607/4000:ℚ) (26806019095,26964433185)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v2 ^ p
  have h28 : (⟨(5499986566391/625000000000:ℚ), (88190606664629/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (87999785062256,88190606664629)) (right:=powerIntervalFromScaled (2:ℚ) (87999785062256,88190606664629)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v22 ^ p
  have h30 : (⟨(18670516189/39062500000:ℚ), (2400624510691/5000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7905279451131/10000000000000:ℚ) (4779652144384,4783164301816)) (right:=powerIntervalFromScaled (791479363321/1000000000000:ℚ) (4797741618255,4801249021382)) h22 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 + v2
  have h32 : (⟨(25963761594887/10000000000000:ℚ), (5193365923719/2000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h2) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v2 * v26
  have h34 : (⟨(5361203819/1000000000000:ℚ), (5392886637/1000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 + v28
  have h36 : (⟨(44026698550223/5000000000000:ℚ), (88244535530999/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_add h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 + v30
  have h38 : (⟨(57733016189/39062500000:ℚ), (7400624510691/5000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v38 / v2
  have h40 : (⟨(57733016189/78125000000:ℚ), (7400624510691/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v32 ^ v12
  have h42 : (⟨(6774978957453/5000000000000:ℚ), (2710913809399/2000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (25963761594887/10000000000000:ℚ) (13549957914906,13554058589902)) (right:=powerIntervalFromScaled (5193365923719/2000000000000:ℚ) (13550467709790,13554569046995)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v36 ^ v12
  have h44 : (⟨(2498760871369/1250000000000:ℚ), (20017712390413/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44026698550223/5000000000000:ℚ) (19990086970952,20003882727057)) (right:=powerIntervalFromScaled (88244535530999/10000000000000:ℚ) (20003893340510,20017712390413)) h36 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v40 ^ v12
  have h46 : (⟨(1816186417161/2000000000000:ℚ), (4543013345693/5000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (57733016189/78125000000:ℚ) (9080932085805,9081803248784)) (right:=powerIntervalFromScaled (7400624510691/10000000000000:ℚ) (9085159330469,9086026691386)) h40 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v42
  have h48 : (⟨(1843482343633/1250000000000:ℚ), (14773265360767/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 ^ v12
  have h50 : (⟨(1418793550103/1000000000000:ℚ), (887054976683/625000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14187935501030,14192879626928)) (right:=powerIntervalFromScaled (3:ℚ) (14187935501030,14192879626928)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v50 * v10
  have h52 : (⟨(16340954713311/10000000000000:ℚ), (3269329822063/2000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h50 h10) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 / v4
  have h54 : (⟨(5446984904437/10000000000000:ℚ), (1362220759193/2500000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h52 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v42
  have h56 : (⟨(251160000253/625000000000:ℚ), (804265676837/2000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v48
  have h58 : (⟨(5226734639233/10000000000000:ℚ), (656517656367/1250000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v0 - v46
  have h60 : (⟨(456986654307/5000000000000:ℚ), (183813582839/2000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h46) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := Real.log v6
  have h62 : (⟨(-822899376589/5000000000000:ℚ), (-1645798753177/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_log_of_witnesses h6 ⟨3393, 2000, -1⟩ ⟨3393, 2000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v24 * v62
  have h64 : (⟨(-982020074671/10000000000000:ℚ), (-98151513971/1000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h24 h62) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := p * v64
  have h66 : (⟨(-1542078398507/5000000000000:ℚ), (-76987593771/250000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 / v32
  have h68 : (⟨(-1187869787567/10000000000000:ℚ), (-1185937519547/10000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h32 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := Real.log v32
  have h70 : (⟨(4770583439969/5000000000000:ℚ), (4771174233111/5000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_log_of_witnesses h32 ⟨25963761594887, 20000000000000, 1⟩ ⟨5193365923719, 4000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 - v70
  have h72 : (⟨(-10730218253789/10000000000000:ℚ), (-2145420879897/2000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h68 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := Real.log v8
  have h74 : (⟨(-9427604245213/5000000000000:ℚ), (-754208339617/400000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_log_of_witnesses h8 ⟨607, 500, -3⟩ ⟨607, 500, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v26 * v74
  have h76 : (⟨(-50842000953/10000000000000:ℚ), (-50543307883/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v2 * v76
  have h78 : (⟨(-50842000953/5000000000000:ℚ), (-50543307883/5000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := Real.log v2
  have h80 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v28 * v80
  have h82 : (⟨(60996802905779/10000000000000:ℚ), (7641133795183/1250000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v78 + v82
  have h84 : (⟨(60895118903873/10000000000000:ℚ), (30513991872849/5000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_add h78 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := p * v84
  have h86 : (⟨(191058435560901/10000000000000:ℚ), (191666011451333/10000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := v86 / v36
  have h88 : (⟨(2706377715221/1250000000000:ℚ), (21767020667323/10000000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h86 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := Real.log v36
  have h90 : (⟨(21753583226967/10000000000000:ℚ), (2721908350717/1250000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_log_of_witnesses h36 ⟨44026698550223, 40000000000000, 3⟩ ⟨88244535530999, 80000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := v88 - v90
  have h92 : (⟨(-1941329437/156250000000:ℚ), (3359360089/2500000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h88 h90) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := Real.log v4
  have h94 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := v94 + v72
  have h96 : (⟨(63976158223/2500000000000:ℚ), (259018487197/10000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_of_endpoints (RatInterval.contains_add h94 h72) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v56 * v96
  have h98 : (⟨(102836812259/10000000000000:ℚ), (5207991973/500000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h56 h96) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v98 * v58
  have h100 : (⟨(26875036441/5000000000000:ℚ), (6838277369/1250000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h98 h58) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v0 - v56
  have h102 : (⟨(1195734323163/2000000000000:ℚ), (373839999747/625000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h56) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v102 * v48
  have h104 : (⟨(8817260449707/10000000000000:ℚ), (8836540029971/10000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h102 h48) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v92 - v72
  have h106 : (⟨(10602859315517/10000000000000:ℚ), (2148731138829/2000000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h92 h72) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v104 * v106
  have h108 : (⟨(9348817209651/10000000000000:ℚ), (4746837180477/5000000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h106) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v100 + v108
  have h110 : (⟨(9402567282533/10000000000000:ℚ), (4774190289953/5000000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_add h100 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v58 * v58
  have h112 : (⟨(546375099779/2000000000000:ℚ), (2758498771979/10000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h58) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v110 / v112
  have h114 : (⟨(8521453206763/2500000000000:ℚ), (34951741335827/10000000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h110 h112 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := Real.log v22
  have h116 : (⟨(-587635679427/2500000000000:ℚ), (-2338514728739/10000000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_log_of_witnesses h22 ⟨7905279451131, 5000000000000, -1⟩ ⟨791479363321, 500000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := v30 * v116
  have h118 : (⟨(-141069261539/1250000000000:ℚ), (-1117728693789/10000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h116) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := p * v118
  have h120 : (⟨(-443045649521/1250000000000:ℚ), (-1753436888381/5000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p - v0
  have h122 : (⟨(171/80:ℚ), (137/64:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := v22 ^ v122
  have h124 : (⟨(6046152035397/10000000000000:ℚ), (3033085411877/5000000000000:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7905279451131/10000000000000:ℚ) (6046152035397,6050594835242)) (right:=powerIntervalFromScaled (791479363321/1000000000000:ℚ) (6061739371351,6066170823754)) h22 h122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v4 * v124
  have h126 : (⟨(18138456106191/10000000000000:ℚ), (9099256235631/5000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h124) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v120 - v126
  have h128 : (⟨(-2174287766743/1000000000000:ℚ), (-21645329882953/10000000000000:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h120 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v2 * v40
  have h130 : (⟨(57733016189/39062500000:ℚ), (7400624510691/5000000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h40) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v128 / v130
  have h132 : (⟨(-14711359546911/10000000000000:ℚ), (-14623988726683/10000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h128 h130 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := Real.log v40
  have h134 : (⟨(-189050558671/625000000000:ℚ), (-1505103515041/5000000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_log_of_witnesses h40 ⟨57733016189, 39062500000, -1⟩ ⟨7400624510691, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := v132 - v134
  have h136 : (⟨(-11701152516829/10000000000000:ℚ), (-11599179787947/10000000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h132 h134) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v4 * v60
  have h138 : (⟨(1370959962921/5000000000000:ℚ), (551440748517/2000000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h60) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v0 - v22
  have h140 : (⟨(208520636679/1000000000000:ℚ), (2094720548869/10000000000000:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h22) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v140 * v46
  have h142 : (⟨(189356174017/1000000000000:ℚ), (951634340901/5000000000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h140 h46) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v136
  have h144 : (⟨(-2227043712627/10000000000000:ℚ), (-109818815319/500000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h136) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v138 + v144
  have h146 : (⟨(102975242643/2000000000000:ℚ), (112165487241/2000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_add h138 h144) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v60 * v60
  have h148 : (⟨(16706944177/2000000000000:ℚ), (84468583091/10000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v2 * v148
  have h150 : (⟨(16706944177/1000000000000:ℚ), (84468583091/5000000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h148) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v146 / v150
  have h152 : (⟨(15238689770027/5000000000000:ℚ), (3356852278091/1000000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h146 h150 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h22Lo : (7905279451131/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  have h48Hi : v48≤(14773265360767/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h46Hi : v46≤(4543013345693/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.2
  have h114Lo : (8521453206763/2500000000000 : ℝ)≤v114 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h114.1
  have h152Hi : v152≤(3356852278091/1000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h152.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(7905279451131/10000000000000 : ℝ)).trans_le h22Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (14773265360767/10000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h46Hi.trans_lt (by norm_num : (4543013345693/5000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (33/10 : ℝ)≤(8521453206763/2500000000000 : ℝ)).trans h114Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h152Hi.trans ((by norm_num : (3356852278091/1000000000000 : ℝ)≤(8521453206763/2500000000000 : ℝ)).trans h114Lo))
theorem lower310RateCell13 (p : ℝ) (ha : (201/64 : ℝ)≤p) (hb : p≤(503/160 : ℝ)) :
    0<affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p ∧ normalizedCyclicB p (3393/4000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p)<1 ∧
    (33/10 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p) (3 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) := by
  have hpI : (⟨(201/64:ℚ), (503/160:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (3393/4000 : ℝ)
  have h6 : (⟨(3393/4000:ℚ), (3393/4000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3393/4000:ℚ)
  let v8 : ℝ := (607/4000 : ℝ)
  have h8 : (⟨(607/4000:ℚ), (607/4000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (607/4000:ℚ)
  let v10 : ℝ := (4607/4000 : ℝ)
  have h10 : (⟨(4607/4000:ℚ), (4607/4000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4607/4000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(160/503:ℚ), (64/201:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (401523/500000 : ℝ)
  have h14 : (⟨(401523/500000:ℚ), (401523/500000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (401523/500000:ℚ)
  let v16 : ℝ := (10/31 : ℝ)
  have h16 : (⟨(10/31:ℚ), (10/31:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (10/31:ℚ)
  let v18 : ℝ := v16 - v12
  have h18 : (⟨(26/6231:ℚ), (70/15593:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h12) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(31295137217/2500000000000:ℚ), (16834477009/1250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 - v20
  have h22 : (⟨(986973022991/1250000000000:ℚ), (1976319862783/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(2980347574349/5000000000000:ℚ), (596376159489/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3393/4000:ℚ) (5960695148698,5963761594890)) (right:=powerIntervalFromScaled (3393/4000:ℚ) (5960695148698,5963761594890)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ p
  have h26 : (⟨(41638337/15625000000:ℚ), (13403009549/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (607/4000:ℚ) (26648535680,26806019098)) (right:=powerIntervalFromScaled (607/4000:ℚ) (26648535680,26806019098)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v2 ^ p
  have h28 : (⟨(44095303332313/5000000000000:ℚ), (88381842050781/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (88190606664626,88381842050781)) (right:=powerIntervalFromScaled (2:ℚ) (88190606664626,88381842050781)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v22 ^ p
  have h30 : (⟨(4758130811843/10000000000000:ℚ), (4779652144389/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (986973022991/1250000000000:ℚ) (4758130811843,4761645038779)) (right:=powerIntervalFromScaled (1976319862783/2500000000000:ℚ) (4776142565845,4779652144389)) h22 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 + v2
  have h32 : (⟨(12980347574349/5000000000000:ℚ), (2596376159489/1000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h2) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v2 * v26
  have h34 : (⟨(41638337/7812500000:ℚ), (13403009549/2500000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 + v28
  have h36 : (⟨(44121951867993/5000000000000:ℚ), (88435454088977/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_add h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 + v30
  have h38 : (⟨(14758130811843/10000000000000:ℚ), (14779652144389/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v38 / v2
  have h40 : (⟨(7379065405921/10000000000000:ℚ), (1477965214439/2000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v32 ^ v12
  have h42 : (⟨(541814308629/400000000000:ℚ), (1354995791491/1000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (12980347574349/5000000000000:ℚ) (13545357715725,13549448341122)) (right:=powerIntervalFromScaled (2596376159489/1000000000000:ℚ) (13545866629279,13549957914910)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v36 ^ v12
  have h44 : (⟨(9995032874801/5000000000000:ℚ), (1251103968467/625000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44121951867993/5000000000000:ℚ) (19990065749602,20003847738094)) (right:=powerIntervalFromScaled (88435454088977/10000000000000:ℚ) (20003858259751,20017663495472)) h36 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v40 ^ v12
  have h46 : (⟨(2269397598251/2500000000000:ℚ), (567667047697/625000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7379065405921/10000000000000:ℚ) (9077590393004,9078463691184)) (right:=powerIntervalFromScaled (1477965214439/2000000000000:ℚ) (9081803248782,9082672763152)) h40 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v42
  have h48 : (⟨(7376430936219/5000000000000:ℚ), (14778246477931/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 ^ v12
  have h50 : (⟨(1772875365197/1250000000000:ℚ), (14187935501033/10000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14183002921576,14187935501033)) (right:=powerIntervalFromScaled (3:ℚ) (14183002921576,14187935501033)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v50 * v10
  have h52 : (⟨(653410944597/400000000000:ℚ), (3268190942663/2000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h50 h10) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 / v4
  have h54 : (⟨(217803648199/400000000000:ℚ), (5446984904439/10000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h52 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v42
  have h56 : (⟨(4018529975641/10000000000000:ℚ), (4021292769637/10000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v48
  have h58 : (⟨(5221753522069/10000000000000:ℚ), (2623569063781/5000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v0 - v46
  have h60 : (⟨(57332952303/625000000000:ℚ), (230602401749/2500000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h46) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := Real.log v6
  have h62 : (⟨(-822899376589/5000000000000:ℚ), (-1645798753177/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_log_of_witnesses h6 ⟨3393, 2000, -1⟩ ⟨3393, 2000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v24 * v62
  have h64 : (⟨(-981515139713/10000000000000:ℚ), (-981010464379/10000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h24 h62) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := p * v64
  have h66 : (⟨(-3085638220473/10000000000000:ℚ), (-308098598969/1000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 / v32
  have h68 : (⟨(-297145184557/2500000000000:ℚ), (-1186648544137/10000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h32 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := Real.log v32
  have h70 : (⟨(9539985761681/10000000000000:ℚ), (477058343997/500000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_log_of_witnesses h32 ⟨12980347574349, 10000000000000, 1⟩ ⟨2596376159489, 2000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 - v70
  have h72 : (⟨(-1341218452271/1250000000000:ℚ), (-5363317152909/5000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h68 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := Real.log v8
  have h74 : (⟨(-9427604245213/5000000000000:ℚ), (-754208339617/400000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_log_of_witnesses h8 ⟨607, 500, -3⟩ ⟨607, 500, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v26 * v74
  have h76 : (⟨(-5054330789/1000000000000:ℚ), (-50246369621/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v2 * v76
  have h78 : (⟨(-5054330789/500000000000:ℚ), (-50246369621/5000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := Real.log v2
  have h80 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v28 * v80
  have h82 : (⟨(15282267590363/2500000000000:ℚ), (61261624630199/10000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v78 + v82
  have h84 : (⟨(7628497968209/1250000000000:ℚ), (61161131890957/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_add h78 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := p * v84
  have h86 : (⟨(191666011451251/10000000000000:ℚ), (192275308382197/10000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := v86 / v36
  have h88 : (⟨(21672983242491/10000000000000:ℚ), (21789075532907/10000000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h86 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := Real.log v36
  have h90 : (⟨(21775195209543/10000000000000:ℚ), (21796878605997/10000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_log_of_witnesses h36 ⟨44121951867993, 40000000000000, 3⟩ ⟨88435454088977, 80000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := v88 - v90
  have h92 : (⟨(-61947681753/5000000000000:ℚ), (3470080841/2500000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h88 h90) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := Real.log v4
  have h94 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := v94 + v72
  have h96 : (⟨(256375268513/10000000000000:ℚ), (1013627269/39062500000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_of_endpoints (RatInterval.contains_add h94 h72) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v56 * v96
  have h98 : (⟨(103025170153/10000000000000:ℚ), (26086988851/2500000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h56 h96) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v98 * v58
  have h100 : (⟨(5379720451/1000000000000:ℚ), (27376406767/5000000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h98 h58) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v0 - v56
  have h102 : (⟨(5978707230363/10000000000000:ℚ), (5981470024359/10000000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h56) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v102 * v48
  have h104 : (⟨(8820304194529/10000000000000:ℚ), (4419781916017/5000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h102 h48) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v92 - v72
  have h106 : (⟨(1325342367789/1250000000000:ℚ), (2685906985383/2500000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h92 h72) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v104 * v106
  have h108 : (⟨(9351938276637/10000000000000:ℚ), (118711231221/125000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h106) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v100 + v108
  have h110 : (⟨(9405735481147/10000000000000:ℚ), (4775825655607/5000000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_add h100 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v58 * v58
  have h112 : (⟨(681667746131/2500000000000:ℚ), (688311463243/2500000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h58) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v110 / v112
  have h114 : (⟨(6832470460997/2000000000000:ℚ), (8757612639577/2500000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h110 h112 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := Real.log v22
  have h116 : (⟨(-2362561235657/10000000000000:ℚ), (-1175271358853/5000000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_log_of_witnesses h22 ⟨986973022991, 625000000000, -1⟩ ⟨1976319862783, 1250000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := v30 * v116
  have h118 : (⟨(-564611043813/5000000000000:ℚ), (-1118418972967/10000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h116) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := p * v118
  have h120 : (⟨(-141999677519/400000000000:ℚ), (-1756267293487/5000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p - v0
  have h122 : (⟨(137/64:ℚ), (343/160:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := v22 ^ v122
  have h124 : (⟨(1506541560979/2500000000000:ℚ), (3023076017701/5000000000000:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (986973022991/1250000000000:ℚ) (6026166243916,6030617007582)) (right:=powerIntervalFromScaled (1976319862783/2500000000000:ℚ) (6041712497794,6046152035402)) h22 h122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v4 * v124
  have h126 : (⟨(4519624682937/2500000000000:ℚ), (9069228053103/5000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h124) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v120 - v126
  have h128 : (⟨(-21688448044181/10000000000000:ℚ), (-10795516659361/5000000000000:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h120 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v2 * v40
  have h130 : (⟨(7379065405921/5000000000000:ℚ), (1477965214439/1000000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h40) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v128 / v130
  have h132 : (⟨(-14695931565249/10000000000000:ℚ), (-14608620763051/10000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h128 h130 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := Real.log v40
  have h134 : (⟨(-759845252913/2500000000000:ℚ), (-3024808938731/10000000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_log_of_witnesses h40 ⟨7379065405921, 5000000000000, -1⟩ ⟨1477965214439, 1000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := v132 - v134
  have h136 : (⟨(-5835561313259/5000000000000:ℚ), (-11569239751399/10000000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h132 h134) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v4 * v60
  have h138 : (⟨(171998856909/625000000000:ℚ), (691807205247/2500000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h60) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v0 - v22
  have h140 : (⟨(523680137217/2500000000000:ℚ), (263026977009/1250000000000:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h22) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v140 * v46
  have h142 : (⟨(1901501513043/10000000000000:ℚ), (477797592011/2500000000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h140 h46) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v136
  have h144 : (⟨(-2230573714807/10000000000000:ℚ), (-549973172301/2500000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h136) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v138 + v144
  have h146 : (⟨(521407995737/10000000000000:ℚ), (70917016473/1250000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_add h138 h144) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v60 * v60
  have h148 : (⟨(42074462973/5000000000000:ℚ), (21270987077/2500000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v2 * v148
  have h150 : (⟨(42074462973/2500000000000:ℚ), (21270987077/1250000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h148) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v146 / v150
  have h152 : (⟨(3830099611221/1250000000000:ℚ), (33710242014739/10000000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h146 h150 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h22Lo : (986973022991/1250000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  have h48Hi : v48≤(14778246477931/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h46Hi : v46≤(567667047697/625000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.2
  have h114Lo : (6832470460997/2000000000000 : ℝ)≤v114 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h114.1
  have h152Hi : v152≤(33710242014739/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h152.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(986973022991/1250000000000 : ℝ)).trans_le h22Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (14778246477931/10000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h46Hi.trans_lt (by norm_num : (567667047697/625000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (33/10 : ℝ)≤(6832470460997/2000000000000 : ℝ)).trans h114Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h152Hi.trans ((by norm_num : (33710242014739/10000000000000 : ℝ)≤(6832470460997/2000000000000 : ℝ)).trans h114Lo))
theorem lower310RateCell14 (p : ℝ) (ha : (503/160 : ℝ)≤p) (hb : p≤(1007/320 : ℝ)) :
    0<affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p ∧ normalizedCyclicB p (3393/4000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p)<1 ∧
    (33/10 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p) (3 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) := by
  have hpI : (⟨(503/160:ℚ), (1007/320:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (3393/4000 : ℝ)
  have h6 : (⟨(3393/4000:ℚ), (3393/4000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3393/4000:ℚ)
  let v8 : ℝ := (607/4000 : ℝ)
  have h8 : (⟨(607/4000:ℚ), (607/4000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (607/4000:ℚ)
  let v10 : ℝ := (4607/4000 : ℝ)
  have h10 : (⟨(4607/4000:ℚ), (4607/4000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4607/4000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(320/1007:ℚ), (160/503:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (401523/500000 : ℝ)
  have h14 : (⟨(401523/500000:ℚ), (401523/500000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (401523/500000:ℚ)
  let v16 : ℝ := (10/31 : ℝ)
  have h16 : (⟨(10/31:ℚ), (10/31:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (10/31:ℚ)
  let v18 : ℝ := v16 - v12
  have h18 : (⟨(70/15593:ℚ), (150/31217:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h12) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(134675816071/10000000000000:ℚ), (576608899/40000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 - v20
  have h22 : (⟨(31545231101/40000000000:ℚ), (7895784183929/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(2978815139607/5000000000000:ℚ), (5960695148701/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3393/4000:ℚ) (5957630279214,5960695148701)) (right:=powerIntervalFromScaled (3393/4000:ℚ) (5957630279214,5960695148701)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ p
  have h26 : (⟨(6622994367/2500000000000:ℚ), (26648535683/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (607/4000:ℚ) (26491977468,26648535683)) (right:=powerIntervalFromScaled (607/4000:ℚ) (26491977468,26648535683)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v2 ^ p
  have h28 : (⟨(44190921025389/5000000000000:ℚ), (88573492117979/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (88381842050778,88573492117979)) (right:=powerIntervalFromScaled (2:ℚ) (88381842050778,88573492117979)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v22 ^ p
  have h30 : (⟨(2368342445521/5000000000000:ℚ), (594766351481/1250000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (31545231101/40000000000:ℚ) (4736684891042,4740201067752)) (right:=powerIntervalFromScaled (7895784183929/10000000000000:ℚ) (4754619178509,4758130811848)) h22 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 + v2
  have h32 : (⟨(12978815139607/5000000000000:ℚ), (25960695148701/10000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h2) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v2 * v26
  have h34 : (⟨(6622994367/1250000000000:ℚ), (26648535683/5000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 + v28
  have h36 : (⟨(44217413002857/5000000000000:ℚ), (17725357837869/2000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_add h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 + v30
  have h38 : (⟨(7368342445521/5000000000000:ℚ), (1844766351481/1250000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v38 / v2
  have h40 : (⟨(7368342445521/10000000000000:ℚ), (1844766351481/2500000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v32 ^ v12
  have h42 : (⟨(13540768411433/10000000000000:ℚ), (846584857233/625000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (12978815139607/5000000000000:ℚ) (13540768411433,13544849022886)) (right:=powerIntervalFromScaled (25960695148701/10000000000000:ℚ) (13541276446008,13545357715728)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v36 ^ v12
  have h44 : (⟨(19990044819413/10000000000000:ℚ), (20017614948369/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44217413002857/5000000000000:ℚ) (19990044819413,20003813068163)) (right:=powerIntervalFromScaled (17725357837869/2000000000000:ℚ) (20003823498819,20017614948369)) h36 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v40 ^ v12
  have h46 : (⟨(9074265202381/10000000000000:ℚ), (9079335338671/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7368342445521/10000000000000:ℚ) (9074265202381,9075140615503)) (right:=powerIntervalFromScaled (1844766351481/2500000000000:ℚ) (9078463691182,9079335338671)) h40 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v42
  have h48 : (⟨(295157134111/200000000000:ℚ), (14783219341871/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 ^ v12
  have h50 : (⟨(7089040924231/5000000000000:ℚ), (14183002921579/10000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14178081848462,14183002921579)) (right:=powerIntervalFromScaled (3:ℚ) (14178081848462,14183002921579)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v50 * v10
  have h52 : (⟨(8164802884483/5000000000000:ℚ), (16335273614929/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h50 h10) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 / v4
  have h54 : (⟨(1360800480747/2500000000000:ℚ), (5445091204977/10000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h52 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v42
  have h56 : (⟨(4018499944573/10000000000000:ℚ), (4021257169113/10000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v48
  have h58 : (⟨(5216780658129/10000000000000:ℚ), (104842865889/200000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v0 - v46
  have h60 : (⟨(920664661329/10000000000000:ℚ), (925734797619/10000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h46) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := Real.log v6
  have h62 : (⟨(-822899376589/5000000000000:ℚ), (-1645798753177/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_log_of_witnesses h6 ⟨3393, 2000, -1⟩ ⟨3393, 2000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v24 * v62
  have h64 : (⟨(-981010464381/10000000000000:ℚ), (-980506048541/10000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h24 h62) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := p * v64
  have h66 : (⟨(-3087117305099/10000000000000:ℚ), (-30824658901/100000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 / v32
  have h68 : (⟨(-1189290883603/10000000000000:ℚ), (-1187358763871/10000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h32 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := Real.log v32
  have h70 : (⟨(4769402555659/5000000000000:ℚ), (9539985761683/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_log_of_witnesses h32 ⟨12978815139607, 10000000000000, 1⟩ ⟨25960695148701, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 - v70
  have h72 : (⟨(-5364638322643/5000000000000:ℚ), (-10726163875189/10000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h68 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := Real.log v8
  have h74 : (⟨(-9427604245213/5000000000000:ℚ), (-754208339617/400000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_log_of_witnesses h8 ⟨607, 500, -3⟩ ⟨607, 500, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v26 * v74
  have h76 : (⟨(-50246369627/10000000000000:ℚ), (-6243896981/1250000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v2 * v76
  have h78 : (⟨(-50246369627/5000000000000:ℚ), (-6243896981/625000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := Real.log v2
  have h80 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v28 * v80
  have h82 : (⟨(61261624630187/10000000000000:ℚ), (61394466333931/10000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v78 + v82
  have h84 : (⟨(61161131890933/10000000000000:ℚ), (12258912796447/2000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_add h78 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := p * v84
  have h86 : (⟨(4806882709553/250000000000:ℚ), (48221582757899/2500000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := v86 / v36
  have h88 : (⟨(21694942369099/10000000000000:ℚ), (21811128007323/10000000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h86 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := Real.log v36
  have h90 : (⟨(10898403792043/5000000000000:ℚ), (21818490799687/10000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_log_of_witnesses h36 ⟨44217413002857, 40000000000000, 3⟩ ⟨17725357837869, 16000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := v88 - v90
  have h92 : (⟨(-30887107647/2500000000000:ℚ), (14320423237/10000000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h88 h90) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := Real.log v4
  have h94 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := v94 + v72
  have h96 : (⟨(51369248279/2000000000000:ℚ), (259959011493/10000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_of_endpoints (RatInterval.contains_add h94 h72) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v56 * v96
  have h98 : (⟨(2580341517/250000000000:ℚ), (20907240773/2000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h56 h96) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v98 * v58
  have h100 : (⟨(53844302869/10000000000000:ℚ), (13699844003/2500000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h98 h58) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v0 - v56
  have h102 : (⟨(5978742830887/10000000000000:ℚ), (5981500055427/10000000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h56) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v102 * v48
  have h104 : (⟨(2205835749439/2500000000000:ℚ), (110532284141/125000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h102 h48) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v92 - v72
  have h106 : (⟨(10602615444601/10000000000000:ℚ), (10743597068523/10000000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h92 h72) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v104 * v106
  have h108 : (⟨(9355051274101/10000000000000:ℚ), (2375028647749/2500000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h106) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v100 + v108
  have h110 : (⟨(940889557697/1000000000000:ℚ), (298591061469/312500000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_add h100 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v58 * v58
  have h112 : (⟨(1360740021751/5000000000000:ℚ), (549601326391/2000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h58) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v110 / v112
  have h114 : (⟨(17119492121233/5000000000000:ℚ), (35109256045519/10000000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h110 h112 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := Real.log v22
  have h116 : (⟨(-1187285151221/5000000000000:ℚ), (-472512247131/2000000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_log_of_witnesses h22 ⟨31545231101, 20000000000, -1⟩ ⟨7895784183929, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := v30 * v116
  have h118 : (⟨(-225970322419/2000000000000:ℚ), (-279767702727/2500000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h116) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := p * v118
  have h120 : (⟨(-888875447953/2500000000000:ℚ), (-109939964431/312500000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p - v0
  have h122 : (⟨(343/160:ℚ), (687/320:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := v22 ^ v122
  have h124 : (⟨(6006213586931/10000000000000:ℚ), (75327078049/125000000000:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (31545231101/40000000000:ℚ) (6006213586931,6010672171112)) (right:=powerIntervalFromScaled (7895784183929/10000000000000:ℚ) (6021718765042,6026166243920)) h22 h122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v4 * v124
  have h126 : (⟨(18018640760793/10000000000000:ℚ), (225981234147/125000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h124) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v120 - v126
  have h128 : (⟨(-5408500130893/2500000000000:ℚ), (-4307343924517/2000000000000:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h120 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v2 * v40
  have h130 : (⟨(7368342445521/5000000000000:ℚ), (1844766351481/1250000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h40) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v128 / v130
  have h132 : (⟨(-734018562639/500000000000:ℚ), (-7296560755951/5000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h128 h130 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := Real.log v40
  have h134 : (⟨(-76348079429/250000000000:ℚ), (-3039381011647/10000000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_log_of_witnesses h40 ⟨7368342445521, 5000000000000, -1⟩ ⟨1844766351481, 1250000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := v132 - v134
  have h136 : (⟨(-11640990241133/10000000000000:ℚ), (-5769599167371/5000000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h132 h134) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v4 * v60
  have h138 : (⟨(2761993983987/10000000000000:ℚ), (2777204392857/10000000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h60) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v0 - v22
  have h140 : (⟨(2104215816071/10000000000000:ℚ), (8454768899/40000000000:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h22) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v140 * v46
  have h142 : (⟨(1909421235807/10000000000000:ℚ), (15352736409/80000000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h140 h46) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v136
  have h144 : (⟨(-2234013183899/10000000000000:ℚ), (-1101659517227/5000000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h136) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v138 + v144
  have h146 : (⟨(65997600011/1250000000000:ℚ), (573885358403/10000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_add h138 h144) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v60 * v60
  have h148 : (⟨(42381170931/5000000000000:ℚ), (85698491553/10000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v2 * v148
  have h150 : (⟨(42381170931/2500000000000:ℚ), (85698491553/5000000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h148) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v146 / v150
  have h152 : (⟨(15402278106653/5000000000000:ℚ), (8463153356141/2500000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h146 h150 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h22Lo : (31545231101/40000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  have h48Hi : v48≤(14783219341871/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h46Hi : v46≤(9079335338671/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.2
  have h114Lo : (17119492121233/5000000000000 : ℝ)≤v114 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h114.1
  have h152Hi : v152≤(8463153356141/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h152.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(31545231101/40000000000 : ℝ)).trans_le h22Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (14783219341871/10000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h46Hi.trans_lt (by norm_num : (9079335338671/10000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (33/10 : ℝ)≤(17119492121233/5000000000000 : ℝ)).trans h114Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h152Hi.trans ((by norm_num : (8463153356141/2500000000000 : ℝ)≤(17119492121233/5000000000000 : ℝ)).trans h114Lo))
theorem lower310RateCell15 (p : ℝ) (ha : (1007/320 : ℝ)≤p) (hb : p≤(63/20 : ℝ)) :
    0<affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p ∧ normalizedCyclicB p (3393/4000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p)<1 ∧
    (33/10 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p) (3 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) := by
  have hpI : (⟨(1007/320:ℚ), (63/20:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (3393/4000 : ℝ)
  have h6 : (⟨(3393/4000:ℚ), (3393/4000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3393/4000:ℚ)
  let v8 : ℝ := (607/4000 : ℝ)
  have h8 : (⟨(607/4000:ℚ), (607/4000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (607/4000:ℚ)
  let v10 : ℝ := (4607/4000 : ℝ)
  have h10 : (⟨(4607/4000:ℚ), (4607/4000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4607/4000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(20/63:ℚ), (320/1007:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (401523/500000 : ℝ)
  have h14 : (⟨(401523/500000:ℚ), (401523/500000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (401523/500000:ℚ)
  let v16 : ℝ := (10/31 : ℝ)
  have h16 : (⟨(10/31:ℚ), (10/31:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (10/31:ℚ)
  let v18 : ℝ := v16 - v12
  have h18 : (⟨(150/31217:ℚ), (10/1953:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h12) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(144152224749/10000000000000:ℚ), (15360983103/1000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 - v20
  have h22 : (⟨(787685016897/1000000000000:ℚ), (7886307775251/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(9527307177/16000000000:ℚ), (5957630279217/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3393/4000:ℚ) (5954566985625,5957630279217)) (right:=powerIntervalFromScaled (3393/4000:ℚ) (5954566985625,5957630279217)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ p
  have h26 : (⟨(1646021189/625000000000:ℚ), (26491977471/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (607/4000:ℚ) (26336339024,26491977471)) (right:=powerIntervalFromScaled (607/4000:ℚ) (26336339024,26491977471)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v2 ^ p
  have h28 : (⟨(11071686514747/1250000000000:ℚ), (88765557765429/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (88573492117976,88765557765429)) (right:=powerIntervalFromScaled (2:ℚ) (88573492117976,88765557765429)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v22 ^ p
  have h30 : (⟨(1178828562161/2500000000000:ℚ), (4736684891047/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (787685016897/1000000000000:ℚ) (4715314248644,4718832256365)) (right:=powerIntervalFromScaled (7886307775251/10000000000000:ℚ) (4733171322560,4736684891047)) h22 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 + v2
  have h32 : (⟨(41527307177/16000000000:ℚ), (25957630279217/10000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h2) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v2 * v26
  have h34 : (⟨(1646021189/312500000000:ℚ), (26491977471/5000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 + v28
  have h36 : (⟨(11078270599503/1250000000000:ℚ), (88818541720371/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_add h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 + v30
  have h38 : (⟨(3678828562161/2500000000000:ℚ), (14736684891047/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v38 / v2
  have h40 : (⟨(3678828562161/5000000000000:ℚ), (1842085611381/2500000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v32 ^ v12
  have h42 : (⟨(13536189964189/10000000000000:ℚ), (3385192102859/2500000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41527307177/16000000000:ℚ) (13536189964189,13540260597189)) (right:=powerIntervalFromScaled (25957630279217/10000000000000:ℚ) (13536697122130,13540768411436)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v36 ^ v12
  have h44 : (⟨(4997506044381/2500000000000:ℚ), (1000878337303/500000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11078270599503/1250000000000:ℚ) (19990024177524,20003778714315)) (right:=powerIntervalFromScaled (88818541720371/10000000000000:ℚ) (20003789054757,20017566746060)) h36 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v40 ^ v12
  have h46 : (⟨(4535478235837/5000000000000:ℚ), (9076014375893/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3678828562161/5000000000000:ℚ) (9070956471674,9071833979595)) (right:=powerIntervalFromScaled (1842085611381/2500000000000:ℚ) (9075140615501,9076014375893)) h40 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v42
  have h48 : (⟨(7381421633591/5000000000000:ℚ), (14788183971279/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 ^ v12
  have h50 : (⟨(1771646530221/1250000000000:ℚ), (2835616369693/2000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14173172241768,14178081848465)) (right:=powerIntervalFromScaled (3:ℚ) (14173172241768,14178081848465)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v50 * v10
  have h52 : (⟨(1020246945591/625000000000:ℚ), (1632960576897/1000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h50 h10) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 / v4
  have h54 : (⟨(340082315197/625000000000:ℚ), (544320192299/1000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h52 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v42
  have h56 : (⟨(4018469910877/10000000000000:ℚ), (4021221582581/10000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v48
  have h58 : (⟨(5211816028721/10000000000000:ℚ), (2618578366409/5000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v0 - v46
  have h60 : (⟨(923985624107/10000000000000:ℚ), (464521764163/5000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h46) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := Real.log v6
  have h62 : (⟨(-822899376589/5000000000000:ℚ), (-1645798753177/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_log_of_witnesses h6 ⟨3393, 2000, -1⟩ ⟨3393, 2000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v24 * v62
  have h64 : (⟨(-30640814017/312500000000:ℚ), (-196000378413/2000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h24 h62) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := p * v64
  have h66 : (⟨(-1544297026457/5000000000000:ℚ), (-770985863523/2500000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 / v32
  have h68 : (⟨(-595000112047/5000000000000:ℚ), (-1188068179151/10000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h32 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := Real.log v32
  have h70 : (⟨(119220311609/125000000000:ℚ), (238470127783/250000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_log_of_witnesses h32 ⟨41527307177, 32000000000, 1⟩ ⟨25957630279217, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 - v70
  have h72 : (⟨(-5364402667707/5000000000000:ℚ), (-10725693107871/10000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h68 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := Real.log v8
  have h74 : (⟨(-9427604245213/5000000000000:ℚ), (-754208339617/400000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_log_of_witnesses h8 ⟨607, 500, -3⟩ ⟨607, 500, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v26 * v74
  have h76 : (⟨(-24975587927/5000000000000:ℚ), (-49657716317/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v2 * v76
  have h78 : (⟨(-24975587927/2500000000000:ℚ), (-49657716317/5000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := Real.log v2
  have h80 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v28 * v80
  have h82 : (⟨(61394466333919/10000000000000:ℚ), (61527596095943/10000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v78 + v82
  have h84 : (⟨(61294563982211/10000000000000:ℚ), (61428280663309/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_add h78 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := p * v84
  have h86 : (⟨(1205539568947/62500000000:ℚ), (12093692755589/625000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := v86 / v36
  have h88 : (⟨(21716899117617/10000000000000:ℚ), (873327124263/400000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h86 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := Real.log v36
  have h90 : (⟨(21818420347453/10000000000000:ℚ), (21840103383651/10000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_log_of_witnesses h36 ⟨11078270599503, 10000000000000, 3⟩ ⟨88818541720371, 80000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := v88 - v90
  have h92 : (⟨(-61602133017/5000000000000:ℚ), (7378879561/5000000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h88 h90) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := Real.log v4
  have h94 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := v94 + v72
  have h96 : (⟨(257317551267/10000000000000:ℚ), (260429778811/10000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_of_endpoints (RatInterval.contains_add h94 h72) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v56 * v96
  have h98 : (⟨(10340228373/1000000000000:ℚ), (104724584731/10000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h56 h96) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v98 * v58
  have h100 : (⟨(2155654719/400000000000:ℚ), (27422953201/5000000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h98 h58) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v0 - v56
  have h102 : (⟨(5978778417419/10000000000000:ℚ), (5981530089123/10000000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h56) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v102 * v48
  have h104 : (⟨(2206594217639/2500000000000:ℚ), (884559673877/1000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h102 h48) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v92 - v72
  have h106 : (⟨(10602488841837/10000000000000:ℚ), (1342945386817/1250000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h92 h72) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v104 * v106
  have h108 : (⟨(9358156228391/10000000000000:ℚ), (475166133359/500000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h106) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v100 + v108
  have h110 : (⟨(4706023798183/5000000000000:ℚ), (4779084286791/5000000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_add h100 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v58 * v58
  have h112 : (⟨(2716302631723/10000000000000:ℚ), (2742781064411/10000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h58) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v110 / v112
  have h114 : (⟨(857892716857/250000000000:ℚ), (35188157836151/10000000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h110 h112 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := Real.log v22
  have h116 : (⟨(-477313987571/2000000000000:ℚ), (-59364257561/250000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_log_of_witnesses h22 ⟨787685016897, 500000000000, -1⟩ ⟨7886307775251, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := v30 * v116
  have h118 : (⟨(-1130442976607/10000000000000:ℚ), (-22393690363/200000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h116) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := p * v118
  have h120 : (⟨(-3560895376313/10000000000000:ℚ), (-3523507218053/10000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p - v0
  have h122 : (⟨(687/320:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := v22 ^ v122
  have h124 : (⟨(5986294200719/10000000000000:ℚ), (750776698367/1250000000000:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (787685016897/1000000000000:ℚ) (5986294200719,5990760462797)) (right:=powerIntervalFromScaled (7886307775251/10000000000000:ℚ) (6001758310034,6006213586936)) h22 h122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v4 * v124
  have h126 : (⟨(17958882602157/10000000000000:ℚ), (2252330095101/1250000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h124) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v120 - v126
  have h128 : (⟨(-21579536137121/10000000000000:ℚ), (-2148238982021/1000000000000:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h120 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v2 * v40
  have h130 : (⟨(3678828562161/2500000000000:ℚ), (1842085611381/1250000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h40) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v128 / v130
  have h132 : (⟨(-14664679104023/10000000000000:ℚ), (-14577491463673/10000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h128 h130 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := Real.log v40
  have h134 : (⟨(-1534217682147/5000000000000:ℚ), (-610784635431/2000000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_log_of_witnesses h40 ⟨3678828562161, 2500000000000, -1⟩ ⟨1842085611381, 1250000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := v132 - v134
  have h136 : (⟨(-2902688981717/2500000000000:ℚ), (-11509056099379/10000000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h132 h134) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v4 * v60
  have h138 : (⟨(2771956872321/10000000000000:ℚ), (1393565292489/5000000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h60) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v0 - v22
  have h140 : (⟨(2113692224749/10000000000000:ℚ), (212314983103/1000000000000:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h22) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v140 * v46
  have h142 : (⟨(1917321016521/10000000000000:ℚ), (1926973838861/10000000000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h140 h46) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v136
  have h144 : (⟨(-139835143253/625000000000:ℚ), (-441331102793/2000000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h136) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v138 + v144
  have h146 : (⟨(534594580273/10000000000000:ℚ), (580475071013/10000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_add h138 h144) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v60 * v60
  have h148 : (⟨(17074988671/2000000000000:ℚ), (86312187753/10000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v2 * v148
  have h150 : (⟨(17074988671/1000000000000:ℚ), (86312187753/5000000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h148) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v146 / v150
  have h152 : (⟨(15484330608177/5000000000000:ℚ), (16997817163969/5000000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h146 h150 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h22Lo : (787685016897/1000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  have h48Hi : v48≤(14788183971279/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h46Hi : v46≤(9076014375893/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.2
  have h114Lo : (857892716857/250000000000 : ℝ)≤v114 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h114.1
  have h152Hi : v152≤(16997817163969/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h152.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(787685016897/1000000000000 : ℝ)).trans_le h22Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (14788183971279/10000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h46Hi.trans_lt (by norm_num : (9076014375893/10000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (33/10 : ℝ)≤(857892716857/250000000000 : ℝ)).trans h114Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h152Hi.trans ((by norm_num : (16997817163969/5000000000000 : ℝ)≤(857892716857/250000000000 : ℝ)).trans h114Lo))
theorem lower310RateCell16 (p : ℝ) (ha : (63/20 : ℝ)≤p) (hb : p≤(1009/320 : ℝ)) :
    0<affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p ∧ normalizedCyclicB p (3393/4000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p)<1 ∧
    (33/10 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p) (3 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) := by
  have hpI : (⟨(63/20:ℚ), (1009/320:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (3393/4000 : ℝ)
  have h6 : (⟨(3393/4000:ℚ), (3393/4000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3393/4000:ℚ)
  let v8 : ℝ := (607/4000 : ℝ)
  have h8 : (⟨(607/4000:ℚ), (607/4000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (607/4000:ℚ)
  let v10 : ℝ := (4607/4000 : ℝ)
  have h10 : (⟨(4607/4000:ℚ), (4607/4000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4607/4000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(320/1009:ℚ), (20/63:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (401523/500000 : ℝ)
  have h14 : (⟨(401523/500000:ℚ), (401523/500000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (401523/500000:ℚ)
  let v16 : ℝ := (10/31 : ℝ)
  have h16 : (⟨(10/31:ℚ), (10/31:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (10/31:ℚ)
  let v18 : ℝ := v16 - v12
  have h18 : (⟨(10/1953:ℚ), (170/31279:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h12) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(153609831029/10000000000000:ℚ), (32609738163/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 - v20
  have h22 : (⟨(1573482261837/2000000000000:ℚ), (7876850168971/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(5951505267119/10000000000000:ℚ), (1488641746407/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3393/4000:ℚ) (5951505267119,5954566985628)) (right:=powerIntervalFromScaled (3393/4000:ℚ) (5951505267119,5954566985628)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ p
  have h26 : (⟨(5236322989/2000000000000:ℚ), (26336339027/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (607/4000:ℚ) (26181614945,26336339027)) (right:=powerIntervalFromScaled (607/4000:ℚ) (26181614945,26336339027)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v2 ^ p
  have h28 : (⟨(44382778882713/5000000000000:ℚ), (8895803989429/1000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (88765557765426,88958039894290)) (right:=powerIntervalFromScaled (2:ℚ) (88765557765426,88958039894290)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v22 ^ p
  have h30 : (⟨(1173504687673/2500000000000:ℚ), (4715314248649/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1573482261837/2000000000000:ℚ) (4694018750692,4697538471626)) (right:=powerIntervalFromScaled (7876850168971/10000000000000:ℚ) (4711798863691,4715314248649)) h22 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 + v2
  have h32 : (⟨(25951505267119/10000000000000:ℚ), (6488641746407/2500000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h2) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v2 * v26
  have h34 : (⟨(5236322989/1000000000000:ℚ), (26336339027/5000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 + v28
  have h36 : (⟨(22204480248829/2500000000000:ℚ), (11126339071543/1250000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_add h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 + v30
  have h38 : (⟨(3673504687673/2500000000000:ℚ), (14715314248649/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v38 / v2
  have h40 : (⟨(3673504687673/5000000000000:ℚ), (294306284973/400000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v32 ^ v12
  have h42 : (⟨(1691452792041/1250000000000:ℚ), (13536189964193/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (25951505267119/10000000000000:ℚ) (13531622336328,13535683026197)) (right:=powerIntervalFromScaled (6488641746407/2500000000000:ℚ) (13532128619968,13536189964193)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v36 ^ v12
  have h44 : (⟨(199900038211/100000000000:ℚ), (2502189860691/1250000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (22204480248829/2500000000000:ℚ) (19990003821100,20003744673627)) (right:=powerIntervalFromScaled (11126339071543/1250000000000:ℚ) (20003754924638,20017518885528)) h36 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v40 ^ v12
  have h46 : (⟨(4533832079323/5000000000000:ℚ), (2268177458197/2500000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3673504687673/5000000000000:ℚ) (9067664158646,9068543741337)) (right:=powerIntervalFromScaled (294306284973/400000000000:ℚ) (9071833979593,9072709832788)) h40 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v42
  have h48 : (⟨(1476782157607/1000000000000:ℚ), (1849142548099/1250000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 ^ v12
  have h50 : (⟨(3542068515439/2500000000000:ℚ), (14173172241771/10000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14168274061756,14173172241771)) (right:=powerIntervalFromScaled (3:ℚ) (14168274061756,14173172241771)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v50 * v10
  have h52 : (⟨(16318309650627/10000000000000:ℚ), (816197556473/500000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h50 h10) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 / v4
  have h54 : (⟨(5439436550209/10000000000000:ℚ), (2720658521577/5000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h52 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v42
  have h56 : (⟨(2009219937293/5000000000000:ℚ), (4021186010007/10000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v48
  have h58 : (⟨(650857451901/1250000000000:ℚ), (523217842393/1000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v0 - v46
  have h60 : (⟨(231822541803/2500000000000:ℚ), (466167920677/5000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h46) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := Real.log v6
  have h62 : (⟨(-822899376589/5000000000000:ℚ), (-1645798753177/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_log_of_witnesses h6 ⟨3393, 2000, -1⟩ ⟨3393, 2000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v24 * v62
  have h64 : (⟨(-980001892067/10000000000000:ℚ), (-195899598963/2000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h24 h62) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := p * v64
  have h66 : (⟨(-772517116481/2500000000000:ℚ), (-3085418683667/10000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 / v32
  have h68 : (⟨(-1190708760097/10000000000000:ℚ), (-297194197593/2500000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h32 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := Real.log v32
  have h70 : (⟨(1907289042751/2000000000000:ℚ), (4768812464361/5000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_log_of_witnesses h32 ⟨25951505267119, 20000000000000, 1⟩ ⟨6488641746407, 5000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 - v70
  have h72 : (⟨(-10728333688819/10000000000000:ℚ), (-10725222004127/10000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h68 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := Real.log v8
  have h74 : (⟨(-9427604245213/5000000000000:ℚ), (-754208339617/400000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_log_of_witnesses h8 ⟨607, 500, -3⟩ ⟨607, 500, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v26 * v74
  have h76 : (⟨(-49657716323/10000000000000:ℚ), (-1234149521/250000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v2 * v76
  have h78 : (⟨(-49657716323/5000000000000:ℚ), (-1234149521/125000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := Real.log v2
  have h80 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v28 * v80
  have h82 : (⟨(61527596095931/10000000000000:ℚ), (7707626817609/1250000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v78 + v82
  have h84 : (⟨(12285656132657/2000000000000:ℚ), (7695285322399/1250000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_add h78 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := p * v84
  have h86 : (⟨(193499084089347/10000000000000:ℚ), (38822714451503/2000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := v86 / v36
  have h88 : (⟨(10869426751981/5000000000000:ℚ), (21855225846567/10000000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h86 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := Real.log v36
  have h90 : (⟨(1365002093533/625000000000:ℚ), (21861716354761/10000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_log_of_witnesses h36 ⟨22204480248829, 20000000000000, 3⟩ ⟨11126339071543, 10000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := v88 - v90
  have h92 : (⟨(-122862850799/10000000000000:ℚ), (15192350039/10000000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h88 h90) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := Real.log v4
  have h94 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := v94 + v72
  have h96 : (⟨(128894598931/5000000000000:ℚ), (52180176511/2000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_of_endpoints (RatInterval.contains_add h94 h72) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v56 * v96
  have h98 : (⟨(12948879899/1250000000000:ℚ), (104913097893/10000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h56 h96) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v98 * v58
  have h100 : (⟨(26969199923/5000000000000:ℚ), (54892404719/10000000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h98 h58) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v0 - v56
  have h102 : (⟨(5978813989993/10000000000000:ℚ), (2990780062707/5000000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h56) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v102 * v48
  have h104 : (⟨(1103675728009/1250000000000:ℚ), (8848605865533/10000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h102 h48) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v92 - v72
  have h106 : (⟨(662647447083/625000000000:ℚ), (5371763019429/5000000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h92 h72) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v104 * v106
  have h108 : (⟨(9361253165729/10000000000000:ℚ), (1901304550479/2000000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h106) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v100 + v108
  have h110 : (⟨(376607662623/400000000000:ℚ), (4780707578557/5000000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_add h100 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v58 * v58
  have h112 : (⟨(84723084539/312500000000:ℚ), (42774517281/156250000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h58) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v110 / v112
  have h114 : (⟨(34392525635223/10000000000000:ℚ), (881678899221/250000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h110 h112 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := Real.log v22
  have h116 : (⟨(-74955005051/312500000000:ℚ), (-2386569937853/10000000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_log_of_witnesses h22 ⟨1573482261837, 1000000000000, -1⟩ ⟨7876850168971, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := v30 * v116
  have h118 : (⟨(-1130996490639/10000000000000:ℚ), (-1120260403811/10000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h116) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := p * v118
  have h120 : (⟨(-3566173309547/10000000000000:ℚ), (-882205068001/2500000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p - v0
  have h122 : (⟨(43/20:ℚ), (689/320:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := v22 ^ v122
  have h124 : (⟨(2983204110107/5000000000000:ℚ), (1496573550181/2500000000000:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1573482261837/2000000000000:ℚ) (5966408220214,5970882018258)) (right:=powerIntervalFromScaled (7876850168971/10000000000000:ℚ) (5981831268357,5986294200724)) h22 h122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v4 * v124
  have h126 : (⟨(8949612330321/5000000000000:ℚ), (4489720650543/2500000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h124) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v120 - v126
  have h128 : (⟨(-21525055911719/10000000000000:ℚ), (-10714022466323/5000000000000:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h120 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v2 * v40
  have h130 : (⟨(3673504687673/2500000000000:ℚ), (294306284973/200000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h40) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v128 / v130
  have h132 : (⟨(-915553476083/625000000000:ℚ), (-7280865556307/5000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h128 h130 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := Real.log v40
  have h134 : (⟨(-1541458751393/5000000000000:ℚ), (-47944302567/156250000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_log_of_witnesses h40 ⟨3673504687673, 2500000000000, -1⟩ ⟨294306284973, 200000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := v132 - v134
  have h136 : (⟨(-144755253163/125000000000:ℚ), (-2869703402457/2500000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h132 h134) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v4 * v60
  have h138 : (⟨(695467625409/2500000000000:ℚ), (1398503762031/5000000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h60) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v0 - v22
  have h140 : (⟨(2123149831029/10000000000000:ℚ), (426517738163/2000000000000:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h22) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v140 * v46
  have h142 : (⟨(15401607701/80000000000:ℚ), (386967167689/2000000000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h140 h46) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v136
  have h144 : (⟨(-280077651623/1250000000000:ℚ), (-2209902301143/10000000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h136) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v138 + v144
  have h146 : (⟨(135312322163/2500000000000:ℚ), (587105222919/10000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_add h138 h144) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v60 * v60
  have h148 : (⟨(4299335271/500000000000:ℚ), (21731253027/2500000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v2 * v148
  have h150 : (⟨(4299335271/250000000000:ℚ), (21731253027/1250000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h148) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v146 / v150
  have h152 : (⟨(31133115516827/10000000000000:ℚ), (17069651059757/5000000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h146 h150 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h22Lo : (1573482261837/2000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  have h48Hi : v48≤(1849142548099/1250000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h46Hi : v46≤(2268177458197/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.2
  have h114Lo : (34392525635223/10000000000000 : ℝ)≤v114 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h114.1
  have h152Hi : v152≤(17069651059757/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h152.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(1573482261837/2000000000000 : ℝ)).trans_le h22Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (1849142548099/1250000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h46Hi.trans_lt (by norm_num : (2268177458197/2500000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (33/10 : ℝ)≤(34392525635223/10000000000000 : ℝ)).trans h114Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h152Hi.trans ((by norm_num : (17069651059757/5000000000000 : ℝ)≤(34392525635223/10000000000000 : ℝ)).trans h114Lo))
theorem lower310RateCell17 (p : ℝ) (ha : (1009/320 : ℝ)≤p) (hb : p≤(101/32 : ℝ)) :
    0<affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p ∧ normalizedCyclicB p (3393/4000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p)<1 ∧
    (33/10 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p) (3 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) := by
  have hpI : (⟨(1009/320:ℚ), (101/32:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (3393/4000 : ℝ)
  have h6 : (⟨(3393/4000:ℚ), (3393/4000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3393/4000:ℚ)
  let v8 : ℝ := (607/4000 : ℝ)
  have h8 : (⟨(607/4000:ℚ), (607/4000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (607/4000:ℚ)
  let v10 : ℝ := (4607/4000 : ℝ)
  have h10 : (⟨(4607/4000:ℚ), (4607/4000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4607/4000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(32/101:ℚ), (320/1009:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (401523/500000 : ℝ)
  have h14 : (⟨(401523/500000:ℚ), (401523/500000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (401523/500000:ℚ)
  let v16 : ℝ := (10/31 : ℝ)
  have h16 : (⟨(10/31:ℚ), (10/31:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (10/31:ℚ)
  let v18 : ℝ := v16 - v12
  have h18 : (⟨(170/31279:ℚ), (18/3131:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h12) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(81524345407/5000000000000:ℚ), (17246885979/1000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 - v20
  have h22 : (⟨(785799114021/1000000000000:ℚ), (3933705654593/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(5948445122887/10000000000000:ℚ), (2975752633561/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3393/4000:ℚ) (5948445122887,5951505267122)) (right:=powerIntervalFromScaled (3393/4000:ℚ) (5948445122887,5951505267122)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ p
  have h26 : (⟨(13013899929/5000000000000:ℚ), (6545403737/2500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (607/4000:ℚ) (26027799858,26181614948)) (right:=powerIntervalFromScaled (607/4000:ℚ) (26027799858,26181614948)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v2 ^ p
  have h28 : (⟨(88958039894287/10000000000000:ℚ), (89150939407673/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (88958039894287,89150939407673)) (right:=powerIntervalFromScaled (2:ℚ) (88958039894287,89150939407673)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v22 ^ p
  have h30 : (⟨(584099782827/1250000000000:ℚ), (4694018750697/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (785799114021/1000000000000:ℚ) (4672798262616,4676319579923)) (right:=powerIntervalFromScaled (3933705654593/5000000000000:ℚ) (4690501666982,4694018750697)) h22 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 + v2
  have h32 : (⟨(25948445122887/10000000000000:ℚ), (12975752633561/5000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h2) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v2 * v26
  have h34 : (⟨(13013899929/2500000000000:ℚ), (6545403737/1250000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 + v28
  have h36 : (⟨(89010095494003/10000000000000:ℚ), (89203302637569/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_add h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 + v30
  have h38 : (⟨(1834099782827/1250000000000:ℚ), (14694018750697/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v38 / v2
  have h40 : (⟨(1834099782827/2500000000000:ℚ), (7347009375349/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v32 ^ v12
  have h42 : (⟨(2705413098071/2000000000000:ℚ), (3382905584083/2500000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (25948445122887/10000000000000:ℚ) (13527065490355,13531116272255)) (right:=powerIntervalFromScaled (12975752633561/5000000000000:ℚ) (13527570902019,13531622336332)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v36 ^ v12
  have h44 : (⟨(3997996749467/2000000000000:ℚ), (10008735681893/5000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (89010095494003/10000000000000:ℚ) (19989983747335,20003710943207)) (right:=powerIntervalFromScaled (89203302637569/10000000000000:ℚ) (20003721105561,20017471363786)) h36 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v40 ^ v12
  have h46 : (⟨(4532194110539/5000000000000:ℚ), (4534710833673/5000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1834099782827/2500000000000:ℚ) (9064388221078,9065269858626)) (right:=powerIntervalFromScaled (7347009375349/10000000000000:ℚ) (9068543741335,9069421667346)) h40 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v42
  have h48 : (⟨(14772791650903/10000000000000:ℚ), (2959617720201/2000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 ^ v12
  have h50 : (⟨(7081693634437/5000000000000:ℚ), (14168274061759/10000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14163387268874,14168274061759)) (right:=powerIntervalFromScaled (3:ℚ) (14163387268874,14168274061759)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v50 * v10
  have h52 : (⟨(652507251477/400000000000:ℚ), (16318309650631/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h50 h10) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 / v4
  have h54 : (⟨(217502417159/400000000000:ℚ), (5439436550211/10000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h52 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v42
  have h56 : (⟨(4018409835733/10000000000000:ℚ), (25132190321/62500000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v48
  have h58 : (⟨(1040382279799/2000000000000:ℚ), (5227208349097/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v0 - v46
  have h60 : (⟨(465289166327/5000000000000:ℚ), (467805889461/5000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h46) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := Real.log v6
  have h62 : (⟨(-822899376589/5000000000000:ℚ), (-1645798753177/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_log_of_witnesses h6 ⟨3393, 2000, -1⟩ ⟨3393, 2000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v24 * v62
  have h64 : (⟨(-979497994817/10000000000000:ℚ), (-489497178329/5000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h24 h62) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := p * v64
  have h66 : (⟨(-1545770273071/5000000000000:ℚ), (-3086891580837/10000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 / v32
  have h68 : (⟨(-119141649201/1000000000000:ℚ), (-1189484597931/10000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h32 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := Real.log v32
  have h70 : (⟨(1907053193259/2000000000000:ℚ), (9536445213757/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_log_of_witnesses h32 ⟨25948445122887, 20000000000000, 1⟩ ⟨12975752633561, 10000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 - v70
  have h72 : (⟨(-10727861705767/10000000000000:ℚ), (-5362375282113/5000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h68 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := Real.log v8
  have h74 : (⟨(-9427604245213/5000000000000:ℚ), (-754208339617/400000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_log_of_witnesses h8 ⟨607, 500, -3⟩ ⟨607, 500, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v26 * v74
  have h76 : (⟨(-49365980847/10000000000000:ℚ), (-24537979643/5000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v2 * v76
  have h78 : (⟨(-49365980847/5000000000000:ℚ), (-24537979643/2500000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := Real.log v2
  have h80 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v28 * v80
  have h82 : (⟨(3083050727043/500000000000:ℚ), (3862170143419/625000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v78 + v82
  have h84 : (⟨(30781141289583/5000000000000:ℚ), (15424142594033/2500000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_add h78 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := p * v84
  have h86 : (⟨(24264196532179/1250000000000:ℚ), (194729800249667/10000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := v86 / v36
  have h88 : (⟨(435216110879/200000000000:ℚ), (10938635621551/5000000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h86 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := Real.log v36
  have h90 : (⟨(1093082351411/500000000000:ℚ), (10941664854957/5000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_log_of_witnesses h36 ⟨89010095494003, 80000000000000, 3⟩ ⟨89203302637569, 80000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := v88 - v90
  have h92 : (⟨(-30631041491/2500000000000:ℚ), (7812107441/5000000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h88 h90) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := Real.log v4
  have h94 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := v94 + v72
  have h96 : (⟨(129130590457/5000000000000:ℚ), (32671540307/1250000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_of_endpoints (RatInterval.contains_add h94 h72) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v56 * v96
  have h98 : (⟨(103779926957/10000000000000:ℚ), (52550871621/5000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h56 h96) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v98 * v58
  have h100 : (⟨(26992699251/5000000000000:ℚ), (27469435489/5000000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h98 h58) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v0 - v56
  have h102 : (⟨(37367809679/62500000000:ℚ), (5981590164267/10000000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h56) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v102 * v48
  have h104 : (⟨(1766485973883/2000000000000:ℚ), (8851610122573/10000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h102 h48) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v92 - v72
  have h106 : (⟨(5301113199131/5000000000000:ℚ), (10743485920649/10000000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h92 h72) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v104 * v106
  have h108 : (⟨(936434211223/1000000000000:ℚ), (4754857436347/5000000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h106) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v100 + v108
  have h110 : (⟨(2354581877683/2500000000000:ℚ), (1195581717959/1250000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_add h100 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v58 * v58
  have h112 : (⟨(2705988220299/10000000000000:ℚ), (2732370712487/10000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h58) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v110 / v112
  have h114 : (⟨(1723471758003/500000000000:ℚ), (2209140655141/625000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h110 h112 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := Real.log v22
  have h116 : (⟨(-2410540993451/10000000000000:ℚ), (-2398560161629/10000000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_log_of_witnesses h22 ⟨785799114021, 500000000000, -1⟩ ⟨3933705654593, 2500000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := v30 * v116
  have h118 : (⟨(-1131512462259/10000000000000:ℚ), (-1120798775603/10000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h116) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := p * v118
  have h120 : (⟨(-714267241801/2000000000000:ℚ), (-3534018639323/10000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p - v0
  have h122 : (⟨(689/320:ℚ), (69/32:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := v22 ^ v122
  have h124 : (⟨(2973277889501/5000000000000:ℚ), (5966408220219/10000000000000:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (785799114021/1000000000000:ℚ) (5946555779002,5951036971769)) (right:=powerIntervalFromScaled (3933705654593/5000000000000:ℚ) (5961937774254,5966408220219)) h22 h122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v4 * v124
  have h126 : (⟨(8919833668503/5000000000000:ℚ), (17899224660657/10000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h124) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v120 - v126
  have h128 : (⟨(-10735280434831/5000000000000:ℚ), (-21373685976329/10000000000000:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h120 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v2 * v40
  have h130 : (⟨(1834099782827/1250000000000:ℚ), (7347009375349/5000000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h40) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v128 / v130
  have h132 : (⟨(-2926580258977/2000000000000:ℚ), (-14545840956759/10000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h128 h130 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := Real.log v40
  have h134 : (⟨(-1548684761539/5000000000000:ℚ), (-3082917502781/10000000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_log_of_witnesses h40 ⟨1834099782827, 1250000000000, -1⟩ ⟨7347009375349, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := v132 - v134
  have h136 : (⟨(-1443747974013/1250000000000:ℚ), (-11448471433681/10000000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h132 h134) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v4 * v60
  have h138 : (⟨(1395867498981/5000000000000:ℚ), (1403417668383/5000000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h60) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v0 - v22
  have h140 : (⟨(1066294345407/5000000000000:ℚ), (214200885979/1000000000000:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h22) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v140 * v46
  have h142 : (⟨(1933061180941/10000000000000:ℚ), (1942678156463/10000000000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h140 h46) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v136
  have h144 : (⟨(-2243790122043/10000000000000:ℚ), (-553264892739/2500000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h136) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v138 + v144
  have h146 : (⟨(547944875919/10000000000000:ℚ), (59377576581/1000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_add h138 h144) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v60 * v60
  have h148 : (⟨(2164940083/250000000000:ℚ), (43768470043/5000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v2 * v148
  have h150 : (⟨(2164940083/125000000000:ℚ), (43768470043/2500000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h148) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v146 / v150
  have h152 : (⟨(31297922647323/10000000000000:ℚ), (17141807135697/5000000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h146 h150 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h22Lo : (785799114021/1000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  have h48Hi : v48≤(2959617720201/2000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h46Hi : v46≤(4534710833673/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.2
  have h114Lo : (1723471758003/500000000000 : ℝ)≤v114 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h114.1
  have h152Hi : v152≤(17141807135697/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h152.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(785799114021/1000000000000 : ℝ)).trans_le h22Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (2959617720201/2000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h46Hi.trans_lt (by norm_num : (4534710833673/5000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (33/10 : ℝ)≤(1723471758003/500000000000 : ℝ)).trans h114Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h152Hi.trans ((by norm_num : (17141807135697/5000000000000 : ℝ)≤(1723471758003/500000000000 : ℝ)).trans h114Lo))
theorem lower310RateCell18 (p : ℝ) (ha : (101/32 : ℝ)≤p) (hb : p≤(1011/320 : ℝ)) :
    0<affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p ∧ normalizedCyclicB p (3393/4000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p)<1 ∧
    (33/10 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p) (3 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) := by
  have hpI : (⟨(101/32:ℚ), (1011/320:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (3393/4000 : ℝ)
  have h6 : (⟨(3393/4000:ℚ), (3393/4000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3393/4000:ℚ)
  let v8 : ℝ := (607/4000 : ℝ)
  have h8 : (⟨(607/4000:ℚ), (607/4000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (607/4000:ℚ)
  let v10 : ℝ := (4607/4000 : ℝ)
  have h10 : (⟨(4607/4000:ℚ), (4607/4000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4607/4000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(320/1011:ℚ), (32/101:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (401523/500000 : ℝ)
  have h14 : (⟨(401523/500000:ℚ), (401523/500000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (401523/500000:ℚ)
  let v16 : ℝ := (10/31 : ℝ)
  have h16 : (⟨(10/31:ℚ), (10/31:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (10/31:ℚ)
  let v18 : ℝ := v16 - v12
  have h18 : (⟨(18/3131:ℚ), (190/31341:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h12) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(172468859789/10000000000000:ℚ), (36374078683/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 - v20
  have h22 : (⟨(1569717921317/2000000000000:ℚ), (7857991140211/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(148634663803/250000000000:ℚ), (594844512289/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3393/4000:ℚ) (5945386552120,5948445122890)) (right:=powerIntervalFromScaled (3393/4000:ℚ) (5945386552120,5948445122890)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ p
  have h26 : (⟨(3234361053/1250000000000:ℚ), (26027799861/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (607/4000:ℚ) (25874888424,26027799861)) (right:=powerIntervalFromScaled (607/4000:ℚ) (25874888424,26027799861)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v2 ^ p
  have h28 : (⟨(8915093940767/1000000000000:ℚ), (89344257210649/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (89150939407670,89344257210649)) (right:=powerIntervalFromScaled (2:ℚ) (89150939407670,89344257210649)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v22 ^ p
  have h30 : (⟨(930330529849/2000000000000:ℚ), (4672798262621/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1569717921317/2000000000000:ℚ) (4651652649245,4655175447042)) (right:=powerIntervalFromScaled (7857991140211/10000000000000:ℚ) (4669279596902,4672798262621)) h22 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 + v2
  have h32 : (⟨(648634663803/250000000000:ℚ), (2594844512289/1000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h2) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v2 * v26
  have h34 : (⟨(3234361053/625000000000:ℚ), (26027799861/5000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 + v28
  have h36 : (⟨(44601344592259/5000000000000:ℚ), (89396312810371/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_add h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 + v30
  have h38 : (⟨(2930330529849/2000000000000:ℚ), (14672798262621/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v38 / v2
  have h40 : (⟨(3662913162311/5000000000000:ℚ), (7336399131311/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v32 ^ v12
  have h42 : (⟨(13522519388947/10000000000000:ℚ), (6763532745179/5000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (648634663803/250000000000:ℚ) (13522519388947,13526560297877)) (right:=powerIntervalFromScaled (2594844512289/1000000000000:ℚ) (13523023930952,13527065490358)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v36 ^ v12
  have h44 : (⟨(19989963953449/10000000000000:ℚ), (20017424177871/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44601344592259/5000000000000:ℚ) (19989963953449,20003677520186)) (right:=powerIntervalFromScaled (89396312810371/10000000000000:ℚ) (20003687594651,20017424177871)) h36 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v40 ^ v12
  have h46 : (⟨(9061128616779/10000000000000:ℚ), (453307491879/500000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3662913162311/5000000000000:ℚ) (9061128616779,9062012289385)) (right:=powerIntervalFromScaled (7336399131311/10000000000000:ℚ) (9065269858625,9066149837580)) h40 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v42
  have h48 : (⟨(14777753510321/10000000000000:ℚ), (740151431923/500000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 ^ v12
  have h50 : (⟨(14158511823749/10000000000000:ℚ), (14163387268877/10000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14158511823749,14163387268877)) (right:=powerIntervalFromScaled (3:ℚ) (14158511823749,14163387268877)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v50 * v10
  have h52 : (⟨(8153532996501/5000000000000:ℚ), (1631268128693/1000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h50 h10) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 / v4
  have h54 : (⟨(2717844332167/5000000000000:ℚ), (5437560428977/10000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h52 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v42
  have h56 : (⟨(251148737147/625000000000:ℚ), (4021114906607/10000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v48
  have h58 : (⟨(259848568077/500000000000:ℚ), (5222246489679/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v0 - v46
  have h60 : (⟨(46692508121/500000000000:ℚ), (938871383221/10000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h46) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := Real.log v6
  have h62 : (⟨(-822899376589/5000000000000:ℚ), (-1645798753177/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_log_of_witnesses h6 ⟨3393, 2000, -1⟩ ⟨3393, 2000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v24 * v62
  have h64 : (⟨(-978994356661/10000000000000:ℚ), (-978490977463/10000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h24 h62) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := p * v64
  have h66 : (⟨(-386626286947/1250000000000:ℚ), (-3088362147617/10000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 / v32
  have h68 : (⟨(-1192123420233/10000000000000:ℚ), (-1190191602229/10000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h32 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := Real.log v32
  have h70 : (⟨(297940224569/312500000000:ℚ), (9535265966297/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_log_of_witnesses h32 ⟨648634663803, 500000000000, 1⟩ ⟨2594844512289, 2000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 - v70
  have h72 : (⟨(-1072738938653/1000000000000:ℚ), (-10724278788437/10000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h68 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := Real.log v8
  have h74 : (⟨(-9427604245213/5000000000000:ℚ), (-754208339617/400000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_log_of_witnesses h8 ⟨607, 500, -3⟩ ⟨607, 500, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v26 * v74
  have h76 : (⟨(-49075959293/10000000000000:ℚ), (-4878764159/1000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v2 * v76
  have h78 : (⟨(-49075959293/5000000000000:ℚ), (-4878764159/500000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := Real.log v2
  have h80 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v28 * v80
  have h82 : (⟨(15448680573673/2500000000000:ℚ), (61928719984789/10000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v78 + v82
  have h84 : (⟨(30848285188053/5000000000000:ℚ), (61831144701609/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_add h78 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := p * v84
  have h86 : (⟨(12170612515599/625000000000:ℚ), (97673886395823/5000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := v86 / v36
  have h88 : (⟨(217827552533/100000000000:ℚ), (10949657155939/5000000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h86 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := Real.log v36
  have h90 : (⟨(21883260939459/10000000000000:ℚ), (21904943446031/10000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_log_of_witnesses h36 ⟨44601344592259, 40000000000000, 3⟩ ⟨89396312810371, 80000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := v88 - v90
  have h92 : (⟨(-122188192731/10000000000000:ℚ), (16053372419/10000000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h88 h90) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := Real.log v4
  have h94 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := v94 + v72
  have h96 : (⟨(258733500151/10000000000000:ℚ), (52368819649/2000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_of_endpoints (RatInterval.contains_add h94 h72) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v56 * v96
  have h98 : (⟨(3249029591/312500000000:ℚ), (105290520667/10000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h56 h96) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v98 * v58
  have h100 : (⟨(54032363959/10000000000000:ℚ), (10997061039/2000000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h98 h58) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v0 - v56
  have h102 : (⟨(5978885093393/10000000000000:ℚ), (373851262853/625000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h56) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v102 * v48
  have h104 : (⟨(8835449017669/10000000000000:ℚ), (442730476043/500000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h102 h48) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v92 - v72
  have h106 : (⟨(5301045297853/5000000000000:ℚ), (10743442758949/10000000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h92 h72) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v104 * v106
  have h108 : (⟨(4683711546953/5000000000000:ℚ), (9512899054021/10000000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h106) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v100 + v108
  have h110 : (⟨(1884291091573/2000000000000:ℚ), (597992772451/625000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_add h100 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v58 * v58
  have h112 : (⟨(1350425566633/5000000000000:ℚ), (2727185839897/10000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h58) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v110 / v112
  have h114 : (⟨(8636609320893/2500000000000:ℚ), (8856360353751/2500000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h110 h112 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := Real.log v22
  have h116 : (⟨(-242251245293/1000000000000:ℚ), (-2410540993449/10000000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_log_of_witnesses h22 ⟨1569717921317, 1000000000000, -1⟩ ⟨7857991140211, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := v30 * v116
  have h118 : (⟨(-1131991198123/10000000000000:ℚ), (-1121299939829/10000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h116) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := p * v118
  have h120 : (⟨(-357638469157/1000000000000:ℚ), (-707820587017/2000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p - v0
  have h122 : (⟨(69/32:ℚ), (691/320:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := v22 ^ v122
  have h124 : (⟨(2963368504669/5000000000000:ℚ), (2973277889503/5000000000000:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1569717921317/2000000000000:ℚ) (5926737009338,5931225456274)) (right:=powerIntervalFromScaled (7857991140211/10000000000000:ℚ) (5942077960624,5946555779006)) h22 h122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v4 * v124
  have h126 : (⟨(8890105514007/5000000000000:ℚ), (8919833668509/5000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h124) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v120 - v126
  have h128 : (⟨(-5354013007147/2500000000000:ℚ), (-21319313963099/10000000000000:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h120 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v2 * v40
  have h130 : (⟨(3662913162311/2500000000000:ℚ), (7336399131311/5000000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h40) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v128 / v130
  have h132 : (⟨(-456775520083/312500000000:ℚ), (-7264910748963/5000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h128 h130 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := Real.log v40
  have h134 : (⟨(-3111791356313/10000000000000:ℚ), (-3097369523073/10000000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_log_of_witnesses h40 ⟨3662913162311, 2500000000000, -1⟩ ⟨7336399131311, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := v132 - v134
  have h136 : (⟨(-11519447119583/10000000000000:ℚ), (-11418030141613/10000000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h132 h134) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v4 * v60
  have h138 : (⟨(140077524363/500000000000:ℚ), (2816614149663/10000000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h60) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v0 - v22
  have h140 : (⟨(2142008859789/10000000000000:ℚ), (430282078683/2000000000000:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h22) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v140 * v46
  have h142 : (⟨(970450888841/5000000000000:ℚ), (1950500898883/10000000000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h140 h46) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v136
  have h144 : (⟨(-2246869196139/10000000000000:ℚ), (-554031874987/2500000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h136) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v138 + v144
  have h146 : (⟨(554681291121/10000000000000:ℚ), (120097329943/2000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_add h138 h144) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v60 * v60
  have h148 : (⟨(17441522517/2000000000000:ℚ), (2754623357/312500000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v2 * v148
  have h150 : (⟨(17441522517/1000000000000:ℚ), (2754623357/156250000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h148) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v146 / v150
  have h152 : (⟨(983221439301/312500000000:ℚ), (34428568327663/10000000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h146 h150 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h22Lo : (1569717921317/2000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  have h48Hi : v48≤(740151431923/500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h46Hi : v46≤(453307491879/500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.2
  have h114Lo : (8636609320893/2500000000000 : ℝ)≤v114 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h114.1
  have h152Hi : v152≤(34428568327663/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h152.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(1569717921317/2000000000000 : ℝ)).trans_le h22Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (740151431923/500000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h46Hi.trans_lt (by norm_num : (453307491879/500000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (33/10 : ℝ)≤(8636609320893/2500000000000 : ℝ)).trans h114Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h152Hi.trans ((by norm_num : (34428568327663/10000000000000 : ℝ)≤(8636609320893/2500000000000 : ℝ)).trans h114Lo))
theorem lower310RateCell19 (p : ℝ) (ha : (1011/320 : ℝ)≤p) (hb : p≤(253/80 : ℝ)) :
    0<affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p ∧ normalizedCyclicB p (3393/4000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p)<1 ∧
    (33/10 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p) (3 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) := by
  have hpI : (⟨(1011/320:ℚ), (253/80:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (3393/4000 : ℝ)
  have h6 : (⟨(3393/4000:ℚ), (3393/4000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3393/4000:ℚ)
  let v8 : ℝ := (607/4000 : ℝ)
  have h8 : (⟨(607/4000:ℚ), (607/4000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (607/4000:ℚ)
  let v10 : ℝ := (4607/4000 : ℝ)
  have h10 : (⟨(4607/4000:ℚ), (4607/4000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4607/4000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(80/253:ℚ), (320/1011:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (401523/500000 : ℝ)
  have h14 : (⟨(401523/500000:ℚ), (401523/500000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (401523/500000:ℚ)
  let v16 : ℝ := (10/31 : ℝ)
  have h16 : (⟨(10/31:ℚ), (10/31:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (10/31:ℚ)
  let v18 : ℝ := v16 - v12
  have h18 : (⟨(190/31341:ℚ), (50/7843:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h12) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(90935196707/5000000000000:ℚ), (95626673467/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 - v20
  have h22 : (⟨(3919603326533/5000000000000:ℚ), (3924294803293/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(742791194251/1250000000000:ℚ), (5945386552123/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3393/4000:ℚ) (5942329554008,5945386552123)) (right:=powerIntervalFromScaled (3393/4000:ℚ) (5942329554008,5945386552123)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ p
  have h26 : (⟨(12861437667/5000000000000:ℚ), (25874888427/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (607/4000:ℚ) (25722875334,25874888427)) (right:=powerIntervalFromScaled (607/4000:ℚ) (25722875334,25874888427)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v2 ^ p
  have h28 : (⟨(44672128605323/5000000000000:ℚ), (358151976841/40000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (89344257210646,89537994210250)) (right:=powerIntervalFromScaled (2:ℚ) (89344257210646,89537994210250)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v22 ^ p
  have h30 : (⟨(4630581774809/10000000000000:ℚ), (18606610597/40000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3919603326533/5000000000000:ℚ) (4630581774809,4634105938163)) (right:=powerIntervalFromScaled (3924294803293/5000000000000:ℚ) (4648132517325,4651652649250)) h22 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 + v2
  have h32 : (⟨(3242791194251/1250000000000:ℚ), (25945386552123/10000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h2) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v2 * v26
  have h34 : (⟨(12861437667/2500000000000:ℚ), (25874888427/5000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 + v28
  have h36 : (⟨(44697851480657/5000000000000:ℚ), (2799679499597/312500000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_add h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 + v30
  have h38 : (⟨(14630581774809/10000000000000:ℚ), (58606610597/40000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v38 / v2
  have h40 : (⟨(1828822721851/2500000000000:ℚ), (58606610597/80000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v32 ^ v12
  have h42 : (⟨(6758991997477/5000000000000:ℚ), (13522519388951/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3242791194251/1250000000000:ℚ) (13517983994954,13522015065749)) (right:=powerIntervalFromScaled (25945386552123/10000000000000:ℚ) (13518487669608,13522519388951)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v36 ^ v12
  have h44 : (⟨(19989944436687/10000000000000:ℚ), (5004344331213/2500000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44697851480657/5000000000000:ℚ) (19989944436687,20003644401725)) (right:=powerIntervalFromScaled (2799679499597/312500000000:ℚ) (20003654389062,20017377324852)) h36 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v40 ^ v12
  have h46 : (⟨(9057885303577/10000000000000:ℚ), (9062894301523/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1828822721851/2500000000000:ℚ) (9057885303577,9058770991553)) (right:=powerIntervalFromScaled (58606610597/80000000000:ℚ) (9062012289383,9062894301523)) h40 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v42
  have h48 : (⟨(1478270717291/1000000000000:ℚ), (7403980257827/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 ^ v12
  have h50 : (⟨(3538411921797/2500000000000:ℚ), (1769813977969/1250000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14153647687188,14158511823752)) (right:=powerIntervalFromScaled (3:ℚ) (14153647687188,14158511823752)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v50 * v10
  have h52 : (⟨(8150731861859/5000000000000:ℚ), (16307065993007/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h50 h10) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 / v4
  have h54 : (⟨(5433821241239/10000000000000:ℚ), (339730541521/625000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h52 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v42
  have h56 : (⟨(160733990019/400000000000:ℚ), (1005269843929/2500000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v48
  have h58 : (⟨(2596019742173/5000000000000:ℚ), (521729282709/1000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v0 - v46
  have h60 : (⟨(937105698477/10000000000000:ℚ), (942114696423/10000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h46) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := Real.log v6
  have h62 : (⟨(-822899376589/5000000000000:ℚ), (-1645798753177/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_log_of_witnesses h6 ⟨3393, 2000, -1⟩ ⟨3393, 2000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v24 * v62
  have h64 : (⟨(-195698195493/2000000000000:ℚ), (-195597571419/2000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h24 h62) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := p * v64
  have h66 : (⟨(-1547238858117/5000000000000:ℚ), (-3089830386009/10000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 / v32
  have h68 : (⟨(-596414772581/5000000000000:ℚ), (-595448901831/5000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h32 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := Real.log v32
  have h70 : (⟨(2383227218341/2500000000000:ℚ), (953408718621/1000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_log_of_witnesses h32 ⟨3242791194251, 2500000000000, 1⟩ ⟨25945386552123, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 - v70
  have h72 : (⟨(-2681729182843/2500000000000:ℚ), (-5361903338513/5000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h68 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := Real.log v8
  have h74 : (⟨(-9427604245213/5000000000000:ℚ), (-754208339617/400000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_log_of_witnesses h8 ⟨607, 500, -3⟩ ⟨607, 500, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v26 * v74
  have h76 : (⟨(-12196910399/2500000000000:ℚ), (-48501017739/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v2 * v76
  have h78 : (⟨(-12196910399/1250000000000:ℚ), (-48501017739/5000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := Real.log v2
  have h80 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v28 * v80
  have h82 : (⟨(61928719984777/10000000000000:ℚ), (62063008239833/10000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v78 + v82
  have h84 : (⟨(12366228940317/2000000000000:ℚ), (12393201240871/2000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_add h78 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := p * v84
  have h86 : (⟨(19534777279157/1000000000000:ℚ), (195967494621273/10000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := v86 / v36
  have h88 : (⟨(174437621181/80000000000:ℚ), (1370084691781/625000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h86 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := Real.log v36
  have h90 : (⟨(4380975045441/2000000000000:ℚ), (21926557560057/10000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_log_of_witnesses h36 ⟨44697851480657, 40000000000000, 3⟩ ⟨2799679499597, 2500000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := v88 - v90
  have h92 : (⟨(-7615932027/625000000000:ℚ), (16479841291/10000000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h88 h90) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := Real.log v4
  have h94 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := v94 + v72
  have h96 : (⟨(259206155309/10000000000000:ℚ), (32789526207/1250000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_of_endpoints (RatInterval.contains_add h94 h72) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v56 * v96
  have h98 : (⟨(2083161979/200000000000:ℚ), (105479430057/10000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h56 h96) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v98 * v58
  have h100 : (⟨(13519824059/2500000000000:ℚ), (11006341477/2000000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h98 h58) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v0 - v56
  have h102 : (⟨(1494730156071/2500000000000:ℚ), (239266009981/400000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h56) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v102 * v48
  have h104 : (⟨(4419231639943/5000000000000:ℚ), (4428802035671/5000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h102 h48) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v92 - v72
  have h106 : (⟨(5300975882297/5000000000000:ℚ), (10743396572663/10000000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h92 h72) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v104 * v106
  have h108 : (⟨(1171312017081/1250000000000:ℚ), (9516075322207/10000000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h106) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v100 + v108
  have h110 : (⟨(2356143858221/2500000000000:ℚ), (1196388378699/1250000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_add h100 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v58 * v58
  have h112 : (⟨(26957274007/100000000000:ℚ), (2722014444361/10000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h58) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v110 / v112
  have h114 : (⟨(34623532040427/10000000000000:ℚ), (3550472880569/1000000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h110 h112 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := Real.log v22
  have h116 : (⟨(-243447455963/1000000000000:ℚ), (-2422512452927/10000000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_log_of_witnesses h22 ⟨3919603326533, 2500000000000, -1⟩ ⟨3924294803293, 2500000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := v30 * v116
  have h118 : (⟨(-283108250871/2500000000000:ℚ), (-1121764201377/10000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h116) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := p * v118
  have h120 : (⟨(-3581319373519/10000000000000:ℚ), (-141762950949/400000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p - v0
  have h122 : (⟨(691/320:ℚ), (173/80:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := v22 ^ v122
  have h124 : (⟨(295347602107/500000000000:ℚ), (5926737009343/10000000000000:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3919603326533/5000000000000:ℚ) (5906952042140,5911447603375)) (right:=powerIntervalFromScaled (3924294803293/5000000000000:ℚ) (5922251959034,5926737009343)) h22 h122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v4 * v124
  have h126 : (⟨(886042806321/500000000000:ℚ), (17780211028029/10000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h124) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v120 - v126
  have h128 : (⟨(-5340382600387/2500000000000:ℚ), (-4252985980029/2000000000000:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h120 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v2 * v40
  have h130 : (⟨(1828822721851/1250000000000:ℚ), (58606610597/40000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h40) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v128 / v130
  have h132 : (⟨(-14600602170401/10000000000000:ℚ), (-2902734648331/2000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h128 h130 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := Real.log v40
  have h134 : (⟨(-1563091467169/5000000000000:ℚ), (-777947839077/2500000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_log_of_witnesses h40 ⟨1828822721851, 1250000000000, -1⟩ ⟨58606610597, 40000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := v132 - v134
  have h136 : (⟨(-11488810814093/10000000000000:ℚ), (-11387490307317/10000000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h132 h134) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v4 * v60
  have h138 : (⟨(2811317095431/10000000000000:ℚ), (2826344089269/10000000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h60) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v0 - v22
  have h140 : (⟨(1075705196707/5000000000000:ℚ), (1080396673467/5000000000000:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h22) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v140 * v46
  have h142 : (⟨(974361429223/5000000000000:ℚ), (195830417107/1000000000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h140 h46) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v136
  have h144 : (⟨(-562464653447/2500000000000:ℚ), (-110955313311/500000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h136) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v138 + v144
  have h146 : (⟨(561458481643/10000000000000:ℚ), (607237823049/10000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_add h138 h144) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v60 * v60
  have h148 : (⟨(87816709011/10000000000000:ℚ), (44379005061/5000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v2 * v148
  have h150 : (⟨(87816709011/5000000000000:ℚ), (44379005061/2500000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h148) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v146 / v150
  have h152 : (⟨(6325721823543/2000000000000:ℚ), (17287080952127/5000000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h146 h150 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h22Lo : (3919603326533/5000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  have h48Hi : v48≤(7403980257827/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h46Hi : v46≤(9062894301523/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.2
  have h114Lo : (34623532040427/10000000000000 : ℝ)≤v114 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h114.1
  have h152Hi : v152≤(17287080952127/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h152.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(3919603326533/5000000000000 : ℝ)).trans_le h22Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (7403980257827/5000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h46Hi.trans_lt (by norm_num : (9062894301523/10000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (33/10 : ℝ)≤(34623532040427/10000000000000 : ℝ)).trans h114Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h152Hi.trans ((by norm_num : (17287080952127/5000000000000 : ℝ)≤(34623532040427/10000000000000 : ℝ)).trans h114Lo))
theorem lower310RateCell20 (p : ℝ) (ha : (253/80 : ℝ)≤p) (hb : p≤(405/128 : ℝ)) :
    0<affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p ∧ normalizedCyclicB p (3393/4000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p)<1 ∧
    (33/10 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p) (3 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) := by
  have hpI : (⟨(253/80:ℚ), (405/128:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (3393/4000 : ℝ)
  have h6 : (⟨(3393/4000:ℚ), (3393/4000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3393/4000:ℚ)
  let v8 : ℝ := (607/4000 : ℝ)
  have h8 : (⟨(607/4000:ℚ), (607/4000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (607/4000:ℚ)
  let v10 : ℝ := (4607/4000 : ℝ)
  have h10 : (⟨(4607/4000:ℚ), (4607/4000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4607/4000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(128/405:ℚ), (80/253:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (401523/500000 : ℝ)
  have h14 : (⟨(401523/500000:ℚ), (401523/500000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (401523/500000:ℚ)
  let v16 : ℝ := (10/31 : ℝ)
  have h16 : (⟨(10/31:ℚ), (10/31:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (10/31:ℚ)
  let v18 : ℝ := v16 - v12
  have h18 : (⟨(50/7843:ℚ), (82/12555:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h12) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(191253346933/10000000000000:ℚ), (97968936679/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 - v20
  have h22 : (⟨(3917261063321/5000000000000:ℚ), (7839206653067/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(2970400822223/5000000000000:ℚ), (5942329554011/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3393/4000:ℚ) (5940801644446,5942329554011)) (right:=powerIntervalFromScaled (3393/4000:ℚ) (5940801644446,5942329554011)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ p
  have h26 : (⟨(25647204017/10000000000000:ℚ), (25722875337/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (607/4000:ℚ) (25647204017,25722875337)) (right:=powerIntervalFromScaled (607/4000:ℚ) (25647204017,25722875337)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v2 ^ p
  have h28 : (⟨(89537994210247/10000000000000:ℚ), (8963502019277/1000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (89537994210247,89635020192770)) (right:=powerIntervalFromScaled (2:ℚ) (89537994210247,89635020192770)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v22 ^ p
  have h30 : (⟨(46200743221/100000000000:ℚ), (4630581774813/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3917261063321/5000000000000:ℚ) (4620074322100,4621836387746)) (right:=powerIntervalFromScaled (7839206653067/10000000000000:ℚ) (4628820698288,4630581774813)) h22 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 + v2
  have h32 : (⟨(12970400822223/5000000000000:ℚ), (25942329554011/10000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h2) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v2 * v26
  have h34 : (⟨(25647204017/5000000000000:ℚ), (25722875337/5000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 + v28
  have h36 : (⟨(89589288618281/10000000000000:ℚ), (22421616485861/2500000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_add h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 + v30
  have h38 : (⟨(146200743221/100000000000:ℚ), (14630581774813/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v38 / v2
  have h40 : (⟨(146200743221/200000000000:ℚ), (7315290887407/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v32 ^ v12
  have h42 : (⟨(540628812067/400000000000:ℚ), (6758991997479/5000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (12970400822223/5000000000000:ℚ) (13515720301675,13517732239545)) (right:=powerIntervalFromScaled (25942329554011/10000000000000:ℚ) (13515971895311,13517983994958)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v36 ^ v12
  have h44 : (⟨(1999677448427/1000000000000:ℚ), (20010480688703/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (89589288618281/10000000000000:ℚ) (19996774484270,20003622238799)) (right:=powerIntervalFromScaled (22421616485861/2500000000000:ℚ) (20003627200040,20010480688703)) h36 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v40 ^ v12
  have h46 : (⟨(9056713295313/10000000000000:ℚ), (9059213211887/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (146200743221/200000000000:ℚ) (9056713295313,9057156431279)) (right:=powerIntervalFromScaled (7315290887407/10000000000000:ℚ) (9058770991551,9059213211887)) h40 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v42
  have h48 : (⟨(14792719455599/10000000000000:ℚ), (1850667245443/1250000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 ^ v12
  have h50 : (⟨(707560992371/500000000000:ℚ), (14153647687191/10000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14151219847420,14153647687191)) (right:=powerIntervalFromScaled (3:ℚ) (14151219847420,14153647687191)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v50 * v10
  have h52 : (⟨(3259733491853/2000000000000:ℚ), (16301463723723/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h50 h10) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 / v4
  have h54 : (⟨(84888893017/156250000000:ℚ), (5433821241241/10000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h52 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v42
  have h56 : (⟨(2009504211247/5000000000000:ℚ), (2010185591281/5000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v48
  have h58 : (⟨(649332754557/1250000000000:ℚ), (5207280544401/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v0 - v46
  have h60 : (⟨(940786788113/10000000000000:ℚ), (943286704687/10000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h46) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := Real.log v6
  have h62 : (⟨(-822899376589/5000000000000:ℚ), (-1645798753177/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_log_of_witnesses h6 ⟨3393, 2000, -1⟩ ⟨3393, 2000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v24 * v62
  have h64 : (⟨(-977987857097/10000000000000:ℚ), (-97773639393/1000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h24 h62) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := p * v64
  have h66 : (⟨(-96700459503/312500000000:ℚ), (-3092091345803/10000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 / v32
  have h68 : (⟨(-119287551191/1000000000000:ℚ), (-119190967001/1000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h32 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := Real.log v32
  have h70 : (⟨(4766159946059/5000000000000:ℚ), (4766454436683/5000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_log_of_witnesses h32 ⟨12970400822223, 10000000000000, 1⟩ ⟨25942329554011, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 - v70
  have h72 : (⟨(-2681446096319/2500000000000:ℚ), (-670264347633/625000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h68 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := Real.log v8
  have h74 : (⟨(-9427604245213/5000000000000:ℚ), (-754208339617/400000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_log_of_witnesses h8 ⟨607, 500, -3⟩ ⟨607, 500, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v26 * v74
  have h76 : (⟨(-24250508873/5000000000000:ℚ), (-48358337893/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v2 * v76
  have h78 : (⟨(-24250508873/2500000000000:ℚ), (-48358337893/5000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := Real.log v2
  have h80 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v28 * v80
  have h82 : (⟨(62063008239821/10000000000000:ℚ), (31065130763029/5000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v78 + v82
  have h84 : (⟨(61966006204329/10000000000000:ℚ), (1938548276571/312500000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_add h78 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := p * v84
  have h86 : (⟨(19596749462119/1000000000000:ℚ), (98139006501407/5000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := v86 / v36
  have h88 : (⟨(10925143083727/5000000000000:ℚ), (21908647342777/10000000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h86 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := Real.log v36
  have h90 : (⟨(4385301346339/2000000000000:ℚ), (2193734783343/1000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_log_of_witnesses h36 ⟨89589288618281, 80000000000000, 3⟩ ⟨22421616485861, 20000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := v88 - v90
  have h92 : (⟨(-10882708247/1250000000000:ℚ), (-8929694459/5000000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h88 h90) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := Real.log v4
  have h94 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := v94 + v72
  have h96 : (⟨(52067700281/2000000000000:ℚ), (130946662277/5000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_of_endpoints (RatInterval.contains_add h94 h72) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v56 * v96
  have h98 : (⟨(13078782873/1250000000000:ℚ), (21058167499/2000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h56 h96) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v98 * v58
  have h100 : (⟨(27175942749/5000000000000:ℚ), (342674331/62500000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h98 h58) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v0 - v56
  have h102 : (⟨(2989814408719/5000000000000:ℚ), (2990495788753/5000000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h56) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v102 * v48
  have h104 : (⟨(8845497154497/10000000000000:ℚ), (8855060166209/10000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h102 h48) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v92 - v72
  have h106 : (⟨(1329645987019/1250000000000:ℚ), (5353962498179/5000000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h92 h72) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v104 * v106
  have h108 : (⟨(9409103835731/10000000000000:ℚ), (9481932009801/10000000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h106) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v100 + v108
  have h110 : (⟨(9463455721229/10000000000000:ℚ), (9536759902761/10000000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_add h100 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v58 * v58
  have h112 : (⟨(2698451367299/10000000000000:ℚ), (271157706681/1000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h58) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v110 / v112
  have h114 : (⟨(17450095439039/5000000000000:ℚ), (2208850235901/625000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h110 h112 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := Real.log v22
  have h116 : (⟨(-2440452111787/10000000000000:ℚ), (-608618639907/2500000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_log_of_witnesses h22 ⟨3917261063321, 2500000000000, -1⟩ ⟨7839206653067, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := v30 * v116
  have h118 : (⟨(-226014261423/2000000000000:ℚ), (-562372670037/5000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h116) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := p * v118
  have h120 : (⟨(-3575616245169/10000000000000:ℚ), (-55578236531/156250000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p - v0
  have h122 : (⟨(173/80:ℚ), (277/128:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := v22 ^ v122
  have h124 : (⟨(5897072275013/10000000000000:ℚ), (1181390408429/2000000000000:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3917261063321/5000000000000:ℚ) (5897072275013,5899321379193)) (right:=powerIntervalFromScaled (7839206653067/10000000000000:ℚ) (5904705543739,5906952042145)) h22 h122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v4 * v124
  have h126 : (⟨(17691216825039/10000000000000:ℚ), (3544171225287/2000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h124) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v120 - v126
  have h128 : (⟨(-5324118092901/2500000000000:ℚ), (-21248223963023/10000000000000:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h120 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v2 * v40
  have h130 : (⟨(146200743221/100000000000:ℚ), (7315290887407/5000000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h40) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v128 / v130
  have h132 : (⟨(-2913319303639/2000000000000:ℚ), (-14523157240131/10000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h128 h130 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := Real.log v40
  have h134 : (⟨(-24479432473/78125000000:ℚ), (-3126182934333/10000000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_log_of_witnesses h40 ⟨146200743221, 100000000000, -1⟩ ⟨7315290887407, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := v132 - v134
  have h136 : (⟨(-5720206791931/5000000000000:ℚ), (-11389789883587/10000000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h132 h134) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v4 * v60
  have h138 : (⟨(2822360364339/10000000000000:ℚ), (2829860114061/10000000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h60) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v0 - v22
  have h140 : (⟨(2160793346933/10000000000000:ℚ), (1082738936679/5000000000000:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h22) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v140 * v46
  have h142 : (⟨(1956968583359/10000000000000:ℚ), (980876288019/5000000000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h140 h46) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v136
  have h144 : (⟨(-2244326081909/10000000000000:ℚ), (-2228946097323/10000000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h136) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v138 + v144
  have h146 : (⟨(57803428243/1000000000000:ℚ), (300457008369/5000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_add h138 h144) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v60 * v60
  have h148 : (⟨(22126994517/2500000000000:ℚ), (22244745181/2500000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v2 * v148
  have h150 : (⟨(22126994517/1250000000000:ℚ), (22244745181/1250000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h148) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v146 / v150
  have h152 : (⟨(8120376825609/2500000000000:ℚ), (4243360527033/1250000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h146 h150 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h22Lo : (3917261063321/5000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  have h48Hi : v48≤(1850667245443/1250000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h46Hi : v46≤(9059213211887/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.2
  have h114Lo : (17450095439039/5000000000000 : ℝ)≤v114 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h114.1
  have h152Hi : v152≤(4243360527033/1250000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h152.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(3917261063321/5000000000000 : ℝ)).trans_le h22Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (1850667245443/1250000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h46Hi.trans_lt (by norm_num : (9059213211887/10000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (33/10 : ℝ)≤(17450095439039/5000000000000 : ℝ)).trans h114Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h152Hi.trans ((by norm_num : (4243360527033/1250000000000 : ℝ)≤(17450095439039/5000000000000 : ℝ)).trans h114Lo))
theorem lower310RateCell21 (p : ℝ) (ha : (405/128 : ℝ)≤p) (hb : p≤(1013/320 : ℝ)) :
    0<affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p ∧ normalizedCyclicB p (3393/4000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p)<1 ∧
    (33/10 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (31/10 : ℝ) (401523/500000 : ℝ) (3 : ℝ) p) (3 : ℝ)≤scaledCyclicExponentRate p (3393/4000 : ℝ) := by
  have hpI : (⟨(405/128:ℚ), (1013/320:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (3393/4000 : ℝ)
  have h6 : (⟨(3393/4000:ℚ), (3393/4000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3393/4000:ℚ)
  let v8 : ℝ := (607/4000 : ℝ)
  have h8 : (⟨(607/4000:ℚ), (607/4000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (607/4000:ℚ)
  let v10 : ℝ := (4607/4000 : ℝ)
  have h10 : (⟨(4607/4000:ℚ), (4607/4000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4607/4000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(320/1013:ℚ), (128/405:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (401523/500000 : ℝ)
  have h14 : (⟨(401523/500000:ℚ), (401523/500000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (401523/500000:ℚ)
  let v16 : ℝ := (10/31 : ℝ)
  have h16 : (⟨(10/31:ℚ), (10/31:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (10/31:ℚ)
  let v18 : ℝ := v16 - v12
  have h18 : (⟨(82/12555:ℚ), (210/31403:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h12) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(195937873357/10000000000000:ℚ), (50154443843/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 - v20
  have h22 : (⟨(1957460556157/2500000000000:ℚ), (7834522126643/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(46400579123/78125000000:ℚ), (5940801644449/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3393/4000:ℚ) (5939274127744,5940801644449)) (right:=powerIntervalFromScaled (3393/4000:ℚ) (5939274127744,5940801644449)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ p
  have h26 : (⟨(25571755309/10000000000000:ℚ), (1282360201/500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (607/4000:ℚ) (25571755309,25647204020)) (right:=powerIntervalFromScaled (607/4000:ℚ) (25571755309,25647204020)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v2 ^ p
  have h28 : (⟨(89635020192767/10000000000000:ℚ), (22433037828869/2500000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (89635020192767,89732151315476)) (right:=powerIntervalFromScaled (2:ℚ) (89635020192767,89732151315476)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v22 ^ p
  have h30 : (⟨(921917100589/2000000000000:ℚ), (924014864421/2000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1957460556157/2500000000000:ℚ) (4609585502945,4611347873508)) (right:=powerIntervalFromScaled (7834522126643/10000000000000:ℚ) (4618312928242,4620074322105)) h22 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 + v2
  have h32 : (⟨(202650579123/78125000000:ℚ), (25940801644449/10000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h2) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v2 * v26
  have h34 : (⟨(25571755309/5000000000000:ℚ), (1282360201/250000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 + v28
  have h36 : (⟨(17937232740677/2000000000000:ℚ), (22445861430879/2500000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_add h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 + v30
  have h38 : (⟨(2921917100589/2000000000000:ℚ), (2924014864421/2000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v38 / v2
  have h40 : (⟨(456549546967/625000000000:ℚ), (7310037161053/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v32 ^ v12
  have h42 : (⟨(6756729635697/5000000000000:ℚ), (6757860150839/5000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (202650579123/78125000000:ℚ) (13513459271394,13515468762601)) (right:=powerIntervalFromScaled (25940801644449/10000000000000:ℚ) (13513710648934,13515720301678)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v36 ^ v12
  have h44 : (⟨(4999190383287/2500000000000:ℚ), (10005230462179/5000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17937232740677/2000000000000:ℚ) (19996761533148,20003605894661)) (right:=powerIntervalFromScaled (22445861430879/2500000000000:ℚ) (20003610834402,20010460924358)) h36 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v40 ^ v12
  have h46 : (⟨(9055102289511/10000000000000:ℚ), (2264399787861/2500000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (456549546967/625000000000:ℚ) (9055102289511,9055545923095)) (right:=powerIntervalFromScaled (7310037161053/10000000000000:ℚ) (9057156431277,9057599151444)) h40 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v42
  have h48 : (⟨(14795187446033/10000000000000:ℚ), (2961560104261/2000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 ^ v12
  have h50 : (⟨(14148794820177/10000000000000:ℚ), (14151219847423/10000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14148794820177,14151219847423)) (right:=powerIntervalFromScaled (3:ℚ) (14148794820177,14151219847423)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v50 * v10
  have h52 : (⟨(8147937217069/5000000000000:ℚ), (1629866745927/1000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h50 h10) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 / v4
  have h54 : (⟨(678994768089/1250000000000:ℚ), (543288915309/1000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h52 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v42
  have h56 : (⟨(803798543247/2000000000000:ℚ), (2010177055327/5000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h42 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v48
  have h58 : (⟨(1038439895739/2000000000000:ℚ), (5204812553967/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v0 - v46
  have h60 : (⟨(235600212139/2500000000000:ℚ), (944897710489/10000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h46) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := Real.log v6
  have h62 : (⟨(-822899376589/5000000000000:ℚ), (-1645798753177/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_log_of_witnesses h6 ⟨3393, 2000, -1⟩ ⟨3393, 2000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v24 * v62
  have h64 : (⟨(-244434098483/2500000000000:ℚ), (-977484995421/10000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h24 h62) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := p * v64
  have h66 : (⟨(-3095146772041/10000000000000:ℚ), (-773205904581/2500000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 / v32
  have h68 : (⟨(-1193227981939/10000000000000:ℚ), (-47690486373/400000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h32 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := Real.log v32
  have h70 : (⟨(4765865513817/5000000000000:ℚ), (238307997303/250000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_log_of_witnesses h32 ⟨202650579123, 156250000000, 1⟩ ⟨25940801644449, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 - v70
  have h72 : (⟨(-10725547874059/10000000000000:ℚ), (-10723993186959/10000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h68 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := Real.log v8
  have h74 : (⟨(-9427604245213/5000000000000:ℚ), (-754208339617/400000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_log_of_witnesses h8 ⟨607, 500, -3⟩ ⟨607, 500, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v26 * v74
  have h76 : (⟨(-483583379/100000000000:ℚ), (-48216077781/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v2 * v76
  have h78 : (⟨(-483583379/50000000000:ℚ), (-48216077781/5000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := Real.log v2
  have h80 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v28 * v80
  have h82 : (⟨(31065130763023/5000000000000:ℚ), (31098793844953/5000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v78 + v82
  have h84 : (⟨(31016772425123/5000000000000:ℚ), (7762644441793/1250000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_add h78 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := p * v84
  have h86 : (⟨(196278013002731/10000000000000:ℚ), (24573621311051/1250000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := v86 / v36
  have h88 : (⟨(1093063489717/500000000000:ℚ), (5479913577823/2500000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h86 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := Real.log v36
  have h90 : (⟨(1371082133359/625000000000:ℚ), (2194815519257/1000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_log_of_witnesses h36 ⟨17937232740677, 16000000000000, 3⟩ ⟨22445861430879, 20000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := v88 - v90
  have h92 : (⟨(-8688539823/1000000000000:ℚ), (-4414955613/2500000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h88 h90) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := Real.log v4
  have h94 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := v94 + v72
  have h96 : (⟨(130287506311/5000000000000:ℚ), (262129699723/10000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_of_endpoints (RatInterval.contains_add h94 h72) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v56 * v96
  have h98 : (⟨(409081671/39062500000:ℚ), (105385421581/10000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h56 h96) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v98 * v58
  have h100 : (⟨(13593815289/2500000000000:ℚ), (2194045461/400000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h98 h58) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v0 - v56
  have h102 : (⟨(2989822944673/5000000000000:ℚ), (1196201456753/2000000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h56) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v102 * v48
  have h104 : (⟨(8846998179377/10000000000000:ℚ), (8856556277447/10000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h102 h48) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v92 - v72
  have h106 : (⟨(10637107788729/10000000000000:ℚ), (10707888051607/10000000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h92 h72) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v104 * v106
  have h108 : (⟨(1176330915509/1250000000000:ℚ), (4741750657083/5000000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h106) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v100 + v108
  have h110 : (⟨(2366255646307/2500000000000:ℚ), (9538352450691/10000000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_add h100 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v58 * v58
  have h112 : (⟨(10530834151/39062500000:ℚ), (1354503686097/5000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h58) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v110 / v112
  have h114 : (⟨(1397563208189/400000000000:ℚ), (17690521342497/5000000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h110 h112 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := Real.log v22
  have h116 : (⟨(-1223213666529/5000000000000:ℚ), (-488090422357/2000000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_log_of_witnesses h22 ⟨1957460556157, 1250000000000, -1⟩ ⟨7834522126643, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := v30 * v116
  have h118 : (⟨(-282566902559/2500000000000:ℚ), (-1124947267511/10000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h116) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := p * v118
  have h120 : (⟨(-1789001701827/5000000000000:ℚ), (-3559403463609/10000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p - v0
  have h122 : (⟨(277/128:ℚ), (693/320:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := v22 ^ v122
  have h124 : (⟨(1471800251749/2500000000000:ℚ), (2948536137509/5000000000000:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1957460556157/2500000000000:ℚ) (5887201006996,5889451844896)) (right:=powerIntervalFromScaled (7834522126643/10000000000000:ℚ) (5894824028305,5897072275018)) h22 h122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v4 * v124
  have h126 : (⟨(4415400755247/2500000000000:ℚ), (8845608412527/5000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h124) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v120 - v126
  have h128 : (⟨(-5317305057177/2500000000000:ℚ), (-21221006484597/10000000000000:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h120 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v2 * v40
  have h130 : (⟨(456549546967/312500000000:ℚ), (7310037161053/5000000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h40) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v128 / v130
  have h132 : (⟨(-14558400869363/10000000000000:ℚ), (-7257489263413/5000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h128 h130 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := Real.log v40
  have h134 : (⟨(-196284011857/625000000000:ℚ), (-1566683678269/5000000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_log_of_witnesses h40 ⟨456549546967, 312500000000, -1⟩ ⟨7310037161053, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := v132 - v134
  have h136 : (⟨(-457001340513/400000000000:ℚ), (-5687217168557/5000000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h132 h134) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v4 * v60
  have h138 : (⟨(706800636417/2500000000000:ℚ), (2834693131467/10000000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h60) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v0 - v22
  have h140 : (⟨(2165477873357/10000000000000:ℚ), (542539443843/2500000000000:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h22) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v140 * v46
  have h142 : (⟨(490215591223/2500000000000:ℚ), (1965641922471/10000000000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h140 h46) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v136
  have h144 : (⟨(-449150496769/2000000000000:ℚ), (-1115185010679/5000000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h136) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v138 + v144
  have h146 : (⟨(581450061823/10000000000000:ℚ), (604323110109/10000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_add h138 h144) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v60 * v60
  have h148 : (⟨(17762387187/2000000000000:ℚ), (89283168329/10000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v2 * v148
  have h150 : (⟨(17762387187/1000000000000:ℚ), (89283168329/5000000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h148) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v146 / v150
  have h152 : (⟨(32562131962007/10000000000000:ℚ), (17011314519461/5000000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h146 h150 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h22Lo : (1957460556157/2500000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  have h48Hi : v48≤(2961560104261/2000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h46Hi : v46≤(2264399787861/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.2
  have h114Lo : (1397563208189/400000000000 : ℝ)≤v114 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h114.1
  have h152Hi : v152≤(17011314519461/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h152.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(1957460556157/2500000000000 : ℝ)).trans_le h22Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (2961560104261/2000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h46Hi.trans_lt (by norm_num : (2264399787861/2500000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using ((by norm_num : (33/10 : ℝ)≤(1397563208189/400000000000 : ℝ)).trans h114Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(3393/4000 : ℝ)|=(607/4000 : ℝ) by norm_num, show |(2:ℝ)-(3393/4000 : ℝ)|=(4607/4000 : ℝ) by norm_num, show (1:ℝ)/(31/10 : ℝ)=(10/31 : ℝ) by norm_num] using (h152Hi.trans ((by norm_num : (17011314519461/5000000000000 : ℝ)≤(1397563208189/400000000000 : ℝ)).trans h114Lo))


end HlawkaSchatten.MiddlePrimal
end

open HlawkaSchatten.MiddlePrimal HlawkaSchatten.DiagonalConstruction

theorem solution : ∀ p : ℝ, (1003/320:ℝ)≤p → p≤(1013/320:ℝ) →
    let t : ℝ := 3393/4000
    let q : ℝ := 401523/500000-3*(1/(31/10)-1/p)
    let b := HlawkaSchatten.DiagonalConstruction.cyclicB p t/HlawkaSchatten.DiagonalConstruction.cyclicA p t
    let c := (3:ℝ)^(1/p)*|2-t|/3/HlawkaSchatten.DiagonalConstruction.cyclicA p t
    let u := p*(t^p*Real.log t)/(t^p+2)-Real.log (t^p+2)
    let v := p*(2*(|1-t|^p*Real.log |1-t|)+2^p*Real.log 2)/(2*|1-t|^p+2^p)-Real.log (2*|1-t|^p+2^p)
    let cyclic := (c*(Real.log 3+u)*(2-b)+(1-c)*b*(v-u))/(2-b)^2
    let average := (1+q^p)/2
    let root := HlawkaSchatten.DiagonalConstruction.scalarEnvelopeRoot p q
    let logRate := (p*(q^p*Real.log q)-3*q^(p-1))/(2*average)-Real.log average
    let envelope := (3*(1-root)+(1-q)*root*logRate)/(2*(1-root)^2)
    0<q ∧ b<2 ∧ root<1 ∧ (33/10:ℝ)≤cyclic ∧ envelope≤cyclic := by
  intro p hpL hpU
  by_cases cut0 : p≤(251/80 : ℝ)
  · exact lower310RateCell11 p hpL cut0
  by_cases cut1 : p≤(201/64 : ℝ)
  · exact lower310RateCell12 p (le_of_not_ge cut0) cut1
  by_cases cut2 : p≤(503/160 : ℝ)
  · exact lower310RateCell13 p (le_of_not_ge cut1) cut2
  by_cases cut3 : p≤(1007/320 : ℝ)
  · exact lower310RateCell14 p (le_of_not_ge cut2) cut3
  by_cases cut4 : p≤(63/20 : ℝ)
  · exact lower310RateCell15 p (le_of_not_ge cut3) cut4
  by_cases cut5 : p≤(1009/320 : ℝ)
  · exact lower310RateCell16 p (le_of_not_ge cut4) cut5
  by_cases cut6 : p≤(101/32 : ℝ)
  · exact lower310RateCell17 p (le_of_not_ge cut5) cut6
  by_cases cut7 : p≤(1011/320 : ℝ)
  · exact lower310RateCell18 p (le_of_not_ge cut6) cut7
  by_cases cut8 : p≤(253/80 : ℝ)
  · exact lower310RateCell19 p (le_of_not_ge cut7) cut8
  by_cases cut9 : p≤(405/128 : ℝ)
  · exact lower310RateCell20 p (le_of_not_ge cut8) cut9
  exact lower310RateCell21 p (le_of_not_ge cut9) hpU

#print axioms solution
