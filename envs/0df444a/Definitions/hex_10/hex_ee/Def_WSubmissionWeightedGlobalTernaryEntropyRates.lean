-- Prove2me | Definitions.hex_10.hex_ee.Def_WSubmissionWeightedGlobalTernaryEntropyRates
-- name    : WSubmissionWeightedGlobalTernaryEntropyRates
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:09:51.61365+00:00
-- url     : https://prove2.me/theorems/10ee0683-7510-5914-888a-fd406c01142d
-- title:
--   W module Submission.Weighted.Global.TernaryEntropyRates
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_8f.hex_b4.Def_WSubmissionWeightedGlobalParameters
import Definitions.hex_05.hex_bf.Def_WSubmissionWeightedGlobalTernaryCoverScale
import Definitions.hex_a9.hex_47.Def_WSubmissionThreeSumTernaryTypeCardinality
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

/-! Exact entropy rates for two-binomial three-symbol type counts. -/
noncomputable section
namespace ThreeSum.WeightedGlobalEntropyRates
open Filter Real
open scoped Topology
open TernaryJointType TernaryCoverLocal WeightedGlobalLocalParameters WeightedGlobalCoverScale

set_option maxRecDepth 10000

theorem entropy_split {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hs : a+b+c=1) :
    Real.binEntropy c+(1-c)*Real.binEntropy (b/(1-c)) =
      -a*Real.log a-b*Real.log b-c*Real.log c := by
  have hac : 0 < 1-c := by linarith
  have hcomp : 1-b/(1-c)=a/(1-c) := by field_simp; linarith
  unfold Real.binEntropy
  simp only [Real.log_inv]
  rw [hcomp, Real.log_div hb.ne' hac.ne', Real.log_div ha.ne' hac.ne']
  field_simp
  linear_combination hs * Real.log (1-c)

def typeCount (N r1 r2 m : ℕ) : ℕ :=
  (N*m).choose (r2*m)*((N-r2)*m).choose (r1*m)

theorem typeCount_pos {N r1 r2 : ℕ} (h1 : r1+r2 ≤ N) (m : ℕ) :
    0 < typeCount N r1 r2 m := by
  unfold typeCount
  exact Nat.mul_pos (Nat.choose_pos (Nat.mul_le_mul_right m (by omega)))
    (Nat.choose_pos (Nat.mul_le_mul_right m (by omega)))

def splitBits (N r1 r2 : ℕ) : ℝ :=
  ((N : ℝ)*ThreeSum.Parameters.entropy ((r2 : ℝ)/N)+
    ((N-r2 : ℕ) : ℝ)*ThreeSum.Parameters.entropy ((r1 : ℝ)/(N-r2 : ℕ)))/N

theorem typeCount_bits_tendsto {N r1 r2 : ℕ} (hN : 0 < N)
    (h2 : r2 < N) (h1 : r1+r2 ≤ N) :
    Tendsto (fun m : ℕ => Real.log (typeCount N r1 r2 m : ℝ)/
      (((N*m : ℕ) : ℝ)*Real.log 2)) atTop (𝓝 (splitBits N r1 r2)) := by
  have hfirst := BinomialEntropy.fixed_ratio_bits_tendsto hN h2.le
  have hrest := BinomialEntropy.fixed_ratio_bits_tendsto (Nat.sub_pos_of_lt h2)
    (show r1 ≤ N-r2 by omega)
  have h := (hfirst.add hrest).div_const (N : ℝ)
  convert h using 1
  · funext m
    unfold typeCount
    rw [Nat.cast_mul, Real.log_mul]
    · push_cast
      ring
    · exact_mod_cast (Nat.choose_pos (Nat.mul_le_mul_right m h2.le)).ne'
    · exact_mod_cast (Nat.choose_pos (Nat.mul_le_mul_right m (show r1 ≤ N-r2 by omega))).ne'
  · rfl

theorem output_splitBits : splitBits 600000000000000000000 95190656671361034048 17575798666856660358 = WeightedGlobalParameters.Hpi := by
  have h := entropy_split WeightedGlobalParameters.pi_positive.1 WeightedGlobalParameters.pi_positive.2.1
    WeightedGlobalParameters.pi_positive.2.2 WeightedGlobalParameters.pi_total
  unfold splitBits ThreeSum.Parameters.entropy WeightedGlobalParameters.Hpi WeightedCacheParameters.Hn
  norm_num [WeightedCacheParameters.pi0,WeightedCacheParameters.pi1,WeightedCacheParameters.pi2,WeightedGlobalParameters.pi0,WeightedGlobalParameters.pi1,WeightedGlobalParameters.pi2] at h ⊢
  linear_combination h / Real.log 2

theorem endpoint_splitBits : splitBits 600000000000000000000 53453927891299403810 5858599555618886786 = WeightedGlobalParameters.Halpha := by
  have h := entropy_split WeightedGlobalParameters.alpha_positive.1 WeightedGlobalParameters.alpha_positive.2.1
    WeightedGlobalParameters.alpha_positive.2.2 WeightedGlobalParameters.alpha_total
  unfold splitBits ThreeSum.Parameters.entropy WeightedGlobalParameters.Halpha WeightedCacheParameters.An
  norm_num [WeightedCacheParameters.alpha0,WeightedCacheParameters.alpha1,WeightedCacheParameters.alpha2,WeightedGlobalParameters.alpha0,WeightedGlobalParameters.alpha1,WeightedGlobalParameters.alpha2] at h ⊢
  linear_combination h / Real.log 2

theorem output_formula_rate :
    Tendsto (fun m : ℕ => Real.log (typeCount 600000000000000000000 95190656671361034048 17575798666856660358 m : ℝ)/
      (((600000000000000000000*m : ℕ) : ℝ)*Real.log 2)) atTop (𝓝 WeightedGlobalParameters.Hpi) := by
  simpa only [output_splitBits] using
    (typeCount_bits_tendsto (N := 600000000000000000000) (r1 := 95190656671361034048) (r2 := 17575798666856660358)
      (by decide) (by decide) (by decide))

theorem endpoint_formula_rate :
    Tendsto (fun m : ℕ => Real.log (typeCount 600000000000000000000 53453927891299403810 5858599555618886786 m : ℝ)/
      (((600000000000000000000*m : ℕ) : ℝ)*Real.log 2)) atTop (𝓝 WeightedGlobalParameters.Halpha) := by
  simpa only [endpoint_splitBits] using
    (typeCount_bits_tendsto (N := 600000000000000000000) (r1 := 53453927891299403810) (r2 := 5858599555618886786)
      (by decide) (by decide) (by decide))

theorem fixedAlpha_total (m : ℕ) : fixedAlpha m 0+fixedAlpha m 1+fixedAlpha m 2=fixedLength m := by
  simp [fixedAlpha,fixedLength]
  omega

theorem actual_output_count (m : ℕ) :
    outputSize m=typeCount 600000000000000000000 95190656671361034048 17575798666856660358 m := by
  unfold outputSize
  rw [TernaryTypeCardinality.vertices_card_eq_choose (fixedPi m) (fixedPi_total m)]
  change (600000000000000000000*m).choose (17575798666856660358*m)*(600000000000000000000*m-17575798666856660358*m).choose (95190656671361034048*m)=
    (600000000000000000000*m).choose (17575798666856660358*m)*((600000000000000000000-17575798666856660358)*m).choose (95190656671361034048*m)
  rw [← Nat.sub_mul]

def endpointSize (m : ℕ) : ℕ := (vertices (fixedLength m) (fixedAlpha m)).card
theorem actual_endpoint_count (m : ℕ) :
    endpointSize m=typeCount 600000000000000000000 53453927891299403810 5858599555618886786 m := by
  unfold endpointSize
  rw [TernaryTypeCardinality.vertices_card_eq_choose (fixedAlpha m) (fixedAlpha_total m)]
  change (600000000000000000000*m).choose (5858599555618886786*m)*(600000000000000000000*m-5858599555618886786*m).choose (53453927891299403810*m)=
    (600000000000000000000*m).choose (5858599555618886786*m)*((600000000000000000000-5858599555618886786)*m).choose (53453927891299403810*m)
  rw [← Nat.sub_mul]

def outputRate (m : ℕ) : ℝ := Real.log (outputSize m : ℝ)/((fixedLength m : ℝ)*Real.log 2)
def endpointRate (m : ℕ) : ℝ := Real.log (endpointSize m : ℝ)/((fixedLength m : ℝ)*Real.log 2)
def primeRate (m : ℕ) : ℝ := Real.log (prime m : ℝ)/((fixedLength m : ℝ)*Real.log 2)
def partitionCap (m : ℕ) : ℕ := 2^(fixedPi m 1)*3^(fixedPi m 2)

theorem actual_output_rate : Tendsto outputRate atTop (𝓝 WeightedGlobalParameters.Hpi) := by
  change Tendsto (fun m => Real.log (outputSize m : ℝ)/((fixedLength m : ℝ)*Real.log 2)) _ _
  simpa only [actual_output_count,fixedLength] using output_formula_rate
theorem actual_endpoint_rate : Tendsto endpointRate atTop (𝓝 WeightedGlobalParameters.Halpha) := by
  change Tendsto (fun m => Real.log (endpointSize m : ℝ)/((fixedLength m : ℝ)*Real.log 2)) _ _
  simpa only [actual_endpoint_count,fixedLength] using endpoint_formula_rate

theorem partition_log (m : ℕ) : Real.log (partitionCap m : ℝ)=
    (fixedLength m : ℝ)*Real.log 2*WeightedGlobalParameters.partitionEntropy := by
  unfold partitionCap
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow]
  unfold WeightedGlobalParameters.partitionEntropy WeightedCacheParameters.Gn WeightedCacheParameters.pi1 WeightedCacheParameters.pi2 fixedPi fixedLength
  norm_num
  push_cast
  field_simp
  ring

theorem denominator_pos {m : ℕ} (hm : 0 < m) :
    0 < (fixedLength m : ℝ)*Real.log 2 := by
  have hL : 0 < fixedLength m := by unfold fixedLength; positivity
  exact mul_pos (by exact_mod_cast hL) WeightedGlobalParameters.log_two_pos

theorem prime_rate_bounds {m : ℕ} (hm : 0 < m) :
    (outputRate m+WeightedGlobalParameters.partitionEntropy)/2 ≤ primeRate m ∧
    primeRate m ≤ (outputRate m+WeightedGlobalParameters.partitionEntropy)/2+
      Real.log 16/(2*((fixedLength m : ℝ)*Real.log 2)) := by
  have hM : 0 < (outputSize m : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < (16 : ℕ)) (outputSize_ge_sixteen hm)
  have hR : 0 < (partitionCap m : ℝ) := by unfold partitionCap; positivity
  have hp : 0 < (prime m : ℝ) := by exact_mod_cast (prime_prime m).pos
  have hlo : (outputSize m : ℝ)*(partitionCap m : ℝ) ≤ (prime m : ℝ)^2 := by
    exact_mod_cast prime_lower m
  have hup : (prime m : ℝ)^2 ≤ 16*((outputSize m : ℝ)*(partitionCap m : ℝ)) := by
    exact_mod_cast prime_upper m
  have hl := Real.log_le_log (mul_pos hM hR) hlo
  have hu := Real.log_le_log (pow_pos hp 2) hup
  rw [Real.log_mul hM.ne' hR.ne',Real.log_pow,partition_log] at hl
  rw [Real.log_mul (by norm_num : (16 : ℝ) ≠ 0) (mul_pos hM hR).ne',
    Real.log_mul hM.ne' hR.ne',Real.log_pow,partition_log] at hu
  norm_num at hl hu
  have hd := denominator_pos hm
  have hL : (fixedLength m : ℝ) ≠ 0 := by
    have hLp : 0 < fixedLength m := by unfold fixedLength; positivity
    exact_mod_cast hLp.ne'
  unfold outputRate primeRate
  constructor
  · apply (le_div_iff₀ hd).mpr
    field_simp [hL,WeightedGlobalParameters.log_two_pos.ne']
    nlinarith
  · apply (div_le_iff₀ hd).mpr
    field_simp [hL,WeightedGlobalParameters.log_two_pos.ne']
    nlinarith

theorem prime_rate_error_tendsto :
    Tendsto (fun m : ℕ => Real.log 16/(2*((fixedLength m : ℝ)*Real.log 2)))
      atTop (𝓝 0) := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hinv := hn.inv_tendsto_atTop
  have h := hinv.const_mul (Real.log 16/(1200000000000000000000*Real.log 2))
  convert h using 1
  · funext m
    unfold fixedLength
    push_cast
    simp only [Pi.inv_apply]
    ring
  · simp

theorem actual_prime_rate :
    Tendsto primeRate atTop (𝓝 ((WeightedGlobalParameters.Hpi+WeightedGlobalParameters.partitionEntropy)/2)) := by
  have hl := (actual_output_rate.add_const WeightedGlobalParameters.partitionEntropy).div_const 2
  have hu := hl.add prime_rate_error_tendsto
  have hb : ∀ᶠ m : ℕ in atTop,
      (outputRate m+WeightedGlobalParameters.partitionEntropy)/2 ≤ primeRate m ∧
      primeRate m ≤ (outputRate m+WeightedGlobalParameters.partitionEntropy)/2+
        Real.log 16/(2*((fixedLength m : ℝ)*Real.log 2)) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
    exact prime_rate_bounds hm
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl (by simpa using hu)
    (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)

end ThreeSum.WeightedGlobalEntropyRates
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


