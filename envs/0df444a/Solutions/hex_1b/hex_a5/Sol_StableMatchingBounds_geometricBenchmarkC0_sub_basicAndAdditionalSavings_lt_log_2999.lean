-- Prove2me | solution 1 for StableMatchingBounds.geometricBenchmarkC0_sub_basicAndAdditionalSavings_lt_log_2999
-- status  : ACCEPTED   (prove)
-- author  : @Hikaru Wada
-- created : 2026-12-11T09:40:35.79258+00:00
-- url     : https://prove2.me/submissions/2c276deb-6412-47a1-b975-55e59a583813

import Mathlib
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.Birkhoff
import Mathlib.Order.Irreducible
import Mathlib.Order.UpperLower.Principal
import Mathlib.Probability.Distributions.Geometric
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Notation
import Definitions.hex_af.hex_fc.Def_StableMatchingBounds_AdditiveSavings_IntegratedSavings
import Definitions.hex_22.hex_c6.Def_StableMatchingBounds_AdditiveSavings_TailDeficit
import Definitions.hex_10.hex_3f.Def_StableMatchingBounds_Cone
import Definitions.hex_bd.hex_75.Def_StableMatchingBounds_ConeCandidates_SupportSize
import Definitions.hex_cc.hex_61.Def_StableMatchingBounds_ConeCandidates_UnrevealedDepth
import Definitions.hex_97.hex_f9.Def_StableMatchingBounds_Cone_Execution
import Definitions.hex_e5.hex_69.Def_StableMatchingBounds_Cone_Principal
import Definitions.hex_db.hex_1d.Def_StableMatchingBounds_GeometricBenchmark_Independent
import Definitions.hex_1e.hex_d2.Def_StableMatchingBounds_Numerics_BasicSavings
import Definitions.hex_11.hex_4d.Def_StableMatchingBounds_Numerics_GeometricBenchmark
import Definitions.hex_98.hex_b1.Def_StableMatchingBounds_Numerics_LocalCharging
import Definitions.hex_ff.hex_1b.Def_StableMatchingBounds_Numerics_LogApproximation
import Definitions.hex_e7.hex_a7.Def_StableMatchingBounds_Preliminaries_Boundary
import Definitions.hex_ff.hex_27.Def_StableMatchingBounds_Preliminaries_OutwardOrder
import Definitions.hex_80.hex_bc.Def_StableMatchingBounds_Reveal
import Definitions.hex_e2.hex_37.Def_StableMatchingBounds_Reveal_PriorityMeasure
import Definitions.hex_78.hex_ce.Def_StableMatching_Algorithm_GaleShapley_Correctness
import Definitions.hex_a4.hex_df.Def_StableMatching_Algorithm_GaleShapley_Invariants
import Definitions.hex_34.hex_f4.Def_StableMatching_Algorithm_GaleShapley_Iteration
import Definitions.hex_89.hex_35.Def_StableMatching_Algorithm_GaleShapley_MatchingOutput
import Definitions.hex_6b.hex_3a.Def_StableMatching_Algorithm_GaleShapley_StableOutput
import Definitions.hex_a1.hex_98.Def_StableMatching_Algorithm_GaleShapley_State
import Definitions.hex_ad.hex_f3.Def_StableMatching_Algorithm_GaleShapley_Step
import Definitions.hex_9a.hex_54.Def_StableMatching_Algorithm_GaleShapley_Termination
import Definitions.hex_ca.hex_08.Def_StableMatching_Basic_DisjointMarket
import Definitions.hex_99.hex_aa.Def_StableMatching_Basic_Instance
import Definitions.hex_7f.hex_d7.Def_StableMatching_Basic_LabeledRanks
import Definitions.hex_76.hex_d9.Def_StableMatching_Basic_Matching
import Definitions.hex_7c.hex_d2.Def_StableMatching_Basic_Preference
import Definitions.hex_89.hex_10.Def_StableMatching_Basic_Stability
import Definitions.hex_eb.hex_d8.Def_StableMatching_Basic_Submarket
import Definitions.hex_2f.hex_e2.Def_StableMatching_Examples_Basic
import Definitions.hex_c5.hex_39.Def_StableMatching_Lattice_Distributive
import Definitions.hex_2c.hex_2e.Def_StableMatching_Lattice_Finite
import Definitions.hex_53.hex_e1.Def_StableMatching_Lattice_Lattice
import Definitions.hex_47.hex_a7.Def_StableMatching_Lattice_Operations
import Definitions.hex_17.hex_84.Def_StableMatching_Lattice_Order
import Definitions.hex_f4.hex_e6.Def_StableMatching_Lattice_PartnerThreshold
import Definitions.hex_75.hex_2a.Def_StableMatching_Rotation_Birkhoff
import Definitions.hex_fe.hex_69.Def_StableMatching_Rotation_ConstructExpose
import Definitions.hex_45.hex_32.Def_StableMatching_Rotation_DefEquality
import Definitions.hex_80.hex_cd.Def_StableMatching_Rotation_Edge
import Definitions.hex_15.hex_f7.Def_StableMatching_Rotation_Elimination_MatchingElimination
import Definitions.hex_de.hex_22.Def_StableMatching_Rotation_Elimination_PartnerConstruction
import Definitions.hex_f6.hex_fa.Def_StableMatching_Rotation_Equiv
import Definitions.hex_b5.hex_fa.Def_StableMatching_Rotation_Execution
import Definitions.hex_bd.hex_61.Def_StableMatching_Rotation_Exposed
import Definitions.hex_90.hex_2e.Def_StableMatching_Rotation_Order
import Theorems.hex_b9.hex_44.Thm_StableMatchingBounds_geometricBenchmarkC0_sub_mul_savingDelta_two_lt_upperCertificate
import Theorems.hex_03.hex_7a.Thm_StableMatchingBounds_logApprox_bounds
import Theorems.hex_4b.hex_8a.Thm_StableMatchingBounds_savingDelta_sub_succ
import Theorems.hex_a3.hex_4e.Thm_StableMatchingBounds_savingDelta_two_sub_four

open Filter Topology Asymptotics

namespace StableMatchingBounds

/-- 付録Bの `D(b)` は、2 より大きい閾値 `b` の対数より小さい。 -/
private theorem logThresholdLowerCertificate_lt_log (b : ℚ) (hb : 2 < b) :
    (logThresholdLowerCertificate b : ℝ) < Real.log (b : ℝ) := by
  have hb' : 1 < b / 2 := (lt_div_iff₀ (by norm_num)).mpr (by simpa using hb)
  have hLog := add_lt_add (logApprox_bounds 6 2 (by norm_num)).1 (logApprox_bounds 6 (b / 2) hb').1
  have hbReal : 2 < (b : ℝ) := by exact_mod_cast hb
  push_cast at hLog
  rw [← Real.log_mul (by norm_num) (by linarith), show 2 * ((b : ℝ) / 2) = (b : ℝ) by ring] at hLog
  unfold logThresholdLowerCertificate
  push_cast
  exact hLog

end StableMatchingBounds

open MeasureTheory

open scoped ENNReal

namespace StableMatchingBounds

/-- 深さ1と2の基準節約量の差。 -/
private theorem savingDelta_one_sub_two :
    savingDelta 1 - savingDelta 2 = Real.log 2 / 12 := by
  convert savingDelta_sub_succ 1 (by decide) using 1
  norm_num
  ring

end StableMatchingBounds

open scoped BigOperators

namespace StableMatchingBounds

/-- 付録Bの 2.999 の行で用いる有理数の大小を厳密に比較する。 -/
private theorem localChargingUpperCertificate_lt_logThresholdLowerCertificate :
    localChargingUpperCertificate < logThresholdLowerCertificate (2999 / 1000) := by
  norm_num [localChargingUpperCertificate, geometricBenchmarkSubDeltaTwoUpperCertificate,
    logThresholdLowerCertificate, logApproxUpper, logApproxLower, Finset.sum_range_succ]

end StableMatchingBounds

open scoped BigOperators

open StableMatchingBounds


theorem solution :
    geometricBenchmarkC0 - (2 / 3 : ℝ) * (savingDelta 1 + 2 * savingDelta 2) -
      4 * savingDelta 4 < Real.log (2.999 : ℝ) := by
  have hQ : geometricBenchmarkC0 - 6 * savingDelta 2 <
      (geometricBenchmarkSubDeltaTwoUpperCertificate 6 : ℝ) :=
    geometricBenchmarkC0_sub_mul_savingDelta_two_lt_upperCertificate 6 (by decide)
  have hTwo := logApprox_bounds 6 (2 : ℚ) (by norm_num)
  have hThreeHalves := (logApprox_bounds 6 (3 / 2 : ℚ) (by norm_num)).2
  norm_num at hTwo hThreeHalves
  have hLogThree : Real.log (3 : ℝ) = Real.log 2 + Real.log (3 / 2 : ℝ) := by
    rw [← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (3 / 2 : ℝ) ≠ 0)]
    norm_num
  have hR : geometricBenchmarkC0 - (2 / 3 : ℝ) * (savingDelta 1 + 2 * savingDelta 2) -
      4 * savingDelta 4 < (localChargingUpperCertificate : ℝ) := by
    unfold localChargingUpperCertificate
    push_cast
    linarith only [hQ, hTwo.1, hTwo.2, hThreeHalves, hLogThree,
      savingDelta_one_sub_two, savingDelta_two_sub_four]
  have hLower := logThresholdLowerCertificate_lt_log (2999 / 1000) (by norm_num)
  have hCast : ((2999 / 1000 : ℚ) : ℝ) = (2.999 : ℝ) := by norm_num
  rw [hCast] at hLower
  exact hR.trans
    ((Rat.cast_lt.mpr localChargingUpperCertificate_lt_logThresholdLowerCertificate).trans hLower)
