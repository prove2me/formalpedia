-- Prove2me | solution 1 for Hlawka290.bridge_pair_48
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-05T17:58:18.042042+00:00
-- url     : https://prove2.me/submissions/e6d2456d-ab38-4651-925e-3bdc2068da39

import Definitions.hex_17.hex_66.Def_Hlawka300BridgeAdverseCommon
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
import Definitions.hex_0b.hex_49.Def_HlawkaSchatten_DiagonalConstruction_ScalarBounds
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Complex.ExponentialBounds
import Definitions.hex_40.hex_83.Def_HlawkaSchatten_DiagonalConstruction_Localization
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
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
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Module
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Rat.BigOperators
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exp

set_option Elab.async false

section
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold Set

namespace HlawkaSchatten.MiddlePrimal

set_option maxHeartbeats 14000000
set_option maxRecDepth 12000
set_option Elab.async false

private theorem localReplay414_anchorFacts :
    (27331/25000 : ℝ)<cyclicRatio (3 : ℝ) (8753/10000 : ℝ) ∧
    scalarEnvelope (3 : ℝ) (841767/1000000 : ℝ)<cyclicRatio (3 : ℝ) (8753/10000 : ℝ) ∧
    (693361/1000000 : ℝ)*(3:ℝ)^(1/(3 : ℝ))≤1 := by
  let v0 : ℝ := (3 : ℝ)
  have h0 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (8753/10000 : ℝ)
  have h6 : (⟨(8753/10000:ℚ), (8753/10000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (8753/10000:ℚ)
  let v8 : ℝ := (1247/10000 : ℝ)
  have h8 : (⟨(1247/10000:ℚ), (1247/10000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1247/10000:ℚ)
  let v10 : ℝ := (11247/10000 : ℝ)
  have h10 : (⟨(11247/10000:ℚ), (11247/10000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11247/10000:ℚ)
  let v12 : ℝ := 1/v0
  have h12 : (⟨(1/3:ℚ), (1/3:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h0 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (841767/1000000 : ℝ)
  have h14 : (⟨(841767/1000000:ℚ), (841767/1000000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (841767/1000000:ℚ)
  let v16 : ℝ := v6 ^ v0
  have h16 : (⟨(6706111737769/10000000000000:ℚ), (1676527934443/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8753/10000:ℚ) (6706111737769,6706111737772)) (right:=powerIntervalFromScaled (8753/10000:ℚ) (6706111737769,6706111737772)) h6 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v8 ^ v0
  have h18 : (⟨(19390962229/10000000000000:ℚ), (2423870279/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1247/10000:ℚ) (19390962229,19390962232)) (right:=powerIntervalFromScaled (1247/10000:ℚ) (19390962229,19390962232)) h8 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 ^ v0
  have h20 : (⟨(79999999999999/10000000000000:ℚ), (40000000000001/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (79999999999999,80000000000002)) (right:=powerIntervalFromScaled (2:ℚ) (79999999999999,80000000000002)) h4 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 ^ v0
  have h22 : (⟨(1491130648213/2500000000000:ℚ), (1192904518571/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (841767/1000000:ℚ) (5964522592852,5964522592855)) (right:=powerIntervalFromScaled (841767/1000000:ℚ) (5964522592852,5964522592855)) h14 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v16 + v4
  have h24 : (⟨(26706111737769/10000000000000:ℚ), (6676527934443/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_add h16 h4) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v4 * v18
  have h26 : (⟨(19390962229/5000000000000:ℚ), (2423870279/625000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 + v20
  have h28 : (⟨(80038781924457/10000000000000:ℚ), (40019390962233/5000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_add h26 h20) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v2 + v22
  have h30 : (⟨(3991130648213/2500000000000:ℚ), (3192904518571/2000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_add h2 h22) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v30 / v4
  have h32 : (⟨(3991130648213/5000000000000:ℚ), (1995565324107/2500000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v24 ^ v12
  have h34 : (⟨(1734257442461/1250000000000:ℚ), (3468514884923/2500000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26706111737769/10000000000000:ℚ) (13874059539688,13874059539691)) (right:=powerIntervalFromScaled (6676527934443/2500000000000:ℚ) (13874059539689,13874059539692)) h24 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v28 ^ v12
  have h36 : (⟨(10001615652471/5000000000000:ℚ), (10001615652473/5000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (80038781924457/10000000000000:ℚ) (20003231304942,20003231304945)) (right:=powerIntervalFromScaled (40019390962233/5000000000000:ℚ) (20003231304943,20003231304946)) h28 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v32 ^ v12
  have h38 : (⟨(72471181841/78125000000:ℚ), (2319077818913/2500000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3991130648213/5000000000000:ℚ) (9276311275648,9276311275651)) (right:=powerIntervalFromScaled (1995565324107/2500000000000:ℚ) (9276311275649,9276311275652)) h32 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 / v34
  have h40 : (⟨(14417720529247/10000000000000:ℚ), (2883544105851/2000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h36 h34 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v0 ^ v12
  have h42 : (⟨(14422495703073/10000000000000:ℚ), (3605623925769/2500000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14422495703073,14422495703076)) (right:=powerIntervalFromScaled (3:ℚ) (14422495703073,14422495703076)) h0 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v42 * v10
  have h44 : (⟨(8110490458623/5000000000000:ℚ), (64883923669/40000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h42 h10) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v0
  have h46 : (⟨(2703496819541/5000000000000:ℚ), (1351748409771/2500000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h0 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v46 / v34
  have h48 : (⟨(974299127017/2500000000000:ℚ), (3897196508071/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h46 h34 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v4 - v40
  have h50 : (⟨(1116455894149/2000000000000:ℚ), (5582279470753/10000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 h40) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v2 - v38
  have h52 : (⟨(180922181087/2500000000000:ℚ), (5653818159/78125000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h38) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v2 - v48
  have h54 : (⟨(6102803491929/10000000000000:ℚ), (1525700872983/2500000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h48) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v50
  have h56 : (⟨(683278614487/625000000000:ℚ), (5466228915907/5000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h50 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v2 - v14
  have h58 : (⟨(158233/1000000:ℚ), (158233/1000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h14) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v4 * v52
  have h60 : (⟨(180922181087/1250000000000:ℚ), (5653818159/39062500000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h52) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v58 / v60
  have h62 : (⟨(10932393629711/10000000000000:ℚ), (10932393629773/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h58 h60 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h56Lo : (683278614487/625000000000 : ℝ)≤v56 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h56.1
  have h62Hi : v62≤(10932393629773/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h62.2
  have h42Hi : v42≤(3605623925769/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h42.2
  rw [cyclicRatio_eq_normalized (by norm_num : (0:ℝ)<(8753/10000 : ℝ))]
  refine ⟨?_,?_,?_⟩
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num] using ((by norm_num : (27331/25000 : ℝ)<(683278614487/625000000000 : ℝ)).trans_le h56Lo)
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num] using (h62Hi.trans_lt ((by norm_num : (10932393629773/10000000000000 : ℝ)<(683278614487/625000000000 : ℝ)).trans_le h56Lo))
  · have H := mul_le_mul_of_nonneg_left h42Hi (by norm_num : (0:ℝ)≤(693361/1000000 : ℝ))
    exact H.trans (by norm_num)
private theorem localReplay414_rateCell0 (p : ℝ) (ha : (3 : ℝ)≤p) (hb : p≤(31/10 : ℝ)) :
    0<affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (0 : ℝ) p ∧ normalizedCyclicB p (8753/10000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (0 : ℝ) p)<1 ∧
    (0 : ℝ)≤scaledCyclicExponentRate p (8753/10000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (0 : ℝ) p) (0 : ℝ)≤scaledCyclicExponentRate p (8753/10000 : ℝ) := by
  have hpI : (⟨(3:ℚ), (31/10:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (8753/10000 : ℝ)
  have h6 : (⟨(8753/10000:ℚ), (8753/10000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (8753/10000:ℚ)
  let v8 : ℝ := (1247/10000 : ℝ)
  have h8 : (⟨(1247/10000:ℚ), (1247/10000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1247/10000:ℚ)
  let v10 : ℝ := (11247/10000 : ℝ)
  have h10 : (⟨(11247/10000:ℚ), (11247/10000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11247/10000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(10/31:ℚ), (1/3:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (841767/1000000 : ℝ)
  have h14 : (⟨(841767/1000000:ℚ), (841767/1000000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (841767/1000000:ℚ)
  let v16 : ℝ := (0 : ℝ)
  have h16 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v18 : ℝ := (1/3 : ℝ)
  have h18 : (⟨(1/3:ℚ), (1/3:ℚ)⟩ : RatInterval).Contains v18 := by simpa [v18,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/3:ℚ)
  let v20 : ℝ := v18 - v12
  have h20 : (⟨(0:ℚ), (1/93:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v16 * v20
  have h22 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v14 - v22
  have h24 : (⟨(841767/1000000:ℚ), (841767/1000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v6 ^ p
  have h26 : (⟨(132347723033/200000000000:ℚ), (1676527934443/2500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8753/10000:ℚ) (6617386151650,6706111737772)) (right:=powerIntervalFromScaled (8753/10000:ℚ) (6617386151650,6706111737772)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v8 ^ p
  have h28 : (⟨(15746571363/10000000000000:ℚ), (2423870279/1250000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1247/10000:ℚ) (15746571363,19390962232)) (right:=powerIntervalFromScaled (1247/10000:ℚ) (15746571363,19390962232)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v2 ^ p
  have h30 : (⟨(79999999999999/10000000000000:ℚ), (17148375400581/2000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (79999999999999,85741877002905)) (right:=powerIntervalFromScaled (2:ℚ) (79999999999999,85741877002905)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 ^ p
  have h32 : (⟨(732832785509/1250000000000:ℚ), (1192904518571/2000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (841767/1000000:ℚ) (5862662284072,5964522592855)) (right:=powerIntervalFromScaled (841767/1000000:ℚ) (5862662284072,5964522592855)) h24 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v26 + v2
  have h34 : (⟨(532347723033/200000000000:ℚ), (6676527934443/2500000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_add h26 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v2 * v28
  have h36 : (⟨(15746571363/5000000000000:ℚ), (2423870279/625000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v36 + v30
  have h38 : (⟨(3201259725709/400000000000:ℚ), (85780658927369/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h36 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v0 + v32
  have h40 : (⟨(1982832785509/1250000000000:ℚ), (3192904518571/2000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h32) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v40 / v2
  have h42 : (⟨(1982832785509/2500000000000:ℚ), (1995565324107/2500000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h40 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v34 ^ v12
  have h44 : (⟨(13713557464379/10000000000000:ℚ), (3468514884923/2500000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (532347723033/200000000000:ℚ) (13713557464379,13858677919320)) (right:=powerIntervalFromScaled (6676527934443/2500000000000:ℚ) (13728286767736,13874059539692)) h34 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v38 ^ v12
  have h46 : (⟨(4890063501793/2500000000000:ℚ), (5117640814427/2500000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3201259725709/400000000000:ℚ) (19560254007172,20002624084256)) (right:=powerIntervalFromScaled (85780658927369/10000000000000:ℚ) (20002917683291,20470563257708)) h38 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v42 ^ v12
  have h48 : (⟨(9256540255831/10000000000000:ℚ), (9298817464971/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1982832785509/2500000000000:ℚ) (9256540255831,9279637139087)) (right:=powerIntervalFromScaled (1995565324107/2500000000000:ℚ) (9276311275649,9298817464971)) h42 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v46 / v44
  have h50 : (⟨(14098435970533/10000000000000:ℚ), (7463622517673/5000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h46 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v4 ^ v12
  have h52 : (⟨(14253124614263/10000000000000:ℚ), (3605623925769/2500000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14253124614263,14422495703076)) (right:=powerIntervalFromScaled (3:ℚ) (14253124614263,14422495703076)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 * v10
  have h54 : (⟨(16030489253661/10000000000000:ℚ), (64883923669/40000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h52 h10) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v4
  have h56 : (⟨(5343496417887/10000000000000:ℚ), (1351748409771/2500000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v56 / v44
  have h58 : (⟨(962857410731/2500000000000:ℚ), (1971404448893/5000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h56 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v2 - v50
  have h60 : (⟨(2536377482327/5000000000000:ℚ), (5901564029467/10000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v0 - v48
  have h62 : (⟨(701182535029/10000000000000:ℚ), (743459744169/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h48) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := Real.log v6
  have h64 : (⟨(-665942971219/5000000000000:ℚ), (-1331885942437/10000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_log_of_witnesses h6 ⟨8753, 5000, -1⟩ ⟨8753, 5000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := v26 * v64
  have h66 : (⟨(-223294398799/2500000000000:ℚ), (-176272071821/2000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := p * v66
  have h68 : (⟨(-692212636277/2500000000000:ℚ), (-528816215463/2000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h66) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := v68 / v34
  have h70 : (⟨(-130030167563/1250000000000:ℚ), (-990065908237/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h68 h34 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := Real.log v34
  have h72 : (⟨(4894897620021/5000000000000:ℚ), (9823073502541/10000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_log_of_witnesses h34 ⟨532347723033, 400000000000, 1⟩ ⟨6676527934443, 5000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v70 - v72
  have h74 : (⟨(-2172662968609/2000000000000:ℚ), (-10779861148279/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h70 h72) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := Real.log v8
  have h76 : (⟨(-10409222131481/5000000000000:ℚ), (-20818444262961/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_log_of_witnesses h8 ⟨1247, 625, -4⟩ ⟨1247, 625, -4⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v28 * v76
  have h78 : (⟨(-10092241661/2500000000000:ℚ), (-1311276473/400000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v2 * v78
  have h80 : (⟨(-10092241661/1250000000000:ℚ), (-1311276473/200000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h78) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := Real.log v2
  have h82 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 * v82
  have h84 : (⟨(55451774444791/10000000000000:ℚ), (29715870150243/5000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v80 + v84
  have h86 : (⟨(55371036511503/10000000000000:ℚ), (14841544119209/2500000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_add h80 h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := p * v86
  have h88 : (⟨(166113109534509/10000000000000:ℚ), (11502196692387/625000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h86) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := v88 / v38
  have h90 : (⟨(19364867513451/10000000000000:ℚ), (11497670470173/5000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h88 h38 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := Real.log v38
  have h92 : (⟨(2599793910623/1250000000000:ℚ), (1074604233831/500000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_log_of_witnesses h38 ⟨3201259725709, 3200000000000, 3⟩ ⟨85780658927369, 80000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := v90 - v92
  have h94 : (⟨(-2127217163169/10000000000000:ℚ), (1098494827681/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h90 h92) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := Real.log v4
  have h96 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v96 + v74
  have h98 : (⟨(30702010909/2500000000000:ℚ), (206261738403/10000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_add h96 h74) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v58 * v98
  have h100 : (⟨(11824663491/2500000000000:ℚ), (16265012349/2000000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h98) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v100 * v60
  have h102 : (⟨(23993448171/10000000000000:ℚ), (47994505909/10000000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h100 h60) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v0 - v58
  have h104 : (⟨(3028595551107/5000000000000:ℚ), (1537142589269/2500000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h58) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v104 * v50
  have h106 : (⟨(133432688931/156250000000:ℚ), (4589060816857/5000000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h50) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v94 - v74
  have h108 : (⟨(865264398511/1000000000000:ℚ), (13060304498407/10000000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h94 h74) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v106 * v108
  have h110 : (⟨(7389091541093/10000000000000:ℚ), (11986906325973/10000000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h106 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v102 + v110
  have h112 : (⟨(463317811829/625000000000:ℚ), (6017450415941/5000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_add h102 h110) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v60 * v60
  have h114 : (⟨(1286642146571/5000000000000:ℚ), (348284579939/1000000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := v112 / v114
  have h116 : (⟨(851382509161/400000000000:ℚ), (5846080077489/1250000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h112 h114 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := Real.log v24
  have h118 : (⟨(-1722520251247/10000000000000:ℚ), (-861260125623/5000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_log_of_witnesses h24 ⟨841767, 500000, -1⟩ ⟨841767, 500000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := v32 * v118
  have h120 : (⟨(-513700547761/5000000000000:ℚ), (-1009855451053/10000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h32 h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p * v120
  have h122 : (⟨(-3184943396119/10000000000000:ℚ), (-3029566353159/10000000000000:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h120) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := p - v0
  have h124 : (⟨(2:ℚ), (21/10:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v24 ^ v124
  have h126 : (⟨(6964709098921/10000000000000:ℚ), (1771429205723/2500000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (841767/1000000:ℚ) (6964709098921,7085716822892)) (right:=powerIntervalFromScaled (841767/1000000:ℚ) (6964709098921,7085716822892)) h24 h124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v16 * v126
  have h128 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v122 - v128
  have h130 : (⟨(-3184943396119/10000000000000:ℚ), (-3029566353159/10000000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h122 h128) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v2 * v42
  have h132 : (⟨(1982832785509/1250000000000:ℚ), (1995565324107/1250000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h42) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := v130 / v132
  have h134 : (⟨(-2007823995167/10000000000000:ℚ), (-47442169591/250000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h130 h132 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := Real.log v42
  have h136 : (⟨(-463528419783/2000000000000:ℚ), (-281704188993/1250000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_log_of_witnesses h42 ⟨1982832785509, 1250000000000, -1⟩ ⟨1995565324107, 1250000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v134 - v136
  have h138 : (⟨(245809516777/10000000000000:ℚ), (16798212611/400000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h134 h136) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v16 * v62
  have h140 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h62) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v0 - v24
  have h142 : (⟨(158233/1000000:ℚ), (158233/1000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h24) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v48
  have h144 : (⟨(14646901343/100000000000:ℚ), (294275956787/2000000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h48) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v144 * v138
  have h146 : (⟨(18001738707/5000000000000:ℚ), (30895688053/5000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h144 h138) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v140 + v146
  have h148 : (⟨(18001738707/5000000000000:ℚ), (30895688053/5000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_add h140 h146) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v62 * v62
  have h150 : (⟨(24582847371/5000000000000:ℚ), (690915489/125000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h62 h62) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v2 * v150
  have h152 : (⟨(24582847371/2500000000000:ℚ), (690915489/62500000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h150) (by decide +kernel) (by decide +kernel)
  let v154 : ℝ := v148 / v152
  have h154 : (⟨(814215839057/2500000000000:ℚ), (314199648913/500000000000:ℚ)⟩ : RatInterval).Contains v154 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h148 h152 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h24Lo : (841767/1000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  have h50Hi : v50≤(7463622517673/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h50.2
  have h48Hi : v48≤(9298817464971/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h116Lo : (851382509161/400000000000 : ℝ)≤v116 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h116.1
  have h154Hi : v154≤(314199648913/500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h154.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(841767/1000000 : ℝ)).trans_le h24Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h50Hi.trans_lt (by norm_num : (7463622517673/5000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (9298817464971/10000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using ((by norm_num : (0 : ℝ)≤(851382509161/400000000000 : ℝ)).trans h116Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8753/10000 : ℝ)|=(1247/10000 : ℝ) by norm_num, show |(2:ℝ)-(8753/10000 : ℝ)|=(11247/10000 : ℝ) by norm_num, show (1:ℝ)/(3 : ℝ)=(1/3 : ℝ) by norm_num] using (h154Hi.trans ((by norm_num : (314199648913/500000000000 : ℝ)≤(851382509161/400000000000 : ℝ)).trans h116Lo))
theorem affine_scalar_bandLower300Small3d1To31d10 (p : ℝ) (ha : (3 : ℝ)≤p) (hb : p≤(31/10 : ℝ)) :
    1<affineFrameK (3 : ℝ) (27331/25000 : ℝ) (0 : ℝ) p ∧ affineFrameK (3 : ℝ) (27331/25000 : ℝ) (0 : ℝ) p<cyclicConstant p ∧
    0<affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (0 : ℝ) p ∧ affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (0 : ℝ) p<1 ∧ scalarEnvelope p (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (0 : ℝ) p)<cyclicConstant p ∧
    (693361/1000000 : ℝ)*(3:ℝ)^(1/p)≤1 := by
  have hRates : ∀ x ∈ Icc (3 : ℝ) (31/10 : ℝ),
      0<affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (0 : ℝ) x ∧
      normalizedCyclicB x (8753/10000 : ℝ)<2 ∧
      scalarEnvelopeRoot x (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (0 : ℝ) x)<1 ∧
      (0 : ℝ)≤scaledCyclicExponentRate x (8753/10000 : ℝ) ∧
      scaledEnvelopeExponentRate x (affineScalarQ (3 : ℝ) (841767/1000000 : ℝ) (0 : ℝ) x) (0 : ℝ)≤
        scaledCyclicExponentRate x (8753/10000 : ℝ) := by
    intro x hx
    exact localReplay414_rateCell0 x hx.1 hx.2
  obtain ⟨hK,hE⟩ := affine_frame_scalar_bounds_of_rates (by norm_num) (by norm_num) (by norm_num)
    ⟨ha,hb⟩ localReplay414_anchorFacts.1 localReplay414_anchorFacts.2.1 hRates
  have hInv := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<(3 : ℝ)) ha
  have hChange := sub_nonneg.mpr hInv
  have hQ := (hRates p ⟨ha,hb⟩).1
  have hPow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3) hInv
  refine ⟨?_,hK,hQ,?_,hE,?_⟩
  · unfold affineFrameK
    linarith only [hChange]
  · unfold affineScalarQ
    linarith only [hChange]
  · exact (mul_le_mul_of_nonneg_left hPow (by norm_num : (0:ℝ)≤(693361/1000000 : ℝ))).trans localReplay414_anchorFacts.2.2

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

open scoped BigOperators

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay444_supportWords : Array ℕ := #[621424384095990370622167440140878994296839798786234088102264390290311344031064457162184555648026148457568052026856569722332132753194163415915252542874029080534736191838714351479097929757659525648485622552389413837991697146454555811705402525823623727897503903293231497221089284973315271201720025798673566191849180412122040552625956977967984659963634633020178572886368682899232585321637298529633310749515925727443052,
  616319408535126593302859753560659487520681209192339561896988337989245785511829332291607238160730232817884261570424789950367025089450221376095912425234649939829778061271444349173914596267382291692584423295992609139536806353763294578750608626784230002313361724475373309038144773311025531065149590088547413872992410609143821972825187306801208789566646280597961538594204544973522499693278782316122574374568415423065300,
  644536092686778052210441395445531349573287340259139885114151384582084821848168482794198893421658582639722227123426167860201152869051822593776951264095781024227140956520626287885078405488507969634595593536817930371773144089893773706373973281355570685502059612200139908157063385158430962250240439885008633125594673716133854485559934111624306648628227756300578855548960872167426362511973272031373748015793889299860216,
  611713850144050897192303516073549876389781712133517523575554043565906307774495009230033959005995825492366840158903657090593594815921321262701278542150943248810361830429573400322462135135807063353135700748141670960712612286197997543802194049544804886736693926738925070118472757466044411988792600820200630327156545488664684145887385381206500542015031510472099202092179989379364714629082032493618952306330908790687613,
  18374275554316435593682156506870926469229772269921677424074032973165076219807839767184803241496498770236374455474831841668298803474330890257538576434248746445465544362547820954757392449731627763869692214812807204194878366851246864455905877808253356224822879993168277410323922210271626786492990326758291415281833]

private def localReplay444_model : ClippedChartReplay 64 76 13 0 where
  core := ⟨⟨(27331/25000:ℚ),(2525301/1000000:ℚ),(693361/1000000:ℚ),(51984209979/200000000000:ℚ),(14586281633/80000000000:ℚ)⟩,![![0,1,2],![0,1,2],![1,0,2]],![![true,true,true],![true,true,false],![true,false,false]],
    (fun j => decodeChartSupport supportGrid310SharedP31D10N64 (by decide) (31/21:ℚ) localReplay444_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(51814396473/2500000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20020955763/250000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(9703209677687/10000000000000:ℚ),(348604718787/2500000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7792179692861/10000000000000:ℚ),(1630149639/3125000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8711550119403/10000000000000:ℚ),(844434497929/2500000000000:ℚ),(1017316715621/7500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(9434026652953/10000000000000:ℚ),(617787743521/2500000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(51814396473/2500000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5781194206019/10000000000000:ℚ),(5463659407171/7500000000000:ℚ),(1017316715621/7500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9703209677687/10000000000000:ℚ),(348604718787/2500000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(10772173450161/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(718178295591/1000000000000:ℚ),(1058091317/1953125000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2050406932893/2500000000000:ℚ),(2198791383689/5000000000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2599210498949/10000000000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def localReplay444_tree : ScopedClippedTree 76 13 :=
  .split 1 false
  (.split 2 false
  (.split 1 false
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 522591097707829645120963686176176226181286611499427382174391478537800344297670229042328637977378594275097553709095184952889604773485923478039364155775904732907223756387782301390938316131015173432101659446329601684464540859400241299264538943037570 (-176544991078746321789/50000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1457928276864909728183231758217106318570323583411122783282003213458889661752184559891721731048209872198079083270207131120895592687349108985327958688191597073516963549538904931071734336882187899060234439333788305192434473191820534899624089136005378 (-1766326938563531076951/500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1758301385333318867203844813360039389093338142765750808969473586705774456753569284867895534667237537160100521616028780744546039727758885406499387661764364731032246007895042035708375535497508998169349578211123856536937410693303837752334560353738882 (-35407202811242560813260471/10034875000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-503/600:ℚ),(-503/600:ℚ),(97/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 1485318604776120748165751046415745945697125300613696603689956568031588643568248332374611710880582504472259432557327741611205785715600494622848177834497096682408120517660157906563572119850285495947670401944538565202421811829642045585444100368089218 (-444249075882965664813/125000000000000000000:ℚ) true))))
  (.split 2 false
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1325522321726087271419219241649920676683457861734874934202499390997624303241140200706479863911553792102802218027334612961278536329181232889062512573479165365478109082766799523724907125317416724123800661542801358636225661495937380126998840423170178 (-2711267456219125843813199919/762650500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 911001453747992310601216350089147708369202628677223395129797660253264321198235201880983871932288959187418875191501867776312072116517394587329250957184936263464186516535738110010872577514216698656521735513341050684732102202496881485454780035330309 (-2694134956823426415557695357/762650500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1072019259738880618875875451609459709838143985843473719846557751538179905845002306235533984465267183920900504174344998748305704203366133492853577521082261363202453791221411417571474265303922814976640883234864828465886821847940191968799735021043842 (-1346947489905958897985751747/381325250000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 0 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 548973044717656165738881696319311514643585379417340563637684312566597024432920626533662998086169197016756470209539597033436859829140737585243910192971629761042231101210948971580402630149605551858418784845054033655986848589780163824811148991164546 (-1771281125189973871981/500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 831143724037009050342444490924921609647223133360890185425819526062783992840535612241214490028653281784631566840396336506269653416076343106762639191432251569291241888567001812135754111100691188016902815612010500728113173280117330674096545660272904 (-42352485715956991184338003/11916414062500000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1190924048467004352360960157752372617274631151657862581827742119938095440151825112411866611707543267069256263838620560723761932372211544938337816722422533633356414638809265062967860052791504125752393134058687608613685791012758336582911467184197762 (-22046443576505507343/6250000000000000000:ℚ) true)))))
  (.split 1 false
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3087456471860176876417495051869006572315750471038232542069853162718139382127246916624398615120305957795764042952569421991001661126179222041345159737616040825616190267708707215533252970497341854201053826107543904296775708343572622813846249432256642 (-27120088728416762190296099/7626505000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1627829519037070918441386305151210219814814138483883028716735253469681628288595456569376970690008700490981364289190244108376464518617702577854154079344223087216524149328217135645645778636750505847268206643530831440330410198623729944618443855392898 (-339248305846394310229136877/95331312500000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-259498277/305060200:ℚ),(45561923/305060200:ℚ),(45561923/305060200:ℚ),(-1/10:ℚ),(0:ℚ),(0:ℚ),(-46699/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2339324318844825948619275348819322558617261957851021140997173777438316304899123342902583087196472233472905330144654624282920694358456659683147560086791617709339136920003258561242183340890455980199400372734505402319277963470264660841506700375453826 (-444073929112134971257/125000000000000000000:ℚ) true)))

private theorem localReplay444_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay444_model.capPower j) (localReplay444_model.caps j) (3:ℚ) := by
  decide +kernel

private def localReplay444_directCaps : Array ℕ := #[130094125766631514906173, 49056931161071467645936, 128970117407421543481440, 650626336358157949904, 59890772329946918437016, 144825266255242988, 133919087859233466350, 93549712046664900092, 185140253679848291121173, 125132185854459330487949, 40784603673733183882, 339931717246899166621, 46019325054941136638405, 217208801891640714823866, 169577795862705310453466, 2462166692078612553876, 196409683856194636087304, 53828531065249749866, 46529727219626137538906, 48688374578392697209818, 82776358155815184744, 3279717297571835920, 530110073552761480430962, 838553176809499409484, 298434029124666668966950, 290430699820493570048424, 8045404075742116675601, 206247145169086577417, 317281378596362151562817, 102385963369510535469042, 6431141310588371254, 367602872737125461423, 291140250611093395067326, 139609348139027366498977, 265984099611092614145, 671831362329303727748, 255656048372716620312146, 70718397082353826853258, 12249852589934304614, 217957968299426678170, 729149141481505114148165, 6082805404695436315236, 510005732514640466831028, 1560796208801825112068, 655093601797546529508, 5593111874727861752963, 231690196250765341935489, 21051709876884462338789, 36735943929057591607229, 5161072585893374326548, 476032036434469891489653, 313279894743626396293969, 631137404675961496447, 520228434645813146253995, 313279894743626396293969, 260308859413648284094, 20508088110681274940658, 135702883402156217470, 328826266329766853641169, 10895246805490393490215, 40192380132262231861, 1042375216235616371850583, 66709976894124032304, 584873821167695048775, 20901485849148019068220, 542287540182829356820, 889883478243582193558664, 1481116144804533752490, 43291490440725737868, 2354126357671800385297, 803514535144345215577, 873662571590765126537, 10931002393003688291976, 1039185785827705707669073, 1020720360961553421402732, 36865413572426091220421]

private def localReplay444_directCoeff (j : Fin 76) (i : Fin 3) : ℤ :=
  let code := localReplay444_supportWords[j.val/16]! >>> (86*(j.val%16))
  (((code >>> (2+28*i.val)) % (2^28)):ℤ)-100000000

private def localReplay444_directUpper (j : Fin 76) (i : Fin 3) : ℕ :=
  (localReplay444_directCaps[j.val]! >>> (27*i.val)) % (2^27)

private abbrev localReplay444_directValid (j : Fin 76) : Prop :=
  (∀ i : Fin 3, (localReplay444_directCoeff j i).natAbs≤100000000 ∧
    (localReplay444_directCoeff j i).natAbs^31≤(100000000:ℕ)^10*(localReplay444_directUpper j i)^21) ∧
  localReplay444_directUpper j 0 + localReplay444_directUpper j 1 + localReplay444_directUpper j 2≤100000000

private def localReplay444_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤76) (j : Fin n) :
    Fin 76 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay444_supportThrough32 : ∀ j : Fin 32,localReplay444_directValid (localReplay444_supportIndex 0 (by decide) j) := by
  decide +kernel

private theorem localReplay444_supportThrough64 : ∀ j : Fin 32,localReplay444_directValid (localReplay444_supportIndex 32 (by decide) j) := by
  decide +kernel

private theorem localReplay444_supportThrough76 : ∀ j : Fin 12,localReplay444_directValid (localReplay444_supportIndex 64 (by decide) j) := by
  decide +kernel

private theorem localReplay444_support_checked : ∀ j,localReplay444_directValid j := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : localReplay444_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := localReplay444_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h64 : j.val<64
  · let offset : Fin 32 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay444_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay444_supportThrough64 offset
    rwa [atIndex] at valid
  by_cases h76 : j.val<76
  · let offset : Fin 12 := ⟨j.val-64,by omega⟩
    have atIndex : localReplay444_supportIndex 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := localReplay444_supportThrough76 offset
    rwa [atIndex] at valid
  omega

private def localReplay444_packedTree0 : ScopedClippedTree 76 13 :=
  .split 1 false
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 522591097707829645120963686176176226181286611499427382174391478537800344297670229042328637977378594275097553709095184952889604773485923478039364155775904732907223756387782301390938316131015173432101659446329601684464540859400241299264538943037570 (-176544991078746321789/50000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1457928276864909728183231758217106318570323583411122783282003213458889661752184559891721731048209872198079083270207131120895592687349108985327958688191597073516963549538904931071734336882187899060234439333788305192434473191820534899624089136005378 (-1766326938563531076951/500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1758301385333318867203844813360039389093338142765750808969473586705774456753569284867895534667237537160100521616028780744546039727758885406499387661764364731032246007895042035708375535497508998169349578211123856536937410693303837752334560353738882 (-35407202811242560813260471/10034875000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-503/600:ℚ),(-503/600:ℚ),(97/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 1485318604776120748165751046415745945697125300613696603689956568031588643568248332374611710880582504472259432557327741611205785715600494622848177834497096682408120517660157906563572119850285495947670401944538565202421811829642045585444100368089218 (-444249075882965664813/125000000000000000000:ℚ) true)))

private theorem localReplay444_packedTree0OK : localReplay444_packedTree0.check localReplay444_model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  decide +kernel

private def localReplay444_packedTree1 : ScopedClippedTree 76 13 :=
  .split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1325522321726087271419219241649920676683457861734874934202499390997624303241140200706479863911553792102802218027334612961278536329181232889062512573479165365478109082766799523724907125317416724123800661542801358636225661495937380126998840423170178 (-2711267456219125843813199919/762650500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 911001453747992310601216350089147708369202628677223395129797660253264321198235201880983871932288959187418875191501867776312072116517394587329250957184936263464186516535738110010872577514216698656521735513341050684732102202496881485454780035330309 (-2694134956823426415557695357/762650500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1072019259738880618875875451609459709838143985843473719846557751538179905845002306235533984465267183920900504174344998748305704203366133492853577521082261363202453791221411417571474265303922814976640883234864828465886821847940191968799735021043842 (-1346947489905958897985751747/381325250000000000000000000:ℚ) true)))

private theorem localReplay444_packedTree1OK : localReplay444_packedTree1.check localReplay444_model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false true).bisect 2 false false)=true := by
  decide +kernel

private def localReplay444_packedTree2 : ScopedClippedTree 76 13 :=
  .split 0 true
  (.split 0 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 548973044717656165738881696319311514643585379417340563637684312566597024432920626533662998086169197016756470209539597033436859829140737585243910192971629761042231101210948971580402630149605551858418784845054033655986848589780163824811148991164546 (-1771281125189973871981/500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 831143724037009050342444490924921609647223133360890185425819526062783992840535612241214490028653281784631566840396336506269653416076343106762639191432251569291241888567001812135754111100691188016902815612010500728113173280117330674096545660272904 (-42352485715956991184338003/11916414062500000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1190924048467004352360960157752372617274631151657862581827742119938095440151825112411866611707543267069256263838620560723761932372211544938337816722422533633356414638809265062967860052791504125752393134058687608613685791012758336582911467184197762 (-22046443576505507343/6250000000000000000:ℚ) true))

private theorem localReplay444_packedTree2OK : localReplay444_packedTree2.check localReplay444_model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false true).bisect 2 false true)=true := by
  decide +kernel

private def localReplay444_packedTree3 : ScopedClippedTree 76 13 :=
  .split 2 false localReplay444_packedTree1 localReplay444_packedTree2

private theorem localReplay444_packedTree3OK : localReplay444_packedTree3.check localReplay444_model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay444_packedTree1OK,localReplay444_packedTree2OK⟩

private def localReplay444_packedTree4 : ScopedClippedTree 76 13 :=
  .split 2 false localReplay444_packedTree0 localReplay444_packedTree3

private theorem localReplay444_packedTree4OK : localReplay444_packedTree4.check localReplay444_model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay444_packedTree0OK,localReplay444_packedTree3OK⟩

private def localReplay444_packedTree5 : ScopedClippedTree 76 13 :=
  .split 1 false
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3087456471860176876417495051869006572315750471038232542069853162718139382127246916624398615120305957795764042952569421991001661126179222041345159737616040825616190267708707215533252970497341854201053826107543904296775708343572622813846249432256642 (-27120088728416762190296099/7626505000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1627829519037070918441386305151210219814814138483883028716735253469681628288595456569376970690008700490981364289190244108376464518617702577854154079344223087216524149328217135645645778636750505847268206643530831440330410198623729944618443855392898 (-339248305846394310229136877/95331312500000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-259498277/305060200:ℚ),(45561923/305060200:ℚ),(45561923/305060200:ℚ),(-1/10:ℚ),(0:ℚ),(0:ℚ),(-46699/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2339324318844825948619275348819322558617261957851021140997173777438316304899123342902583087196472233472905330144654624282920694358456659683147560086791617709339136920003258561242183340890455980199400372734505402319277963470264660841506700375453826 (-444073929112134971257/125000000000000000000:ℚ) true))

private theorem localReplay444_packedTree5OK : localReplay444_packedTree5.check localReplay444_model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true)=true := by
  decide +kernel

private def localReplay444_packedTree6 : ScopedClippedTree 76 13 :=
  .split 1 false localReplay444_packedTree4 localReplay444_packedTree5

private theorem localReplay444_packedTree6OK : localReplay444_packedTree6.check localReplay444_model ((tailRatioRanges (1:ℚ)).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay444_packedTree4OK,localReplay444_packedTree5OK⟩

private theorem localReplay444_tree_checked : localReplay444_tree.check localReplay444_model ((tailRatioRanges (1:ℚ)).bisect 0 false false)=true := by
  rw [show localReplay444_tree=localReplay444_packedTree6 from rfl]
  exact localReplay444_packedTree6OK

private theorem localReplay444_scoped_sound_of_rows {n ns nc : ℕ} {M : ClippedChartReplay n ns nc 0}
    {p : ℝ} {a : ℚ} {X : Matrix3} (base : ClippedRowsHold M p a X) {R : RatioRanges}
    (hR : R.Contains X M.core.orders M.core.signs) (localReplay444_tree : ScopedClippedTree ns nc)
    (banks : localReplay444_tree.BanksSound M p X R) (checking : localReplay444_tree.check M R=true) : False := by
  induction localReplay444_tree generalizing R with
  | split i s l r left right =>
    have both := Bool.and_eq_true_iff.mp checking
    rcases R.covers_bisection hR i s with first | second
    · exact left first banks.1 both.1
    · exact right second banks.2 both.2
  | order i => exact ClippedChartTree.sound_of_rows base hR (.order i) checking
  | leaf rows c =>
    have localFacts : ClippedRowsHold (M.withBank rows) p a X :=
      ⟨base.chart,base.pLower,base.aLeP,base.caps,base.mainPos,banks hR,base.extra,base.support⟩
    have checked : (ClippedChartTree.leaf c).checkList (M.withBank rows) R=true := checking
    exact ClippedChartTree.sound_of_rows localFacts hR (.leaf c)
      (ClippedChartTree.check_of_checkList (.leaf c) checked)

private theorem localReplay444_numeric300Collision48ScopedP3D1To31D10FloorShortPairMassPairDeficitRow63D1000DirectSupportTaGrouped4Support16 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay444_model.core.parameters p X localReplay444_model.core.orders localReplay444_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay444_model.core.signs i (localReplay444_model.core.orders i 0))
    (bank : localReplay444_tree.BanksSound localReplay444_model p X ((tailRatioRanges (1:ℚ)).bisect 0 false false))
    (ranges : ((tailRatioRanges (1:ℚ)).bisect 0 false false).Contains X localReplay444_model.core.orders localReplay444_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(3 : ℝ) by norm_num).trans_le hL
  have hCore : ClippedRowsHold localReplay444_model p (3:ℚ) X := by
    refine ⟨chart,by norm_num,(by simpa using hL),localReplay444_cap_checked,mainPos,fun j => Fin.elim0 j,?_,?_⟩
    · simp only [localReplay444_model,asRow,Row.eval]
      simp
    · intro j
      apply lpSupportRow_of_norm_support
      intro x
      have h := localReplay444_support_checked j
      have power (i : Fin 3) :
          (localReplay444_directCoeff j i).natAbs^31 * (100000000:ℕ)^21 ≤
            (localReplay444_directUpper j i)^21 * (100000000:ℕ)^31 := by
        have H := Nat.mul_le_mul_right ((100000000:ℕ)^21) (h.1 i).2
        convert H using 1
        rw [show (31:ℕ)=10+21 from rfl,pow_add]
        ac_rfl
      have bound := integer_support_interval (b := (31/10:ℝ)) (m := 31) (n := 21) (D := 100000000)
        (by norm_num) (by norm_num) pPositive (by norm_num) hU (by norm_num)
        (localReplay444_directCoeff j) (localReplay444_directUpper j) (fun i => (h.1 i).1) power h.2 x
      change (∑ i : Fin 3, (((localReplay444_directCoeff j i : ℚ)/100000000 : ℚ) : ℝ)*x i) ≤ lpNorm p x
      norm_num only [Nat.cast_ofNat] at bound
      simpa only [Rat.cast_div,Rat.cast_intCast,Rat.cast_ofNat] using bound
  exact localReplay444_scoped_sound_of_rows hCore ranges localReplay444_tree bank localReplay444_tree_checked

theorem exclude300Collision48ScopedP3D1To31D10FloorShortPairMassPairDeficitRow63D1000DirectSupportTaGrouped4Support16 {p : ℝ} (P : PairSignMatrix) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ))
    (ordered : OrderedChart p (localReplay444_model.core.parameters.k:ℝ) (localReplay444_model.core.parameters.A:ℝ)
      (localReplay444_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay444_model.core.orders localReplay444_model.core.signs)
    (floor : ∀ i : Fin 3,(63/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (pairFloor0 : ∀ i : Fin 3,
      (((45561923/305060200:ℚ) : ℚ) : ℝ) * (Finset.univ.sum fun k => lpNorm p (pairOrbitRow P k)) -
      (((46699/15253010:ℚ) : ℚ) : ℝ) * lpNorm p (total (pairOrbitRow P)) -
      (((1/10:ℚ) : ℚ) : ℝ) * lpNorm p (pair (pairOrbitRow P) i) ≤ lpNorm p (pairOrbitRow P i))
    (pairFloor1 : ∀ i : Fin 3,
      (((948928811/7626505000:ℚ) : ℚ) : ℝ) * (Finset.univ.sum fun k => lpNorm p (pairOrbitRow P k)) -
      (((-1016801/7626505:ℚ) : ℚ) : ℝ) * lpNorm p (total (pairOrbitRow P)) -
      (((1/5:ℚ) : ℚ) : ℝ) * lpNorm p (pair (pairOrbitRow P) i) ≤ lpNorm p (pairOrbitRow P i))
    (pairFloor2 : ∀ i : Fin 3,
      (((759309547/7626505000:ℚ) : ℚ) : ℝ) * (Finset.univ.sum fun k => lpNorm p (pairOrbitRow P k)) -
      (((-4110903/15253010:ℚ) : ℚ) : ℝ) * lpNorm p (total (pairOrbitRow P)) -
      (((3/10:ℚ) : ℚ) : ℝ) * lpNorm p (pair (pairOrbitRow P) i) ≤ lpNorm p (pairOrbitRow P i))
    (massCap : ∀ i : Fin 3, lpNorm p (pairOrbitRow P i) ≤
      (503/600 : ℝ) * (Finset.univ.sum fun j => lpNorm p (pairOrbitRow P j)))
    (region : ((tailRatioRanges (1:ℚ)).bisect 0 false false).Contains (pairOrbitRow P) localReplay444_model.core.orders localReplay444_model.core.signs) : False := by
  have hA : (localReplay444_model.core.parameters.A:ℝ)<3 := by
    change (((2525301/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<localReplay444_model.core.parameters.k := by
    change (1:ℝ)<(((27331/25000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<localReplay444_model.core.parameters.d := by
    change (0:ℝ)<(((693361/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay444_model.core.parameters.firstTail:ℝ)=(251984209979/200000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)=(251984209979/200000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay444_model.core.parameters.firstTail:ℝ)+(localReplay444_model.core.parameters.secondTail:ℝ)=(576899828123/400000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)+(((14586281633/80000000000:ℚ):ℚ):ℝ)=(576899828123/400000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (3 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(251984209979/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(3:ℚ)) ⟨251984209979, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(576899828123/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(3:ℚ)) ⟨576899828123, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay444_model.core.signs i (localReplay444_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply localReplay444_numeric300Collision48ScopedP3D1To31D10FloorShortPairMassPairDeficitRow63D1000DirectSupportTaGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  constructor
  · constructor
    · constructor
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 (pairFloor2 0)
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
          · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-503/600:ℚ),(-503/600:ℚ),(97/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-503/600:ℚ),(-503/600:ℚ),(97/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=asRow (rowForm 2 - (fun j => ((503/600:ℚ) : ℚ)*sumRowForm j)) := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact (by simp only [rowOk,asRow_eval,asRow_bound,dot_sub,dot_mul_const,sumRowForm,dot_add,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (by simpa only [Fin.sum_univ_three] using massCap 2))
    · constructor
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 (pairFloor2 0)
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
      · constructor
        · constructor
          · exact fun _ j => Fin.elim0 j
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
  · constructor
    · constructor
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 (pairFloor2 0)
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 (pairFloor2 0)
    · intro region
      intro j
      let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
      change rowOk _
      fin_cases j
      · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-259498277/305060200:ℚ),(45561923/305060200:ℚ),(45561923/305060200:ℚ),(-1/10:ℚ),(0:ℚ),(0:ℚ),(-46699/15253010:ℚ)]) (0:ℚ))
        have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-259498277/305060200:ℚ),(45561923/305060200:ℚ),(45561923/305060200:ℚ),(-1/10:ℚ),(0:ℚ),(0:ℚ),(-46699/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (45561923/305060200:ℚ) (46699/15253010:ℚ) (1/10:ℚ) 0 := by
          congr 1
          funext i
          fin_cases i <;> decide +kernel
        rw [h]
        exact stationaryPairDeficitRule.sound (45561923/305060200:ℚ) (46699/15253010:ℚ) (1/10:ℚ) 0 (pairFloor0 0)

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

open scoped BigOperators

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay445_supportWords : Array ℕ := #[281454621692172717359416695448336423822959013579633283932428644612455521283239156337935605988795633737232473749108404584447816112896274127051996152170161035738958111180913883708250955388586386698123436266506689107456865916510372151903428125202969940691242225800111820020141210273284910764480259910411062858811328935689447141732238637813186665419651202849573319751879766317704917749172121951734687728019289052545138,
  802224189109129198101620258568593198153540746739430967162977106161159156953385719167273867550440988185774551305937398326452307578655177152984103998265933378920168238063510887412225428634200980360502883174441524897489989895024889316990086173893112446188600777046917267707975117076143300844863347438023043222939784845253946883473818416463529767812420814017718330964050041341744624186682819551788036580098329194261906,
  37090383395008369405803849608727271341736190646495987637151230317651463612441856655418846959890553246903334749304088177341020602761533456897022450285814287828352954881940414977828408043988494339623707073968294177123429820873729865071]

private def localReplay445_model : ClippedChartReplay 64 41 10 0 where
  core := ⟨⟨(27331/25000:ℚ),(2525301/1000000:ℚ),(693361/1000000:ℚ),(51984209979/200000000000:ℚ),(14586281633/80000000000:ℚ)⟩,![![0,1,2],![0,1,2],![1,0,2]],![![true,true,true],![true,true,false],![true,false,false]],
    (fun j => decodeChartSupport supportGrid310SharedP31D10N64 (by decide) (31/21:ℚ) localReplay445_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7792179692861/10000000000000:ℚ),(1630149639/3125000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8711550119403/10000000000000:ℚ),(844434497929/2500000000000:ℚ),(1017316715621/7500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20020955763/250000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(5/8:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8191850494029/10000000000000:ℚ),(138035538827/312500000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(5/8:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8980833331541/10000000000000:ℚ),(35489644593/125000000000:ℚ),(661938628003/6250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(718178295591/1000000000000:ℚ),(1058091317/1953125000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(5/8:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7192673491109/10000000000000:ℚ),(1781321035041/3125000000000:ℚ),(661938628003/6250000000000:ℚ)⟩⟩,⟨⟨(5/8:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2076906325299/2500000000000:ℚ),(489538051999/1250000000000:ℚ),(1017316715621/7500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5781194206019/10000000000000:ℚ),(5463659407171/7500000000000:ℚ),(1017316715621/7500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2050406932893/2500000000000:ℚ),(2198791383689/5000000000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(2441406250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(2441406250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def localReplay445_tree : ScopedClippedTree 41 10 :=
  .split 0 false
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2851362866243140955156608891539501366986841509888290378238472731274816800049026031086556082214162204688134640570718089446571073001228296446259811850364564321271167824645791600669275930250054182264897270736127904455604954156798642326618141668065536 (-889839241065852371541/250000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2134036861766900977984738429498677207194873828627036611035686510830770048397935929839812992552873238882064553711211191029575081376966568871555718897823147868997153329844801732682529371561822528525392777691428739476380996763298570940112239269675264 (-1357241929597962056640678957/381325250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1388083847124533138737374525584201486286000214262551220084184474304672794653412308076203775891348166402448982092398724196824319563057901556039560565559964738339076079829645180267671707779259321938162382075520511228337923628292303959673648995840259 (-677288905722117705868984707/190662625000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2066509567041950463740496226122291330973830297601942426561060431444313597957954922785589995584423515254063143725734830069452334777205843871189488476250561834864119509065054536445215504794859762185837283380319286121942252577221879980448813603234054 (-88216939015516017639/25000000000000000000:ℚ) true)))))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(45561923/305060200:ℚ),(-259498277/305060200:ℚ),(45561923/305060200:ℚ),(0:ℚ),(-1/10:ℚ),(0:ℚ),(-46699/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2468327242399055890194177941180186838796857845708786962087346857704553050876161182151692200284575098762265459999553688094149717913387604255933621773429589863687166210666772252824222993759421691848740851813253676701580441848103905009764134910644488 (-1343200675617115323278266811/381325250000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(948928811/7626505000:ℚ),(-6677576189/7626505000:ℚ),(948928811/7626505000:ℚ),(0:ℚ),(-1/5:ℚ),(0:ℚ),(1016801/7626505:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 2668410001648941545519671799367441130840674970698983234204126211445193128388663825947298702151521953836607454587779875404844639646574873845590404640831091374902038847236726676935388789236920188611444524187604630082912641140129978423051984431628552 (-135243711210675467289671999/38132525000000000000000000:ℚ) true)))

private theorem localReplay445_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay445_model.capPower j) (localReplay445_model.caps j) (3:ℚ) := by
  decide +kernel

private def localReplay445_directCaps : Array ℕ := #[671831362329303727748, 160171900831907028190365, 1139593301087192234334, 6755833357269240539, 24824211398785221579, 111408852339377259600508, 56504371375560607326691, 23400965802546433697, 81309963874901968605022, 1810936459291015313699, 222262485465160368320303, 23875450063318153217730, 36245282112809359263, 184127625046989150167557, 1886903274680366523708, 729149141481505114148165, 631137404675961496447, 3648333211189402734006, 50638634632784091406, 361275433113569124855161, 182361928502032675582810, 311806185418937649034016, 2354126357671800385297, 169140435756627667096962, 17564273783275724506, 20162457432640712250937, 288626337514976963864370, 9303792066457826960541, 281750224245143182078146, 2630301540637685323, 790526284053556221656, 313279894743626396293969, 365800618003246223946, 339076023480898161600522, 208835563712004160668255, 102385963369510535469042, 100252022974505496726444, 116727851674809101979450, 361974736326508268171930, 25782068492900473448724, 192213786223588946321]

private def localReplay445_directCoeff (j : Fin 41) (i : Fin 3) : ℤ :=
  let code := localReplay445_supportWords[j.val/16]! >>> (86*(j.val%16))
  (((code >>> (2+28*i.val)) % (2^28)):ℤ)-100000000

private def localReplay445_directUpper (j : Fin 41) (i : Fin 3) : ℕ :=
  (localReplay445_directCaps[j.val]! >>> (27*i.val)) % (2^27)

private abbrev localReplay445_directValid (j : Fin 41) : Prop :=
  (∀ i : Fin 3, (localReplay445_directCoeff j i).natAbs≤100000000 ∧
    (localReplay445_directCoeff j i).natAbs^31≤(100000000:ℕ)^10*(localReplay445_directUpper j i)^21) ∧
  localReplay445_directUpper j 0 + localReplay445_directUpper j 1 + localReplay445_directUpper j 2≤100000000

private def localReplay445_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤41) (j : Fin n) :
    Fin 41 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay445_supportThrough32 : ∀ j : Fin 32,localReplay445_directValid (localReplay445_supportIndex 0 (by decide) j) := by
  decide +kernel

private theorem localReplay445_supportThrough41 : ∀ j : Fin 9,localReplay445_directValid (localReplay445_supportIndex 32 (by decide) j) := by
  decide +kernel

private theorem localReplay445_support_checked : ∀ j,localReplay445_directValid j := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : localReplay445_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := localReplay445_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h41 : j.val<41
  · let offset : Fin 9 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay445_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay445_supportThrough41 offset
    rwa [atIndex] at valid
  omega

private def localReplay445_packedTree0 : ScopedClippedTree 41 10 :=
  .split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2851362866243140955156608891539501366986841509888290378238472731274816800049026031086556082214162204688134640570718089446571073001228296446259811850364564321271167824645791600669275930250054182264897270736127904455604954156798642326618141668065536 (-889839241065852371541/250000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2134036861766900977984738429498677207194873828627036611035686510830770048397935929839812992552873238882064553711211191029575081376966568871555718897823147868997153329844801732682529371561822528525392777691428739476380996763298570940112239269675264 (-1357241929597962056640678957/381325250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1388083847124533138737374525584201486286000214262551220084184474304672794653412308076203775891348166402448982092398724196824319563057901556039560565559964738339076079829645180267671707779259321938162382075520511228337923628292303959673648995840259 (-677288905722117705868984707/190662625000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2066509567041950463740496226122291330973830297601942426561060431444313597957954922785589995584423515254063143725734830069452334777205843871189488476250561834864119509065054536445215504794859762185837283380319286121942252577221879980448813603234054 (-88216939015516017639/25000000000000000000:ℚ) true))))

private theorem localReplay445_packedTree0OK : localReplay445_packedTree0.check localReplay445_model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 false false)=true := by
  decide +kernel

private def localReplay445_packedTree1 : ScopedClippedTree 41 10 :=
  .split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(45561923/305060200:ℚ),(-259498277/305060200:ℚ),(45561923/305060200:ℚ),(0:ℚ),(-1/10:ℚ),(0:ℚ),(-46699/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2468327242399055890194177941180186838796857845708786962087346857704553050876161182151692200284575098762265459999553688094149717913387604255933621773429589863687166210666772252824222993759421691848740851813253676701580441848103905009764134910644488 (-1343200675617115323278266811/381325250000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(948928811/7626505000:ℚ),(-6677576189/7626505000:ℚ),(948928811/7626505000:ℚ),(0:ℚ),(-1/5:ℚ),(0:ℚ),(1016801/7626505:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 2668410001648941545519671799367441130840674970698983234204126211445193128388663825947298702151521953836607454587779875404844639646574873845590404640831091374902038847236726676935388789236920188611444524187604630082912641140129978423051984431628552 (-135243711210675467289671999/38132525000000000000000000:ℚ) true))

private theorem localReplay445_packedTree1OK : localReplay445_packedTree1.check localReplay445_model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 false true)=true := by
  decide +kernel

private def localReplay445_packedTree2 : ScopedClippedTree 41 10 :=
  .split 0 false localReplay445_packedTree0 localReplay445_packedTree1

private theorem localReplay445_packedTree2OK : localReplay445_packedTree2.check localReplay445_model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay445_packedTree0OK,localReplay445_packedTree1OK⟩

private theorem localReplay445_tree_checked : localReplay445_tree.check localReplay445_model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false)=true := by
  rw [show localReplay445_tree=localReplay445_packedTree2 from rfl]
  exact localReplay445_packedTree2OK

private theorem localReplay445_scoped_sound_of_rows {n ns nc : ℕ} {M : ClippedChartReplay n ns nc 0}
    {p : ℝ} {a : ℚ} {X : Matrix3} (base : ClippedRowsHold M p a X) {R : RatioRanges}
    (hR : R.Contains X M.core.orders M.core.signs) (localReplay445_tree : ScopedClippedTree ns nc)
    (banks : localReplay445_tree.BanksSound M p X R) (checking : localReplay445_tree.check M R=true) : False := by
  induction localReplay445_tree generalizing R with
  | split i s l r left right =>
    have both := Bool.and_eq_true_iff.mp checking
    rcases R.covers_bisection hR i s with first | second
    · exact left first banks.1 both.1
    · exact right second banks.2 both.2
  | order i => exact ClippedChartTree.sound_of_rows base hR (.order i) checking
  | leaf rows c =>
    have localFacts : ClippedRowsHold (M.withBank rows) p a X :=
      ⟨base.chart,base.pLower,base.aLeP,base.caps,base.mainPos,banks hR,base.extra,base.support⟩
    have checked : (ClippedChartTree.leaf c).checkList (M.withBank rows) R=true := checking
    exact ClippedChartTree.sound_of_rows localFacts hR (.leaf c)
      (ClippedChartTree.check_of_checkList (.leaf c) checked)

private theorem localReplay445_numeric300Collision48ScopedP3D1To31D10FloorShortPairMassPairDeficitRow63D1000DirectSupportTbeGrouped4Support16 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay445_model.core.parameters p X localReplay445_model.core.orders localReplay445_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay445_model.core.signs i (localReplay445_model.core.orders i 0))
    (bank : localReplay445_tree.BanksSound localReplay445_model p X (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false))
    (ranges : (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).Contains X localReplay445_model.core.orders localReplay445_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(3 : ℝ) by norm_num).trans_le hL
  have hCore : ClippedRowsHold localReplay445_model p (3:ℚ) X := by
    refine ⟨chart,by norm_num,(by simpa using hL),localReplay445_cap_checked,mainPos,fun j => Fin.elim0 j,?_,?_⟩
    · simp only [localReplay445_model,asRow,Row.eval]
      simp
    · intro j
      apply lpSupportRow_of_norm_support
      intro x
      have h := localReplay445_support_checked j
      have power (i : Fin 3) :
          (localReplay445_directCoeff j i).natAbs^31 * (100000000:ℕ)^21 ≤
            (localReplay445_directUpper j i)^21 * (100000000:ℕ)^31 := by
        have H := Nat.mul_le_mul_right ((100000000:ℕ)^21) (h.1 i).2
        convert H using 1
        rw [show (31:ℕ)=10+21 from rfl,pow_add]
        ac_rfl
      have bound := integer_support_interval (b := (31/10:ℝ)) (m := 31) (n := 21) (D := 100000000)
        (by norm_num) (by norm_num) pPositive (by norm_num) hU (by norm_num)
        (localReplay445_directCoeff j) (localReplay445_directUpper j) (fun i => (h.1 i).1) power h.2 x
      change (∑ i : Fin 3, (((localReplay445_directCoeff j i : ℚ)/100000000 : ℚ) : ℝ)*x i) ≤ lpNorm p x
      norm_num only [Nat.cast_ofNat] at bound
      simpa only [Rat.cast_div,Rat.cast_intCast,Rat.cast_ofNat] using bound
  exact localReplay445_scoped_sound_of_rows hCore ranges localReplay445_tree bank localReplay445_tree_checked

theorem exclude300Collision48ScopedP3D1To31D10FloorShortPairMassPairDeficitRow63D1000DirectSupportTbeGrouped4Support16 {p : ℝ} (P : PairSignMatrix) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ))
    (ordered : OrderedChart p (localReplay445_model.core.parameters.k:ℝ) (localReplay445_model.core.parameters.A:ℝ)
      (localReplay445_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay445_model.core.orders localReplay445_model.core.signs)
    (floor : ∀ i : Fin 3,(63/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (pairFloor0 : ∀ i : Fin 3,
      (((45561923/305060200:ℚ) : ℚ) : ℝ) * (Finset.univ.sum fun k => lpNorm p (pairOrbitRow P k)) -
      (((46699/15253010:ℚ) : ℚ) : ℝ) * lpNorm p (total (pairOrbitRow P)) -
      (((1/10:ℚ) : ℚ) : ℝ) * lpNorm p (pair (pairOrbitRow P) i) ≤ lpNorm p (pairOrbitRow P i))
    (pairFloor1 : ∀ i : Fin 3,
      (((948928811/7626505000:ℚ) : ℚ) : ℝ) * (Finset.univ.sum fun k => lpNorm p (pairOrbitRow P k)) -
      (((-1016801/7626505:ℚ) : ℚ) : ℝ) * lpNorm p (total (pairOrbitRow P)) -
      (((1/5:ℚ) : ℚ) : ℝ) * lpNorm p (pair (pairOrbitRow P) i) ≤ lpNorm p (pairOrbitRow P i))
    (pairFloor2 : ∀ i : Fin 3,
      (((759309547/7626505000:ℚ) : ℚ) : ℝ) * (Finset.univ.sum fun k => lpNorm p (pairOrbitRow P k)) -
      (((-4110903/15253010:ℚ) : ℚ) : ℝ) * lpNorm p (total (pairOrbitRow P)) -
      (((3/10:ℚ) : ℚ) : ℝ) * lpNorm p (pair (pairOrbitRow P) i) ≤ lpNorm p (pairOrbitRow P i))
    (massCap : ∀ i : Fin 3, lpNorm p (pairOrbitRow P i) ≤
      (503/600 : ℝ) * (Finset.univ.sum fun j => lpNorm p (pairOrbitRow P j)))
    (region : (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).Contains (pairOrbitRow P) localReplay445_model.core.orders localReplay445_model.core.signs) : False := by
  have hA : (localReplay445_model.core.parameters.A:ℝ)<3 := by
    change (((2525301/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<localReplay445_model.core.parameters.k := by
    change (1:ℝ)<(((27331/25000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<localReplay445_model.core.parameters.d := by
    change (0:ℝ)<(((693361/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay445_model.core.parameters.firstTail:ℝ)=(251984209979/200000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)=(251984209979/200000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay445_model.core.parameters.firstTail:ℝ)+(localReplay445_model.core.parameters.secondTail:ℝ)=(576899828123/400000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)+(((14586281633/80000000000:ℚ):ℚ):ℝ)=(576899828123/400000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (3 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(251984209979/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(3:ℚ)) ⟨251984209979, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(576899828123/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(3:ℚ)) ⟨576899828123, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay445_model.core.signs i (localReplay445_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply localReplay445_numeric300Collision48ScopedP3D1To31D10FloorShortPairMassPairDeficitRow63D1000DirectSupportTbeGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  constructor
  · constructor
    · intro region
      intro j
      let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
      change rowOk _
      fin_cases j
      · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
        have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
          congr 1
          funext i
          fin_cases i <;> decide +kernel
        rw [h]
        exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
    · constructor
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
  · constructor
    · intro region
      intro j
      let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
      change rowOk _
      fin_cases j
      · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(45561923/305060200:ℚ),(-259498277/305060200:ℚ),(45561923/305060200:ℚ),(0:ℚ),(-1/10:ℚ),(0:ℚ),(-46699/15253010:ℚ)]) (0:ℚ))
        have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(45561923/305060200:ℚ),(-259498277/305060200:ℚ),(45561923/305060200:ℚ),(0:ℚ),(-1/10:ℚ),(0:ℚ),(-46699/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (45561923/305060200:ℚ) (46699/15253010:ℚ) (1/10:ℚ) 1 := by
          congr 1
          funext i
          fin_cases i <;> decide +kernel
        rw [h]
        exact stationaryPairDeficitRule.sound (45561923/305060200:ℚ) (46699/15253010:ℚ) (1/10:ℚ) 1 (pairFloor0 1)
    · intro region
      intro j
      let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
      change rowOk _
      fin_cases j
      · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(948928811/7626505000:ℚ),(-6677576189/7626505000:ℚ),(948928811/7626505000:ℚ),(0:ℚ),(-1/5:ℚ),(0:ℚ),(1016801/7626505:ℚ)]) (0:ℚ))
        have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(948928811/7626505000:ℚ),(-6677576189/7626505000:ℚ),(948928811/7626505000:ℚ),(0:ℚ),(-1/5:ℚ),(0:ℚ),(1016801/7626505:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (948928811/7626505000:ℚ) (-1016801/7626505:ℚ) (1/5:ℚ) 1 := by
          congr 1
          funext i
          fin_cases i <;> decide +kernel
        rw [h]
        exact stationaryPairDeficitRule.sound (948928811/7626505000:ℚ) (-1016801/7626505:ℚ) (1/5:ℚ) 1 (pairFloor1 1)
      · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
        have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
          congr 1
          funext i
          fin_cases i <;> decide +kernel
        rw [h]
        exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

open scoped BigOperators

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay446_supportWords : Array ℕ := #[614919031530706878912473453625260305041748996540575383587106813631975882528020521328567049419426209711058586865285970929889690026923256036878066273815818685871935357806637247147505821045979937162973210589570710902400156592409581600228881236337387830302593762734541745026014783602825721495876982027389004492546002844099087595079099735547109426602268306925324356714171881897557676344656656660579068146216383207192242,
  696560993578993815612983094756005728951454205109885758608992421884144889929972913581055720458038793011381263362926453549008136643508316336598108850521651070266887962841923286615452828268637499004035466875815058521575674462758582889136796083597363641465665341493523286070454142260832270028459782217704531254717943061345664183775623001608483199083032435647060132658691971518289252985768413290159176130657994313281159,
  103305689392110584388988107483954548118683972851450202371248231717495425699589144612926695719837290759721425589131893825356890390173550484325135956708176673606490490282702058290209701920143436893892424822529051943221473090764218758987488265319749412462855713614727968596206555370013566809203429868255424202146080912361125620689841488827495581490011716697554413110]

private def localReplay446_model : ClippedChartReplay 64 46 10 0 where
  core := ⟨⟨(27331/25000:ℚ),(2525301/1000000:ℚ),(693361/1000000:ℚ),(51984209979/200000000000:ℚ),(14586281633/80000000000:ℚ)⟩,![![0,1,2],![0,1,2],![1,0,2]],![![true,true,true],![true,true,false],![true,false,false]],
    (fun j => decodeChartSupport supportGrid310SharedP31D10N64 (by decide) (31/21:ℚ) localReplay446_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(1/2:ℚ),(5/8:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8980833331541/10000000000000:ℚ),(35489644593/125000000000:ℚ),(661938628003/6250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2599210498949/10000000000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(5/8:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2076906325299/2500000000000:ℚ),(489538051999/1250000000000:ℚ),(1017316715621/7500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20020955763/250000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2050406932893/2500000000000:ℚ),(2198791383689/5000000000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8711550119403/10000000000000:ℚ),(844434497929/2500000000000:ℚ),(1017316715621/7500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7121851197247/10000000000000:ℚ),(1639283959007/2500000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5781194206019/10000000000000:ℚ),(5463659407171/7500000000000:ℚ),(1017316715621/7500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(718178295591/1000000000000:ℚ),(1058091317/1953125000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7792179692861/10000000000000:ℚ),(1630149639/3125000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(2441406250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩]]
  bank := ![]

private def localReplay446_tree : ScopedClippedTree 46 10 :=
  .split 0 false
  (.split 1 false
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-503/600:ℚ),(-503/600:ℚ),(97/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 855125237944861513810930813632298189292708101663823148374920375853097456211981273437742444059583917248917691242274697838241817251071011322287748918872533925563874892203101918419143754742085048082170911774660482424443374456978539988930358326198528 (-6786243744417384911204887101/1906626250000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-503/600:ℚ),(-503/600:ℚ),(97/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 2496352386121822468815148006924694350257139679231591843783475683097503952362265705939416650392766125513155606915437753688964246664590756745136936815129074437401457388240953503163649013761923528674991381314675311978991217895619387985330680850415874 (-6756013024090024943910605727/1906626250000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1463683164024455721462958670093646922611898330722052244194343079368125667469253330703536736437201842033155383081665952857443224083508701612278256183986047161310466085501687881340182227973380836239584683247465127768969583468737957583640488791900418 (-6761601552827044991838708817/1906626250000000000000000000:ℚ) true))))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-503/600:ℚ),(-503/600:ℚ),(97/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 2346905799161147604311105520320269314965848661818664045168381402893482878312737758944943097955127358995396100520880930920563741934216983402701698450612496158633402732157992702080619772239269557681539886072750537611758869157642688089657320245215493 (-678469136375466156602906319/190662625000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1366323719712359548823624739874612271547816384227972646079111809173698005082425833965011671448680289125510894619930264143647864316220507194365126081558238850488186799666287029796372729465936222268299841283110467624234276452296212167846975488524549 (-2713469539236667220591155797/762650500000000000000000000:ℚ) true))))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3078779275281558302741302778063120645634064948509687332702890955086744385752411062861970604520018756850176217400776383753085979432934197298895779575654409214432196836809888651545297568304522977077082168288676033362011934236110182878280785759756416 (-2704386930759963283191292169/762650500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2767016546988506131358047471995881525129798672585932252902759306606385530323580390626360031439171483305802125025284287801418589579588411287346987227442160580710062673085159829940509842052042605659359367042396806269166385500684841007056321504129287 (-2714370579328584543820894657/762650500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2287090688254175682468855078116622244782342607936430016671314126525391545692617671847122427053049328244409949981265315505704990971703417519514217204803776300109125408103768291575065362116501037371762338942364975826071021519639531129073426994176263 (-2714474133986250895807266329/762650500000000000000000000:ℚ) true))))

private theorem localReplay446_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay446_model.capPower j) (localReplay446_model.caps j) (3:ℚ) := by
  decide +kernel

private def localReplay446_directCaps : Array ℕ := #[123383678883914677971, 128948283933784220593, 733433472401260709422885, 209258309275812079867725, 147368126856826863, 9134377466607657434, 720794823016187997750521, 6974569766822418286, 102385963369510535469042, 224192316731949876854265, 153357922144540723813, 119977234182090615968, 487797788130642852928, 2354126357671800385297, 77136946103753247981746, 55993057361160582301, 132767303837649131281, 122030801908520045886, 442323297059212219249817, 513873532987415563104226, 313279894743626396293969, 623109730434293085204698, 268704342743468647549, 112361896716259157, 328514686025864487, 35309851546371259502, 530110073552761480430962, 47474003241414010808863, 135145551150254091260, 155898321685993131085, 590691088986774325185728, 92461162804526608826427, 1824472950078394661, 195984108772989084802, 365344438767596513116376, 25654618153858462259, 46182966828832482354001, 85706771431961278143084, 89207493049678256172306, 86183261651947967214, 96508746404449458962, 361707871093122171135933, 404351608689160053316691, 94350132817087226666806, 389611092559004728922483, 1084292774679986060820]

private def localReplay446_directCoeff (j : Fin 46) (i : Fin 3) : ℤ :=
  let code := localReplay446_supportWords[j.val/16]! >>> (86*(j.val%16))
  (((code >>> (2+28*i.val)) % (2^28)):ℤ)-100000000

private def localReplay446_directUpper (j : Fin 46) (i : Fin 3) : ℕ :=
  (localReplay446_directCaps[j.val]! >>> (27*i.val)) % (2^27)

private abbrev localReplay446_directValid (j : Fin 46) : Prop :=
  (∀ i : Fin 3, (localReplay446_directCoeff j i).natAbs≤100000000 ∧
    (localReplay446_directCoeff j i).natAbs^31≤(100000000:ℕ)^10*(localReplay446_directUpper j i)^21) ∧
  localReplay446_directUpper j 0 + localReplay446_directUpper j 1 + localReplay446_directUpper j 2≤100000000

private def localReplay446_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤46) (j : Fin n) :
    Fin 46 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay446_supportThrough32 : ∀ j : Fin 32,localReplay446_directValid (localReplay446_supportIndex 0 (by decide) j) := by
  decide +kernel

private theorem localReplay446_supportThrough46 : ∀ j : Fin 14,localReplay446_directValid (localReplay446_supportIndex 32 (by decide) j) := by
  decide +kernel

private theorem localReplay446_support_checked : ∀ j,localReplay446_directValid j := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : localReplay446_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := localReplay446_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h46 : j.val<46
  · let offset : Fin 14 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay446_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay446_supportThrough46 offset
    rwa [atIndex] at valid
  omega

private def localReplay446_packedTree0 : ScopedClippedTree 46 10 :=
  .split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-503/600:ℚ),(-503/600:ℚ),(97/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 855125237944861513810930813632298189292708101663823148374920375853097456211981273437742444059583917248917691242274697838241817251071011322287748918872533925563874892203101918419143754742085048082170911774660482424443374456978539988930358326198528 (-6786243744417384911204887101/1906626250000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-503/600:ℚ),(-503/600:ℚ),(97/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 2496352386121822468815148006924694350257139679231591843783475683097503952362265705939416650392766125513155606915437753688964246664590756745136936815129074437401457388240953503163649013761923528674991381314675311978991217895619387985330680850415874 (-6756013024090024943910605727/1906626250000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1463683164024455721462958670093646922611898330722052244194343079368125667469253330703536736437201842033155383081665952857443224083508701612278256183986047161310466085501687881340182227973380836239584683247465127768969583468737957583640488791900418 (-6761601552827044991838708817/1906626250000000000000000000:ℚ) true)))

private theorem localReplay446_packedTree0OK : localReplay446_packedTree0.check localReplay446_model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 false false).bisect 0 false false).bisect 1 false false)=true := by
  decide +kernel

private def localReplay446_packedTree1 : ScopedClippedTree 46 10 :=
  .split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-503/600:ℚ),(-503/600:ℚ),(97/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 2346905799161147604311105520320269314965848661818664045168381402893482878312737758944943097955127358995396100520880930920563741934216983402701698450612496158633402732157992702080619772239269557681539886072750537611758869157642688089657320245215493 (-678469136375466156602906319/190662625000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1366323719712359548823624739874612271547816384227972646079111809173698005082425833965011671448680289125510894619930264143647864316220507194365126081558238850488186799666287029796372729465936222268299841283110467624234276452296212167846975488524549 (-2713469539236667220591155797/762650500000000000000000000:ℚ) true))

private theorem localReplay446_packedTree1OK : localReplay446_packedTree1.check localReplay446_model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 false false).bisect 0 false false).bisect 1 false true)=true := by
  decide +kernel

private def localReplay446_packedTree2 : ScopedClippedTree 46 10 :=
  .split 1 false localReplay446_packedTree0 localReplay446_packedTree1

private theorem localReplay446_packedTree2OK : localReplay446_packedTree2.check localReplay446_model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay446_packedTree0OK,localReplay446_packedTree1OK⟩

private def localReplay446_packedTree3 : ScopedClippedTree 46 10 :=
  .split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3078779275281558302741302778063120645634064948509687332702890955086744385752411062861970604520018756850176217400776383753085979432934197298895779575654409214432196836809888651545297568304522977077082168288676033362011934236110182878280785759756416 (-2704386930759963283191292169/762650500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2767016546988506131358047471995881525129798672585932252902759306606385530323580390626360031439171483305802125025284287801418589579588411287346987227442160580710062673085159829940509842052042605659359367042396806269166385500684841007056321504129287 (-2714370579328584543820894657/762650500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2287090688254175682468855078116622244782342607936430016671314126525391545692617671847122427053049328244409949981265315505704990971703417519514217204803776300109125408103768291575065362116501037371762338942364975826071021519639531129073426994176263 (-2714474133986250895807266329/762650500000000000000000000:ℚ) true)))

private theorem localReplay446_packedTree3OK : localReplay446_packedTree3.check localReplay446_model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 false false).bisect 0 false true)=true := by
  decide +kernel

private def localReplay446_packedTree4 : ScopedClippedTree 46 10 :=
  .split 0 false localReplay446_packedTree2 localReplay446_packedTree3

private theorem localReplay446_packedTree4OK : localReplay446_packedTree4.check localReplay446_model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay446_packedTree2OK,localReplay446_packedTree3OK⟩

private theorem localReplay446_tree_checked : localReplay446_tree.check localReplay446_model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 false false)=true := by
  rw [show localReplay446_tree=localReplay446_packedTree4 from rfl]
  exact localReplay446_packedTree4OK

private theorem localReplay446_scoped_sound_of_rows {n ns nc : ℕ} {M : ClippedChartReplay n ns nc 0}
    {p : ℝ} {a : ℚ} {X : Matrix3} (base : ClippedRowsHold M p a X) {R : RatioRanges}
    (hR : R.Contains X M.core.orders M.core.signs) (localReplay446_tree : ScopedClippedTree ns nc)
    (banks : localReplay446_tree.BanksSound M p X R) (checking : localReplay446_tree.check M R=true) : False := by
  induction localReplay446_tree generalizing R with
  | split i s l r left right =>
    have both := Bool.and_eq_true_iff.mp checking
    rcases R.covers_bisection hR i s with first | second
    · exact left first banks.1 both.1
    · exact right second banks.2 both.2
  | order i => exact ClippedChartTree.sound_of_rows base hR (.order i) checking
  | leaf rows c =>
    have localFacts : ClippedRowsHold (M.withBank rows) p a X :=
      ⟨base.chart,base.pLower,base.aLeP,base.caps,base.mainPos,banks hR,base.extra,base.support⟩
    have checked : (ClippedChartTree.leaf c).checkList (M.withBank rows) R=true := checking
    exact ClippedChartTree.sound_of_rows localFacts hR (.leaf c)
      (ClippedChartTree.check_of_checkList (.leaf c) checked)

private theorem localReplay446_numeric300Collision48ScopedP3D1To31D10FloorShortPairMassPairDeficitRow63D1000DirectSupportTbfeGrouped4Support16 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay446_model.core.parameters p X localReplay446_model.core.orders localReplay446_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay446_model.core.signs i (localReplay446_model.core.orders i 0))
    (bank : localReplay446_tree.BanksSound localReplay446_model p X ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 false false))
    (ranges : ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 false false).Contains X localReplay446_model.core.orders localReplay446_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(3 : ℝ) by norm_num).trans_le hL
  have hCore : ClippedRowsHold localReplay446_model p (3:ℚ) X := by
    refine ⟨chart,by norm_num,(by simpa using hL),localReplay446_cap_checked,mainPos,fun j => Fin.elim0 j,?_,?_⟩
    · simp only [localReplay446_model,asRow,Row.eval]
      simp
    · intro j
      apply lpSupportRow_of_norm_support
      intro x
      have h := localReplay446_support_checked j
      have power (i : Fin 3) :
          (localReplay446_directCoeff j i).natAbs^31 * (100000000:ℕ)^21 ≤
            (localReplay446_directUpper j i)^21 * (100000000:ℕ)^31 := by
        have H := Nat.mul_le_mul_right ((100000000:ℕ)^21) (h.1 i).2
        convert H using 1
        rw [show (31:ℕ)=10+21 from rfl,pow_add]
        ac_rfl
      have bound := integer_support_interval (b := (31/10:ℝ)) (m := 31) (n := 21) (D := 100000000)
        (by norm_num) (by norm_num) pPositive (by norm_num) hU (by norm_num)
        (localReplay446_directCoeff j) (localReplay446_directUpper j) (fun i => (h.1 i).1) power h.2 x
      change (∑ i : Fin 3, (((localReplay446_directCoeff j i : ℚ)/100000000 : ℚ) : ℝ)*x i) ≤ lpNorm p x
      norm_num only [Nat.cast_ofNat] at bound
      simpa only [Rat.cast_div,Rat.cast_intCast,Rat.cast_ofNat] using bound
  exact localReplay446_scoped_sound_of_rows hCore ranges localReplay446_tree bank localReplay446_tree_checked

theorem exclude300Collision48ScopedP3D1To31D10FloorShortPairMassPairDeficitRow63D1000DirectSupportTbfeGrouped4Support16 {p : ℝ} (P : PairSignMatrix) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ))
    (ordered : OrderedChart p (localReplay446_model.core.parameters.k:ℝ) (localReplay446_model.core.parameters.A:ℝ)
      (localReplay446_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay446_model.core.orders localReplay446_model.core.signs)
    (floor : ∀ i : Fin 3,(63/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (pairFloor0 : ∀ i : Fin 3,
      (((45561923/305060200:ℚ) : ℚ) : ℝ) * (Finset.univ.sum fun k => lpNorm p (pairOrbitRow P k)) -
      (((46699/15253010:ℚ) : ℚ) : ℝ) * lpNorm p (total (pairOrbitRow P)) -
      (((1/10:ℚ) : ℚ) : ℝ) * lpNorm p (pair (pairOrbitRow P) i) ≤ lpNorm p (pairOrbitRow P i))
    (pairFloor1 : ∀ i : Fin 3,
      (((948928811/7626505000:ℚ) : ℚ) : ℝ) * (Finset.univ.sum fun k => lpNorm p (pairOrbitRow P k)) -
      (((-1016801/7626505:ℚ) : ℚ) : ℝ) * lpNorm p (total (pairOrbitRow P)) -
      (((1/5:ℚ) : ℚ) : ℝ) * lpNorm p (pair (pairOrbitRow P) i) ≤ lpNorm p (pairOrbitRow P i))
    (pairFloor2 : ∀ i : Fin 3,
      (((759309547/7626505000:ℚ) : ℚ) : ℝ) * (Finset.univ.sum fun k => lpNorm p (pairOrbitRow P k)) -
      (((-4110903/15253010:ℚ) : ℚ) : ℝ) * lpNorm p (total (pairOrbitRow P)) -
      (((3/10:ℚ) : ℚ) : ℝ) * lpNorm p (pair (pairOrbitRow P) i) ≤ lpNorm p (pairOrbitRow P i))
    (massCap : ∀ i : Fin 3, lpNorm p (pairOrbitRow P i) ≤
      (503/600 : ℝ) * (Finset.univ.sum fun j => lpNorm p (pairOrbitRow P j)))
    (region : ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 false false).Contains (pairOrbitRow P) localReplay446_model.core.orders localReplay446_model.core.signs) : False := by
  have hA : (localReplay446_model.core.parameters.A:ℝ)<3 := by
    change (((2525301/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<localReplay446_model.core.parameters.k := by
    change (1:ℝ)<(((27331/25000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<localReplay446_model.core.parameters.d := by
    change (0:ℝ)<(((693361/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay446_model.core.parameters.firstTail:ℝ)=(251984209979/200000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)=(251984209979/200000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay446_model.core.parameters.firstTail:ℝ)+(localReplay446_model.core.parameters.secondTail:ℝ)=(576899828123/400000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)+(((14586281633/80000000000:ℚ):ℚ):ℝ)=(576899828123/400000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (3 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(251984209979/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(3:ℚ)) ⟨251984209979, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(576899828123/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(3:ℚ)) ⟨576899828123, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay446_model.core.signs i (localReplay446_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply localReplay446_numeric300Collision48ScopedP3D1To31D10FloorShortPairMassPairDeficitRow63D1000DirectSupportTbfeGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  constructor
  · constructor
    · constructor
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
        · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-503/600:ℚ),(-503/600:ℚ),(97/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-503/600:ℚ),(-503/600:ℚ),(97/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=asRow (rowForm 2 - (fun j => ((503/600:ℚ) : ℚ)*sumRowForm j)) := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact (by simp only [rowOk,asRow_eval,asRow_bound,dot_sub,dot_mul_const,sumRowForm,dot_add,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (by simpa only [Fin.sum_univ_three] using massCap 2))
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
          · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-503/600:ℚ),(-503/600:ℚ),(97/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-503/600:ℚ),(-503/600:ℚ),(97/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=asRow (rowForm 2 - (fun j => ((503/600:ℚ) : ℚ)*sumRowForm j)) := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact (by simp only [rowOk,asRow_eval,asRow_bound,dot_sub,dot_mul_const,sumRowForm,dot_add,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (by simpa only [Fin.sum_univ_three] using massCap 2))
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
    · constructor
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 (pairFloor2 0)
        · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-503/600:ℚ),(-503/600:ℚ),(97/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-503/600:ℚ),(-503/600:ℚ),(97/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=asRow (rowForm 2 - (fun j => ((503/600:ℚ) : ℚ)*sumRowForm j)) := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact (by simp only [rowOk,asRow_eval,asRow_bound,dot_sub,dot_mul_const,sumRowForm,dot_add,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (by simpa only [Fin.sum_univ_three] using massCap 2))
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
  · constructor
    · intro region
      intro j
      let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
      change rowOk _
      fin_cases j
      · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
        have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
          congr 1
          funext i
          fin_cases i <;> decide +kernel
        rw [h]
        exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
    · constructor
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

open scoped BigOperators

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay447_supportWords : Array ℕ := #[616494162554101482892631801337244542543060931436955740352698163364319275661842235380834158974259774454264971683257055524640708663785510618021503564397396151443917709262929658197419665400179340445247438026929178030644811124504717652748270682675050794015333322589158516867917362415837739921012955774790845275847447195959592741854200475223950243120467941264149342711423558347807714086034670342911042846818946517817444,
  614389740955930266883452128508943164079348322741367071073422069976245403348940934487658023689577658638262689586975727667724816759413591836519117489052187184423021369235526451955783992175917317856495082444731160227663740439350506897395237068262432564079008338797759712207585474446866914974650322401577478946076377546417678102165326797517694716866165638062961104051519731706789970582499926451811163359115068046880188,
  690805446710846320822889752984016648222406079750844850508853792357300483202603583537763994625991713672434991611482991733470010085785024496604418346198618501790505002617051644625810395091893298648053022636518378394440548256778899429371144081542182466469078523837399784084461604885335562861725317303851531089491984348499536703509914084288637369497538626735526723891215667007561775584595916369578684049226751849012330,
  739996760263230492161795265586788172760385707375113238626579804474333426526110189114964839763852399774978097345783564257094810904718157545438784643446490948622693784994248656587909319285523768024728279204465586666416023471961630163509050587261240364319818210228729527616390869669006496466518130799278449156574680068012427239619625986214761497254923084528810390490858531885215258463507804208539386771638324913155847,
  422097829787942798613122064766381503579374546190759879058897125445736998747886518588358849562005751932010245005631399951181511015310658271108491028475606282929987401234011925393733575976568328570456015651534726115713265524023017399836848021536469653783483220067782662630512155263991826801588790019927068233698115792347613197368602278310603016277734563308589743602422811309543072780546282812742996655740152950221221,
  93114484624889300631416837416245478698827815715423668879875621079652061246776887521811270800722684865760085528834469779910148224489600858123397174717782488061709451334181944346893945353629466718163505587353153722028565985158137876481006651827484546306058162434778238687589837418494291229727417340316815807569294494836269981613869033880606173632710427063044606779]

private def localReplay447_model : ClippedChartReplay 64 94 22 0 where
  core := ⟨⟨(27331/25000:ℚ),(2525301/1000000:ℚ),(693361/1000000:ℚ),(51984209979/200000000000:ℚ),(14586281633/80000000000:ℚ)⟩,![![0,1,2],![0,1,2],![1,0,2]],![![true,true,true],![true,true,false],![true,false,false]],
    (fun j => decodeChartSupport supportGrid310SharedP31D10N64 (by decide) (31/21:ℚ) localReplay447_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8711550119403/10000000000000:ℚ),(844434497929/2500000000000:ℚ),(1017316715621/7500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5781194206019/10000000000000:ℚ),(5463659407171/7500000000000:ℚ),(1017316715621/7500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(718178295591/1000000000000:ℚ),(1058091317/1953125000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20020955763/250000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(7/8:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(6180101674739/10000000000000:ℚ),(5064751938451/7500000000000:ℚ),(1017316715621/7500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(7/8:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3764912803551/5000000000000:ℚ),(154792833587/312500000000:ℚ),(282364698057/1750000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(13/16:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3857906444151/5000000000000:ℚ),(147043363537/312500000000:ℚ),(242245572411/1625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2050406932893/2500000000000:ℚ),(2198791383689/5000000000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(13/16:ℚ),(7/8:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5916325140767/10000000000000:ℚ),(5622615199497/8125000000000:ℚ),(242245572411/1625000000000:ℚ)⟩⟩,⟨⟨(13/16:ℚ),(7/8:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3656420222851/5000000000000:ℚ),(162542303637/312500000000:ℚ),(282364698057/1750000000000:ℚ)⟩⟩,⟨⟨(7/8:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3358863043827/5000000000000:ℚ),(183796387853/312500000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(7/8:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5249317581059/10000000000000:ℚ),(6614707366479/8750000000000:ℚ),(282364698057/1750000000000:ℚ)⟩⟩,⟨⟨(7/8:ℚ),(15/16:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3452977544923/5000000000000:ℚ),(177073923489/312500000000:ℚ),(288928942579/5000000000000:ℚ)⟩⟩,⟨⟨(7/8:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3358863043827/5000000000000:ℚ),(183796387853/312500000000:ℚ),(288928942579/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2599210498949/10000000000000:ℚ),(128598727171/2500000000000:ℚ)⟩⟩,⟨⟨(7/8:ℚ),(15/16:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(41179963422009/70000000000000:ℚ),(338185664101/625000000000:ℚ),(41986401277/136718750000:ℚ)⟩⟩,⟨⟨(7/8:ℚ),(15/16:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3452977544923/5000000000000:ℚ),(177073923489/312500000000:ℚ),(808265800283/4687500000000:ℚ)⟩⟩,⟨⟨(7/8:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(5662687698109/10000000000000:ℚ),(28138162527/50000000000:ℚ),(1566087749783/5000000000000:ℚ)⟩⟩,⟨⟨(15/16:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3251303614003/5000000000000:ℚ),(190518852217/312500000000:ℚ),(136483379851/2500000000000:ℚ)⟩⟩,⟨⟨(15/16:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(217841032733/400000000000:ℚ),(182634199537/312500000000:ℚ),(1566087749783/5000000000000:ℚ)⟩⟩,⟨⟨(15/16:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3251303614003/5000000000000:ℚ),(190518852217/312500000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7121851197247/10000000000000:ℚ),(2084234503131/5000000000000:ℚ),(1566087749783/5000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(6699218750001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(6699218750001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5363769531251/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(5363769531251/10000000000000:ℚ),(5363769531251/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(5363769531251/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5363769531251/10000000000000:ℚ),(5363769531251/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(6699218750001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(5363769531251/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5363769531251/10000000000000:ℚ),(5363769531251/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(6699218750001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(6699218750001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(6699218750001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8239746093751/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(8239746093751/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(6699218750001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(8239746093751/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(6699218750001/10000000000000:ℚ)⟩,⟨(8239746093751/10000000000000:ℚ),(8239746093751/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8239746093751/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(6699218750001/10000000000000:ℚ)⟩,⟨(8239746093751/10000000000000:ℚ),(8239746093751/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(6699218750001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(6699218750001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(8239746093751/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(8239746093751/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(8239746093751/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(8239746093751/10000000000000:ℚ),(8239746093751/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(8239746093751/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8239746093751/10000000000000:ℚ),(8239746093751/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def localReplay447_tree : ScopedClippedTree 94 22 :=
  .split 0 false
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-503/600:ℚ),(-503/600:ℚ),(97/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 3074200719636925121858018008600268378096240111170692102270360417235123730545051489557252068519141199812534351103564621739893290190349107382011102643663792424525944921361206907098718754583502831596216206753207287154730426444275708458346945212805376 (-2700365048102874996264767919/762650500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-503/600:ℚ),(-503/600:ℚ),(97/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 2606141816791679506488409945386904450612508726757580576399937494263726519194344681419352445628321768355504646800749224977423049142271314439256063899592003917642083620400592371794653621114264714490582725697243040189463349975409400932028591276306562 (-33905080904517201483265157/9533131250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2242627274044614505272096152194677150655821133626340021004337458525289425802846380026821096221649306087284796672162274632818938100998555576890490959553146293627587679873233733597291466690086444079342897087653884110638309821309064835281201879232642 (-1777650403436895366649/500000000000000000000:ℚ) true))))
  (.split 1 false
  (.split 0 false
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-503/600:ℚ),(-503/600:ℚ),(97/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2241770798847028654250172866855064091337637276899931227409943011596310130721215607998034604617710614103516412992069246786709945799058663864578992113582356991617231170621810583594915772669263885639839870335071637205665913776923431529882090570076420 (-385603218951736896737/109375000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-503/600:ℚ),(-503/600:ℚ),(97/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 1777591195726630617810370482772885677822572880041369159180202490553164368152376766554577445861385688169098478595388449959446558924104125226690031510069088634025013805126258872935444400627925652872744518437120972249369246519333260994111511460708613 (-622885849885317539463/175000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-503/600:ℚ),(-503/600:ℚ),(97/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 2144986496826699494682251041744940896333654002429811425402389918241445006897271753684418089279323691524845621987078255700592599353123513304814619549313287370778992536633909858172376734233601602056066369701868941008568786389933867606903892959166725 (-18957191933252264960420623437/5338553500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1652316708070704112799620244272652719300117907456256333541149565199898046246668087642416619506977622421081204644160031690493826246165614447145447445599327820635987273208772060979354339609080877094524473848655090891126841638478469151643417116045441 (-4739974360550500625811945477/1334638375000000000000000000:ℚ) true)))))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-503/600:ℚ),(-503/600:ℚ),(97/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 2736304427871671367618856476948002489761649812500531293216859088608089874715157691379977144010895646105803363338533625806539391518744017599910133857161513031461792636607449500294603946139297554404338434988064459787283363335877206969901143025397888 (-66303850497136333270713909/19066262500000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-503/600:ℚ),(-503/600:ℚ),(97/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 2493931141521676462486043683509737820767015757200702851745126037858588415549767458014416284607520581222657776307925262342514701848541534687988114534291332223355435339146065643575304133896765712530636691802748993418145317930141543808454719049744651 (-4736851655400928302874550051/1334638375000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1957380113519359622585325795903770138646203316752304030167956962552209754937366861677396553679925678337856189846638231440019248879835508734070742336877939148557540161303295763572811226066558189191681541425839168715851695658254950172557632625500427 (-9491251043378339959196187129/2669276750000000000000000000:ℚ) true)))))
  (.split 0 false
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-503/600:ℚ),(-503/600:ℚ),(97/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 3011790813426032741518582887257066501302520773262714594009288195151613853823937120720751864411415236473931869345896107561985557467961389138602973947820088262210611615704940365483316508733968215667720926251481317887498929741799708124631320623022341 (-18518811047225825447557956633/5338553500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-503/600:ℚ),(-503/600:ℚ),(97/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2284621803816538976734688374875362618555839919659475377255812965092219095209798408577545950163245707237534665259429454905577997555119694852908323363618047429244263029882472458598551213067083396666024292531407693988234383328211353164964219951001730 (-498313218133868579573/140000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 false
  (.split 1 true
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-503/600:ℚ),(-503/600:ℚ),(97/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 1138164061487058161234289167163374944726459537713332173921387878562068315382165445164513313019089763740714482560304201095870587597429957632715674201780407076391357096167091015445870242570967667436953443632906151813927964068559401070003732424233228 (-33643997841425239034855207/9533131250000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2841054350352291230965807344445138574001634812693834689511866834093096468612683620400242409333858984807324093969339477282333336268949274799669623618675952955782202329371505967872066688192024853457069863455950494009464122795533469023926648011088001 (-5726408115942210327411/1750000000000000000000:ℚ) true)))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2846790145111136906635313223388655053294422473492153204912477105622077744481619116434174279045354876569988253856347205984455848042940715781573720420818312750954581262701373721241058920163056454064674169217868034511511153007633001368290766600519809 (-1639419734115237045903/500000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-503/600:ℚ),(-503/600:ℚ),(97/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 1280872333347062471575600489332088503786993056723445876590350869971612576925081016483515186049860877272774237676294168618611532801861527506599184889868790946392361267937888773971953583334699562316113914387162882631376573023580799937060415766962306 (-53795635680040814988196371/15253010000000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2846615422295450556417676905593513605245061800394232711970905336815076159606273133625574385961374807584513216934788713747288408736066476964627995690750680025868322098698408619558397430764210363754100686574082623481622884733296135767091796578431105 (-819659561809419141/250000000000000000:ℚ) true)))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2822928056383654089260544885933839054692517596304804648803582293585254465506770175865017165479005405338562053813659382834938509208484238024244349885670351285225640270369105419363681439911385670709666258087629424548919998037928352530760208664907905 (-812838982244135607/250000000000000000:ℚ) true))))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-503/600:ℚ),(-503/600:ℚ),(97/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 2360112999904309485973359409990507772840964490953805826542074328787753640283901298203226034723609953558247286135227812963368127122829324392412409582304115471390001246571515749122124157701188828055561159637309847889124620735210822602382221333360770 (-354889484342315379819/100000000000000000000:ℚ) true)))))

private theorem localReplay447_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay447_model.capPower j) (localReplay447_model.caps j) (3:ℚ) := by
  decide +kernel

private def localReplay447_directCaps : Array ℕ := #[313279894743626396293969, 623109730434293085204698, 58733254003397367390733, 60492775355070220043373, 338366773551646449136, 80619691152989229229, 14362278035330962908642, 530110073552761480430962, 57066687886982139374723, 15696200969722423732, 24255514769746040838625, 314047408559364560579, 500099227243048977223, 6383723553304643478, 592534808507705432785410, 417435823996656860740, 798124905629598110053064, 8015678216840150674477, 658720159620925314376654, 236201705256321783612284, 37602195089074631199, 95191912254678212826898, 541524103203307182356688, 65124673069754433651440, 81642057382393275209101, 31510125430293616107, 491853384165849143285, 32158669845072994069, 243371308955754949272206, 92317317018763758460973, 67854645621371812904235, 259020233156505584, 4312089256190416227, 729149141481505114148165, 588319331047696138387045, 68620206355280006758, 614186144647291915540, 56856225637443436820036, 102385963369510535469042, 655406329099443263603, 28019376017695807936, 372092956556543404887481, 21592431013075582, 162893295398809377229, 74787416494649567863448, 264296412134829872778, 104871839839392374958359, 83063933236059091317149, 137633570169676654522, 354098259913544182429, 503317183881327368020637, 96029219685830732911891, 491131506508782300393464, 56855648709527544091301, 55203001280890351359, 118018854510289372126287, 405651794206534915565, 592309159871535908181199, 46694355765406275201263, 16335843857771715516010, 12941461683021022069, 41240713515596860488098, 37873356400957045047, 172971667877812346480485, 187041255936050711796091, 108288689235122136469, 144681041774032692091, 421120493305267135547504, 142641807795801142242, 343469914108426269508, 898423132386711174374407, 559286140140197570810823, 277033293791427463040, 261050403490858298896077, 19202341530597810775625, 1042375216235616371850583, 294363164482217464145, 267553547052768735633156, 6078535914639612144, 324246371344314270376751, 383656645290129016738, 218288309910076262222, 301449582311274103247353, 509969792598299652906576, 432754533938873906372216, 284695041454499667558149, 690908194858211388901068, 29479734486863450147, 234021563884136462745606, 773644183852103232828896, 648936819182622636444, 82765866815254438810, 1643620458228388211980, 53821610073163923586163]

private def localReplay447_directCoeff (j : Fin 94) (i : Fin 3) : ℤ :=
  let code := localReplay447_supportWords[j.val/16]! >>> (86*(j.val%16))
  (((code >>> (2+28*i.val)) % (2^28)):ℤ)-100000000

private def localReplay447_directUpper (j : Fin 94) (i : Fin 3) : ℕ :=
  (localReplay447_directCaps[j.val]! >>> (27*i.val)) % (2^27)

private abbrev localReplay447_directValid (j : Fin 94) : Prop :=
  (∀ i : Fin 3, (localReplay447_directCoeff j i).natAbs≤100000000 ∧
    (localReplay447_directCoeff j i).natAbs^31≤(100000000:ℕ)^10*(localReplay447_directUpper j i)^21) ∧
  localReplay447_directUpper j 0 + localReplay447_directUpper j 1 + localReplay447_directUpper j 2≤100000000

private def localReplay447_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤94) (j : Fin n) :
    Fin 94 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay447_supportThrough32 : ∀ j : Fin 32,localReplay447_directValid (localReplay447_supportIndex 0 (by decide) j) := by
  decide +kernel

private theorem localReplay447_supportThrough64 : ∀ j : Fin 32,localReplay447_directValid (localReplay447_supportIndex 32 (by decide) j) := by
  decide +kernel

private theorem localReplay447_supportThrough94 : ∀ j : Fin 30,localReplay447_directValid (localReplay447_supportIndex 64 (by decide) j) := by
  decide +kernel

private theorem localReplay447_support_checked : ∀ j,localReplay447_directValid j := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : localReplay447_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := localReplay447_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h64 : j.val<64
  · let offset : Fin 32 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay447_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay447_supportThrough64 offset
    rwa [atIndex] at valid
  by_cases h94 : j.val<94
  · let offset : Fin 30 := ⟨j.val-64,by omega⟩
    have atIndex : localReplay447_supportIndex 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := localReplay447_supportThrough94 offset
    rwa [atIndex] at valid
  omega

private def localReplay447_packedTree0 : ScopedClippedTree 94 22 :=
  .split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-503/600:ℚ),(-503/600:ℚ),(97/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 3074200719636925121858018008600268378096240111170692102270360417235123730545051489557252068519141199812534351103564621739893290190349107382011102643663792424525944921361206907098718754583502831596216206753207287154730426444275708458346945212805376 (-2700365048102874996264767919/762650500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-503/600:ℚ),(-503/600:ℚ),(97/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 2606141816791679506488409945386904450612508726757580576399937494263726519194344681419352445628321768355504646800749224977423049142271314439256063899592003917642083620400592371794653621114264714490582725697243040189463349975409400932028591276306562 (-33905080904517201483265157/9533131250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2242627274044614505272096152194677150655821133626340021004337458525289425802846380026821096221649306087284796672162274632818938100998555576890490959553146293627587679873233733597291466690086444079342897087653884110638309821309064835281201879232642 (-1777650403436895366649/500000000000000000000:ℚ) true)))

private theorem localReplay447_packedTree0OK : localReplay447_packedTree0.check localReplay447_model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 false true).bisect 0 false false)=true := by
  decide +kernel

private def localReplay447_packedTree1 : ScopedClippedTree 94 22 :=
  .split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-503/600:ℚ),(-503/600:ℚ),(97/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2241770798847028654250172866855064091337637276899931227409943011596310130721215607998034604617710614103516412992069246786709945799058663864578992113582356991617231170621810583594915772669263885639839870335071637205665913776923431529882090570076420 (-385603218951736896737/109375000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-503/600:ℚ),(-503/600:ℚ),(97/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 1777591195726630617810370482772885677822572880041369159180202490553164368152376766554577445861385688169098478595388449959446558924104125226690031510069088634025013805126258872935444400627925652872744518437120972249369246519333260994111511460708613 (-622885849885317539463/175000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-503/600:ℚ),(-503/600:ℚ),(97/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 2144986496826699494682251041744940896333654002429811425402389918241445006897271753684418089279323691524845621987078255700592599353123513304814619549313287370778992536633909858172376734233601602056066369701868941008568786389933867606903892959166725 (-18957191933252264960420623437/5338553500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1652316708070704112799620244272652719300117907456256333541149565199898046246668087642416619506977622421081204644160031690493826246165614447145447445599327820635987273208772060979354339609080877094524473848655090891126841638478469151643417116045441 (-4739974360550500625811945477/1334638375000000000000000000:ℚ) true))))

private theorem localReplay447_packedTree1OK : localReplay447_packedTree1.check localReplay447_model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 false true).bisect 0 false true).bisect 1 false false).bisect 0 false false)=true := by
  decide +kernel

private def localReplay447_packedTree2 : ScopedClippedTree 94 22 :=
  .split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-503/600:ℚ),(-503/600:ℚ),(97/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 2736304427871671367618856476948002489761649812500531293216859088608089874715157691379977144010895646105803363338533625806539391518744017599910133857161513031461792636607449500294603946139297554404338434988064459787283363335877206969901143025397888 (-66303850497136333270713909/19066262500000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-503/600:ℚ),(-503/600:ℚ),(97/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 2493931141521676462486043683509737820767015757200702851745126037858588415549767458014416284607520581222657776307925262342514701848541534687988114534291332223355435339146065643575304133896765712530636691802748993418145317930141543808454719049744651 (-4736851655400928302874550051/1334638375000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1957380113519359622585325795903770138646203316752304030167956962552209754937366861677396553679925678337856189846638231440019248879835508734070742336877939148557540161303295763572811226066558189191681541425839168715851695658254950172557632625500427 (-9491251043378339959196187129/2669276750000000000000000000:ℚ) true)))

private theorem localReplay447_packedTree2OK : localReplay447_packedTree2.check localReplay447_model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 false true).bisect 0 false true).bisect 1 false false).bisect 0 false true)=true := by
  decide +kernel

private def localReplay447_packedTree3 : ScopedClippedTree 94 22 :=
  .split 0 false localReplay447_packedTree1 localReplay447_packedTree2

private theorem localReplay447_packedTree3OK : localReplay447_packedTree3.check localReplay447_model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 false true).bisect 0 false true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay447_packedTree1OK,localReplay447_packedTree2OK⟩

private def localReplay447_packedTree4 : ScopedClippedTree 94 22 :=
  .split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-503/600:ℚ),(-503/600:ℚ),(97/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 3011790813426032741518582887257066501302520773262714594009288195151613853823937120720751864411415236473931869345896107561985557467961389138602973947820088262210611615704940365483316508733968215667720926251481317887498929741799708124631320623022341 (-18518811047225825447557956633/5338553500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-503/600:ℚ),(-503/600:ℚ),(97/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2284621803816538976734688374875362618555839919659475377255812965092219095209798408577545950163245707237534665259429454905577997555119694852908323363618047429244263029882472458598551213067083396666024292531407693988234383328211353164964219951001730 (-498313218133868579573/140000000000000000000:ℚ) true))

private theorem localReplay447_packedTree4OK : localReplay447_packedTree4.check localReplay447_model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 false true).bisect 0 false true).bisect 1 false true).bisect 0 false false)=true := by
  decide +kernel

private def localReplay447_packedTree5 : ScopedClippedTree 94 22 :=
  .split 1 true
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-503/600:ℚ),(-503/600:ℚ),(97/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 1138164061487058161234289167163374944726459537713332173921387878562068315382165445164513313019089763740714482560304201095870587597429957632715674201780407076391357096167091015445870242570967667436953443632906151813927964068559401070003732424233228 (-33643997841425239034855207/9533131250000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2841054350352291230965807344445138574001634812693834689511866834093096468612683620400242409333858984807324093969339477282333336268949274799669623618675952955782202329371505967872066688192024853457069863455950494009464122795533469023926648011088001 (-5726408115942210327411/1750000000000000000000:ℚ) true)))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2846790145111136906635313223388655053294422473492153204912477105622077744481619116434174279045354876569988253856347205984455848042940715781573720420818312750954581262701373721241058920163056454064674169217868034511511153007633001368290766600519809 (-1639419734115237045903/500000000000000000000:ℚ) true))

private theorem localReplay447_packedTree5OK : localReplay447_packedTree5.check localReplay447_model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 false true).bisect 0 false true).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 0 false false)=true := by
  decide +kernel

private def localReplay447_packedTree6 : ScopedClippedTree 94 22 :=
  .split 1 true
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-503/600:ℚ),(-503/600:ℚ),(97/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 1280872333347062471575600489332088503786993056723445876590350869971612576925081016483515186049860877272774237676294168618611532801861527506599184889868790946392361267937888773971953583334699562316113914387162882631376573023580799937060415766962306 (-53795635680040814988196371/15253010000000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2846615422295450556417676905593513605245061800394232711970905336815076159606273133625574385961374807584513216934788713747288408736066476964627995690750680025868322098698408619558397430764210363754100686574082623481622884733296135767091796578431105 (-819659561809419141/250000000000000000:ℚ) true)))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2822928056383654089260544885933839054692517596304804648803582293585254465506770175865017165479005405338562053813659382834938509208484238024244349885670351285225640270369105419363681439911385670709666258087629424548919998037928352530760208664907905 (-812838982244135607/250000000000000000:ℚ) true))

private theorem localReplay447_packedTree6OK : localReplay447_packedTree6.check localReplay447_model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 false true).bisect 0 false true).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 0 false true)=true := by
  decide +kernel

private def localReplay447_packedTree7 : ScopedClippedTree 94 22 :=
  .split 0 false localReplay447_packedTree5 localReplay447_packedTree6

private theorem localReplay447_packedTree7OK : localReplay447_packedTree7.check localReplay447_model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 false true).bisect 0 false true).bisect 1 false true).bisect 0 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay447_packedTree5OK,localReplay447_packedTree6OK⟩

private def localReplay447_packedTree8 : ScopedClippedTree 94 22 :=
  .leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-503/600:ℚ),(-503/600:ℚ),(97/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 2360112999904309485973359409990507772840964490953805826542074328787753640283901298203226034723609953558247286135227812963368127122829324392412409582304115471390001246571515749122124157701188828055561159637309847889124620735210822602382221333360770 (-354889484342315379819/100000000000000000000:ℚ) true)

private theorem localReplay447_packedTree8OK : localReplay447_packedTree8.check localReplay447_model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 false true).bisect 0 false true).bisect 1 false true).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def localReplay447_packedTree9 : ScopedClippedTree 94 22 :=
  .split 2 true localReplay447_packedTree7 localReplay447_packedTree8

private theorem localReplay447_packedTree9OK : localReplay447_packedTree9.check localReplay447_model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 false true).bisect 0 false true).bisect 1 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay447_packedTree7OK,localReplay447_packedTree8OK⟩

private def localReplay447_packedTree10 : ScopedClippedTree 94 22 :=
  .split 0 false localReplay447_packedTree4 localReplay447_packedTree9

private theorem localReplay447_packedTree10OK : localReplay447_packedTree10.check localReplay447_model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 false true).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay447_packedTree4OK,localReplay447_packedTree9OK⟩

private def localReplay447_packedTree11 : ScopedClippedTree 94 22 :=
  .split 1 false localReplay447_packedTree3 localReplay447_packedTree10

private theorem localReplay447_packedTree11OK : localReplay447_packedTree11.check localReplay447_model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay447_packedTree3OK,localReplay447_packedTree10OK⟩

private def localReplay447_packedTree12 : ScopedClippedTree 94 22 :=
  .split 0 false localReplay447_packedTree0 localReplay447_packedTree11

private theorem localReplay447_packedTree12OK : localReplay447_packedTree12.check localReplay447_model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay447_packedTree0OK,localReplay447_packedTree11OK⟩

private theorem localReplay447_tree_checked : localReplay447_tree.check localReplay447_model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 false true)=true := by
  rw [show localReplay447_tree=localReplay447_packedTree12 from rfl]
  exact localReplay447_packedTree12OK

private theorem localReplay447_scoped_sound_of_rows {n ns nc : ℕ} {M : ClippedChartReplay n ns nc 0}
    {p : ℝ} {a : ℚ} {X : Matrix3} (base : ClippedRowsHold M p a X) {R : RatioRanges}
    (hR : R.Contains X M.core.orders M.core.signs) (localReplay447_tree : ScopedClippedTree ns nc)
    (banks : localReplay447_tree.BanksSound M p X R) (checking : localReplay447_tree.check M R=true) : False := by
  induction localReplay447_tree generalizing R with
  | split i s l r left right =>
    have both := Bool.and_eq_true_iff.mp checking
    rcases R.covers_bisection hR i s with first | second
    · exact left first banks.1 both.1
    · exact right second banks.2 both.2
  | order i => exact ClippedChartTree.sound_of_rows base hR (.order i) checking
  | leaf rows c =>
    have localFacts : ClippedRowsHold (M.withBank rows) p a X :=
      ⟨base.chart,base.pLower,base.aLeP,base.caps,base.mainPos,banks hR,base.extra,base.support⟩
    have checked : (ClippedChartTree.leaf c).checkList (M.withBank rows) R=true := checking
    exact ClippedChartTree.sound_of_rows localFacts hR (.leaf c)
      (ClippedChartTree.check_of_checkList (.leaf c) checked)

private theorem localReplay447_numeric300Collision48ScopedP3D1To31D10FloorShortPairMassPairDeficitRow63D1000DirectSupportTbffGrouped4Support16 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay447_model.core.parameters p X localReplay447_model.core.orders localReplay447_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay447_model.core.signs i (localReplay447_model.core.orders i 0))
    (bank : localReplay447_tree.BanksSound localReplay447_model p X ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 false true))
    (ranges : ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 false true).Contains X localReplay447_model.core.orders localReplay447_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(3 : ℝ) by norm_num).trans_le hL
  have hCore : ClippedRowsHold localReplay447_model p (3:ℚ) X := by
    refine ⟨chart,by norm_num,(by simpa using hL),localReplay447_cap_checked,mainPos,fun j => Fin.elim0 j,?_,?_⟩
    · simp only [localReplay447_model,asRow,Row.eval]
      simp
    · intro j
      apply lpSupportRow_of_norm_support
      intro x
      have h := localReplay447_support_checked j
      have power (i : Fin 3) :
          (localReplay447_directCoeff j i).natAbs^31 * (100000000:ℕ)^21 ≤
            (localReplay447_directUpper j i)^21 * (100000000:ℕ)^31 := by
        have H := Nat.mul_le_mul_right ((100000000:ℕ)^21) (h.1 i).2
        convert H using 1
        rw [show (31:ℕ)=10+21 from rfl,pow_add]
        ac_rfl
      have bound := integer_support_interval (b := (31/10:ℝ)) (m := 31) (n := 21) (D := 100000000)
        (by norm_num) (by norm_num) pPositive (by norm_num) hU (by norm_num)
        (localReplay447_directCoeff j) (localReplay447_directUpper j) (fun i => (h.1 i).1) power h.2 x
      change (∑ i : Fin 3, (((localReplay447_directCoeff j i : ℚ)/100000000 : ℚ) : ℝ)*x i) ≤ lpNorm p x
      norm_num only [Nat.cast_ofNat] at bound
      simpa only [Rat.cast_div,Rat.cast_intCast,Rat.cast_ofNat] using bound
  exact localReplay447_scoped_sound_of_rows hCore ranges localReplay447_tree bank localReplay447_tree_checked

theorem exclude300Collision48ScopedP3D1To31D10FloorShortPairMassPairDeficitRow63D1000DirectSupportTbffGrouped4Support16 {p : ℝ} (P : PairSignMatrix) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ))
    (ordered : OrderedChart p (localReplay447_model.core.parameters.k:ℝ) (localReplay447_model.core.parameters.A:ℝ)
      (localReplay447_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay447_model.core.orders localReplay447_model.core.signs)
    (floor : ∀ i : Fin 3,(63/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (pairFloor0 : ∀ i : Fin 3,
      (((45561923/305060200:ℚ) : ℚ) : ℝ) * (Finset.univ.sum fun k => lpNorm p (pairOrbitRow P k)) -
      (((46699/15253010:ℚ) : ℚ) : ℝ) * lpNorm p (total (pairOrbitRow P)) -
      (((1/10:ℚ) : ℚ) : ℝ) * lpNorm p (pair (pairOrbitRow P) i) ≤ lpNorm p (pairOrbitRow P i))
    (pairFloor1 : ∀ i : Fin 3,
      (((948928811/7626505000:ℚ) : ℚ) : ℝ) * (Finset.univ.sum fun k => lpNorm p (pairOrbitRow P k)) -
      (((-1016801/7626505:ℚ) : ℚ) : ℝ) * lpNorm p (total (pairOrbitRow P)) -
      (((1/5:ℚ) : ℚ) : ℝ) * lpNorm p (pair (pairOrbitRow P) i) ≤ lpNorm p (pairOrbitRow P i))
    (pairFloor2 : ∀ i : Fin 3,
      (((759309547/7626505000:ℚ) : ℚ) : ℝ) * (Finset.univ.sum fun k => lpNorm p (pairOrbitRow P k)) -
      (((-4110903/15253010:ℚ) : ℚ) : ℝ) * lpNorm p (total (pairOrbitRow P)) -
      (((3/10:ℚ) : ℚ) : ℝ) * lpNorm p (pair (pairOrbitRow P) i) ≤ lpNorm p (pairOrbitRow P i))
    (massCap : ∀ i : Fin 3, lpNorm p (pairOrbitRow P i) ≤
      (503/600 : ℝ) * (Finset.univ.sum fun j => lpNorm p (pairOrbitRow P j)))
    (region : ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 false true).Contains (pairOrbitRow P) localReplay447_model.core.orders localReplay447_model.core.signs) : False := by
  have hA : (localReplay447_model.core.parameters.A:ℝ)<3 := by
    change (((2525301/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<localReplay447_model.core.parameters.k := by
    change (1:ℝ)<(((27331/25000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<localReplay447_model.core.parameters.d := by
    change (0:ℝ)<(((693361/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay447_model.core.parameters.firstTail:ℝ)=(251984209979/200000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)=(251984209979/200000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay447_model.core.parameters.firstTail:ℝ)+(localReplay447_model.core.parameters.secondTail:ℝ)=(576899828123/400000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)+(((14586281633/80000000000:ℚ):ℚ):ℝ)=(576899828123/400000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (3 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(251984209979/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(3:ℚ)) ⟨251984209979, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(576899828123/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(3:ℚ)) ⟨576899828123, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay447_model.core.signs i (localReplay447_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply localReplay447_numeric300Collision48ScopedP3D1To31D10FloorShortPairMassPairDeficitRow63D1000DirectSupportTbffGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  constructor
  · constructor
    · intro region
      intro j
      let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
      change rowOk _
      fin_cases j
      · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
        have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 := by
          congr 1
          funext i
          fin_cases i <;> decide +kernel
        rw [h]
        exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 (pairFloor2 0)
      · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-503/600:ℚ),(-503/600:ℚ),(97/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
        have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-503/600:ℚ),(-503/600:ℚ),(97/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=asRow (rowForm 2 - (fun j => ((503/600:ℚ) : ℚ)*sumRowForm j)) := by
          congr 1
          funext i
          fin_cases i <;> decide +kernel
        rw [h]
        exact (by simp only [rowOk,asRow_eval,asRow_bound,dot_sub,dot_mul_const,sumRowForm,dot_add,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (by simpa only [Fin.sum_univ_three] using massCap 2))
    · constructor
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 (pairFloor2 0)
        · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-503/600:ℚ),(-503/600:ℚ),(97/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-503/600:ℚ),(-503/600:ℚ),(97/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=asRow (rowForm 2 - (fun j => ((503/600:ℚ) : ℚ)*sumRowForm j)) := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact (by simp only [rowOk,asRow_eval,asRow_bound,dot_sub,dot_mul_const,sumRowForm,dot_add,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (by simpa only [Fin.sum_univ_three] using massCap 2))
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 (pairFloor2 0)
  · constructor
    · constructor
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-503/600:ℚ),(-503/600:ℚ),(97/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-503/600:ℚ),(-503/600:ℚ),(97/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=asRow (rowForm 2 - (fun j => ((503/600:ℚ) : ℚ)*sumRowForm j)) := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact (by simp only [rowOk,asRow_eval,asRow_bound,dot_sub,dot_mul_const,sumRowForm,dot_add,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (by simpa only [Fin.sum_univ_three] using massCap 2))
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
            · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-503/600:ℚ),(-503/600:ℚ),(97/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-503/600:ℚ),(-503/600:ℚ),(97/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=asRow (rowForm 2 - (fun j => ((503/600:ℚ) : ℚ)*sumRowForm j)) := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact (by simp only [rowOk,asRow_eval,asRow_bound,dot_sub,dot_mul_const,sumRowForm,dot_add,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (by simpa only [Fin.sum_univ_three] using massCap 2))
          · constructor
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
              · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-503/600:ℚ),(-503/600:ℚ),(97/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-503/600:ℚ),(-503/600:ℚ),(97/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=asRow (rowForm 2 - (fun j => ((503/600:ℚ) : ℚ)*sumRowForm j)) := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact (by simp only [rowOk,asRow_eval,asRow_bound,dot_sub,dot_mul_const,sumRowForm,dot_add,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (by simpa only [Fin.sum_univ_three] using massCap 2))
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
          · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-503/600:ℚ),(-503/600:ℚ),(97/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-503/600:ℚ),(-503/600:ℚ),(97/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=asRow (rowForm 2 - (fun j => ((503/600:ℚ) : ℚ)*sumRowForm j)) := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact (by simp only [rowOk,asRow_eval,asRow_bound,dot_sub,dot_mul_const,sumRowForm,dot_add,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (by simpa only [Fin.sum_univ_three] using massCap 2))
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
            · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-503/600:ℚ),(-503/600:ℚ),(97/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-503/600:ℚ),(-503/600:ℚ),(97/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=asRow (rowForm 2 - (fun j => ((503/600:ℚ) : ℚ)*sumRowForm j)) := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact (by simp only [rowOk,asRow_eval,asRow_bound,dot_sub,dot_mul_const,sumRowForm,dot_add,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (by simpa only [Fin.sum_univ_three] using massCap 2))
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
    · constructor
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 (pairFloor2 0)
          · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-503/600:ℚ),(-503/600:ℚ),(97/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-503/600:ℚ),(-503/600:ℚ),(97/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=asRow (rowForm 2 - (fun j => ((503/600:ℚ) : ℚ)*sumRowForm j)) := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact (by simp only [rowOk,asRow_eval,asRow_bound,dot_sub,dot_mul_const,sumRowForm,dot_add,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (by simpa only [Fin.sum_univ_three] using massCap 2))
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-503/600:ℚ),(-503/600:ℚ),(97/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-503/600:ℚ),(-503/600:ℚ),(97/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=asRow (rowForm 2 - (fun j => ((503/600:ℚ) : ℚ)*sumRowForm j)) := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact (by simp only [rowOk,asRow_eval,asRow_bound,dot_sub,dot_mul_const,sumRowForm,dot_add,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (by simpa only [Fin.sum_univ_three] using massCap 2))
      · constructor
        · constructor
          · constructor
            · constructor
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 (pairFloor2 0)
                · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-503/600:ℚ),(-503/600:ℚ),(97/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-503/600:ℚ),(-503/600:ℚ),(97/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=asRow (rowForm 2 - (fun j => ((503/600:ℚ) : ℚ)*sumRowForm j)) := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact (by simp only [rowOk,asRow_eval,asRow_bound,dot_sub,dot_mul_const,sumRowForm,dot_add,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (by simpa only [Fin.sum_univ_three] using massCap 2))
              · exact fun _ j => Fin.elim0 j
            · exact fun _ j => Fin.elim0 j
          · constructor
            · constructor
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
                · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-503/600:ℚ),(-503/600:ℚ),(97/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-503/600:ℚ),(-503/600:ℚ),(97/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=asRow (rowForm 2 - (fun j => ((503/600:ℚ) : ℚ)*sumRowForm j)) := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact (by simp only [rowOk,asRow_eval,asRow_bound,dot_sub,dot_mul_const,sumRowForm,dot_add,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (by simpa only [Fin.sum_univ_three] using massCap 2))
              · exact fun _ j => Fin.elim0 j
            · exact fun _ j => Fin.elim0 j
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
          · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-503/600:ℚ),(-503/600:ℚ),(97/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-503/600:ℚ),(-503/600:ℚ),(97/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=asRow (rowForm 2 - (fun j => ((503/600:ℚ) : ℚ)*sumRowForm j)) := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact (by simp only [rowOk,asRow_eval,asRow_bound,dot_sub,dot_mul_const,sumRowForm,dot_add,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (by simpa only [Fin.sum_univ_three] using massCap 2))

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000

theorem exclude300Collision48ScopedP3D1To31D10FloorShortPairMassPairDeficitRow63D1000DirectSupportCover {p : ℝ} (P : PairSignMatrix) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ))
    (ordered : OrderedChart p (((27331/25000:ℚ):ℚ):ℝ) (((2525301/1000000:ℚ):ℚ):ℝ)
      (((693361/1000000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,true,false],![true,false,false]])
    (floor : ∀ i : Fin 3,(63/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (pairFloor0 : ∀ i : Fin 3,
      (((45561923/305060200:ℚ) : ℚ) : ℝ) * (Finset.univ.sum fun k => lpNorm p (pairOrbitRow P k)) -
      (((46699/15253010:ℚ) : ℚ) : ℝ) * lpNorm p (total (pairOrbitRow P)) -
      (((1/10:ℚ) : ℚ) : ℝ) * lpNorm p (pair (pairOrbitRow P) i) ≤ lpNorm p (pairOrbitRow P i))
    (pairFloor1 : ∀ i : Fin 3,
      (((948928811/7626505000:ℚ) : ℚ) : ℝ) * (Finset.univ.sum fun k => lpNorm p (pairOrbitRow P k)) -
      (((-1016801/7626505:ℚ) : ℚ) : ℝ) * lpNorm p (total (pairOrbitRow P)) -
      (((1/5:ℚ) : ℚ) : ℝ) * lpNorm p (pair (pairOrbitRow P) i) ≤ lpNorm p (pairOrbitRow P i))
    (pairFloor2 : ∀ i : Fin 3,
      (((759309547/7626505000:ℚ) : ℚ) : ℝ) * (Finset.univ.sum fun k => lpNorm p (pairOrbitRow P k)) -
      (((-4110903/15253010:ℚ) : ℚ) : ℝ) * lpNorm p (total (pairOrbitRow P)) -
      (((3/10:ℚ) : ℚ) : ℝ) * lpNorm p (pair (pairOrbitRow P) i) ≤ lpNorm p (pairOrbitRow P i))
    (massCap : ∀ i : Fin 3, lpNorm p (pairOrbitRow P i) ≤
      (503/600 : ℝ) * (Finset.univ.sum fun j => lpNorm p (pairOrbitRow P j)))
    (region : (tailRatioRanges (1:ℚ)).Contains (pairOrbitRow P) ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,true,false],![true,false,false]]) : False := by
  rcases (tailRatioRanges (1:ℚ)).covers_bisection region 0 false with region | region
  · exact exclude300Collision48ScopedP3D1To31D10FloorShortPairMassPairDeficitRow63D1000DirectSupportTaGrouped4Support16 P hL hU ordered floor pairFloor0 pairFloor1 pairFloor2 massCap region
  · rcases ((tailRatioRanges (1:ℚ)).bisect 0 false true).covers_bisection region 1 false with region | region
    · exact exclude300Collision48ScopedP3D1To31D10FloorShortPairMassPairDeficitRow63D1000DirectSupportTbeGrouped4Support16 P hL hU ordered floor pairFloor0 pairFloor1 pairFloor2 massCap region
    · rcases (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).covers_bisection region 1 false with region | region
      · exact exclude300Collision48ScopedP3D1To31D10FloorShortPairMassPairDeficitRow63D1000DirectSupportTbfeGrouped4Support16 P hL hU ordered floor pairFloor0 pairFloor1 pairFloor2 massCap region
      · exact exclude300Collision48ScopedP3D1To31D10FloorShortPairMassPairDeficitRow63D1000DirectSupportTbffGrouped4Support16 P hL hU ordered floor pairFloor0 pairFloor1 pairFloor2 massCap region

end HlawkaSchatten.MiddlePrimal
end

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6
open scoped BigOperators

namespace HlawkaSchatten.MiddlePrimal.PortableBridgePair48

set_option autoImplicit false

def indices : Fin 1 → Fin 409 := ![48]

theorem exclude {p κ : ℝ} {P : PairSignMatrix} (i : Fin 1)
    (ha : (3 : ℝ) ≤ p) (hb : p ≤ (31/10 : ℝ))
    (state : GlobalPairFailure p (cyclicConstant p) κ P)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000 : ℝ) (pairOrbitRow P)
      (representativePattern (indices i)).1 (representativePattern (indices i)).2) : False := by
  have hp : 2 < p := by linarith only [ha]
  have scalar := affine_scalar_bandLower300Small3d1To31d10 p ha hb
  simp only [affineFrameK, affineScalarQ, zero_mul, sub_zero, add_zero] at scalar
  obtain ⟨hk, kBound, hq₀, hq₁, envelope, main⟩ := scalar
  have fixedLocal := orderedChart_for_certified_frame (d := (693361/1000000 : ℝ)) (by linarith only [hp])
    (hk.trans_le kBound.le).le kBound.le hq₀ hq₁ envelope (by norm_num) main ordered state.negative
  have floor (i : Fin 3) := stationaryLocalRowFloor_of_chart (r := (63/1000 : ℝ))
    hp hb hk kBound.le hq₀ hq₁ (by norm_num) (by norm_num) (by norm_num) state fixedLocal i
  have pairFloor0 (i : Fin 3) :
      (((45561923/305060200:ℚ) : ℚ) : ℝ) * (∑ k, lpNorm p (pairOrbitRow P k)) -
        (((46699/15253010:ℚ) : ℚ) : ℝ) * lpNorm p (total (pairOrbitRow P)) -
        (((1/10:ℚ) : ℚ) : ℝ) * lpNorm p (pair (pairOrbitRow P) i) ≤
        lpNorm p (pairOrbitRow P i) := by
    have exactBound := stationaryLocalPairDeficitFloor_of_chart
      (a := (45561923/305060200 : ℝ)) (d := (157200/1525301 : ℝ)) (c := (1/10 : ℝ))
      hp hb hk kBound.le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by
        intro w hw σ hs
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw hs
        rcases hw with rfl | rfl <;> rcases hs with rfl | rfl <;>
          norm_num [stationaryPairMargin, stationaryRowLoss]) state fixedLocal i
    norm_num [Rat.cast_div, Rat.cast_ofNat, Rat.cast_neg] at exactBound ⊢
    exact exactBound
  have pairFloor1 (i : Fin 3) :
      (((948928811/7626505000:ℚ) : ℚ) : ℝ) * (∑ k, lpNorm p (pairOrbitRow P k)) -
        (((-1016801/7626505:ℚ) : ℚ) : ℝ) * lpNorm p (total (pairOrbitRow P)) -
        (((1/5:ℚ) : ℚ) : ℝ) * lpNorm p (pair (pairOrbitRow P) i) ≤
        lpNorm p (pairOrbitRow P i) := by
    have exactBound := stationaryLocalPairDeficitFloor_of_chart
      (a := (948928811/7626505000 : ℝ)) (d := (101700/1525301 : ℝ)) (c := (1/5 : ℝ))
      hp hb hk kBound.le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by
        intro w hw σ hs
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw hs
        rcases hw with rfl | rfl <;> rcases hs with rfl | rfl <;>
          norm_num [stationaryPairMargin, stationaryRowLoss]) state fixedLocal i
    norm_num [Rat.cast_div, Rat.cast_ofNat, Rat.cast_neg] at exactBound ⊢
    exact exactBound
  have pairFloor2 (i : Fin 3) :
      (((759309547/7626505000:ℚ) : ℚ) : ℝ) * (∑ k, lpNorm p (pairOrbitRow P k)) -
        (((-4110903/15253010:ℚ) : ℚ) : ℝ) * lpNorm p (total (pairOrbitRow P)) -
        (((3/10:ℚ) : ℚ) : ℝ) * lpNorm p (pair (pairOrbitRow P) i) ≤
        lpNorm p (pairOrbitRow P i) := by
    have exactBound := stationaryLocalPairDeficitFloor_of_chart
      (a := (759309547/7626505000 : ℝ)) (d := (46500/1525301 : ℝ)) (c := (3/10 : ℝ))
      hp hb hk kBound.le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by
        intro w hw σ hs
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw hs
        rcases hw with rfl | rfl <;> rcases hs with rfl | rfl <;>
          norm_num [stationaryPairMargin, stationaryRowLoss]) state fixedLocal i
    norm_num [Rat.cast_div, Rat.cast_ofNat, Rat.cast_neg] at exactBound ⊢
    exact exactBound
  have massCap := fun j => row_cap_300_of_chart ha hb ordered state.negative j
  have fixed := fixedLocal
  rw [show (3 : ℝ) * (841767/1000000 : ℝ) = (2525301/1000000 : ℝ) by norm_num] at fixed
  have ranges := signed310TailRanges (ρ := 1) fixed (fun j =>
    by simpa only [Rat.cast_one, one_mul] using (fixed.ordered j).2.2)
  fin_cases i
  · change OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) (pairOrbitRow P)
      (representativePattern (48 : Fin 409)).1 (representativePattern (48 : Fin 409)).2 at fixed
    change (tailRatioRanges (1 : ℚ)).Contains (pairOrbitRow P) (representativePattern (48 : Fin 409)).1 (representativePattern (48 : Fin 409)).2 at ranges
    have pattern : representativePattern (48 : Fin 409) = (![![0,1,2],![0,1,2],![1,0,2]], ![![true,true,true],![true,true,false],![true,false,false]]) := by decide +kernel
    rw [pattern] at fixed ranges
    exact exclude300Collision48ScopedP3D1To31D10FloorShortPairMassPairDeficitRow63D1000DirectSupportCover P ha hb
      (by simpa only [Rat.cast_div, Rat.cast_ofNat] using fixed) floor pairFloor0 pairFloor1 pairFloor2 massCap ranges

end HlawkaSchatten.MiddlePrimal.PortableBridgePair48

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal

theorem solution (p : ℝ) (ha : 3 ≤ p) (hb : p ≤ 31/10) (j : Fin 1) :
    Lower300Adverse p ((![48] : Fin 1 → Fin 409) j) := by
  intro κ P _ state chart
  exact PortableBridgePair48.exclude j ha hb state chart

#print axioms solution
