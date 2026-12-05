-- Prove2me | solution 1 for Hlawka290.bridge_pair_68_219
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-05T02:18:43.369527+00:00
-- url     : https://prove2.me/submissions/fa0119a5-846f-4420-ac91-f3347e1589e6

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

private def localReplay444_supportWords : Array ℕ := #[554181669577520326033733657652761721498986392060435335158105177929155075763188879889297275226725034403003120001920497832216240885661272380340676813775126782967214412254891770759216048211687180786113166391731268613043709324341706169818031244587772659856867011576153034325210479255566181645557171711534099168056455699181630658333466887773049492541252749008378343677960843970756001367278476010011884057275333157311902,
  615354014713730828749000399753971477018062777762252018667485606407780537622369382215662213335937733139403113920438731953638373312109661977734512199198108583185173838474786603789093586846230097162467423686475025842380899662212953460212656666031807050876514778055673388938898691922188014660559406421818283963816759749705314517551052025165516385664417735501078665689657110880699062205951637055360629197766071460572471,
  583072719911732978942430405582537323814087164345466139445538642449754993165042067910577111183854439679256619657133508841974830050348711493411439366745921378458103598228116884946754593994294285437453205064114004537576071800287510449293545980389448993708260522325186512325182039822732677545452883206085845937068049210323380356955442642900116605468869179449385212823611214853355099597213425113488839610598337676672126,
  287282831426834499026749742436468239739755694211817624253707134600294161620879963298035107576898194216711577827682819590338629751443729714610298558892976459592805371758487094327158826046529811959956723313995500209981752627733144373336932669715236599797754573203673127567754743754463511871133210505655587578470773320071590550293918940278925268675297296773605737357653802533385529825273737320572670442413091058538990,
  610071641542917716508992763444039374853291007214168023048306078425253994135086955227809643883628256748230711269176586945025333977429299059678080157854891878803612161223781230554424768165875903823408369185564128765476623388836033497683151504046646289957423339541071514720728092271550049805785212589190111318471744683473994789288003375980066019733427378596276528406643286330731244071295196599208265559875399522676184,
  4868973350999091883031370032100472936224393905708462392800415331440463010438176233095499742712811419184835955826528100643655587202956844240048690721054098932189620035457531588519219628827109358171983180035325806331029945606988069031831513589604309708184607490099140060137196985852967432799551558755623143828107186840621491228519590761367460255768499848164643138079657508223741473905108497]

private def localReplay444_model : ClippedChartReplay 64 95 18 0 where
  core := ⟨⟨(27331/25000:ℚ),(2525301/1000000:ℚ),(693361/1000000:ℚ),(51984209979/200000000000:ℚ),(14586281633/80000000000:ℚ)⟩,![![0,1,2],![0,1,2],![1,0,2]],![![true,true,true],![true,false,true],![true,false,false]],
    (fun j => decodeChartSupport supportGrid310SharedP31D10N64 (by decide) (31/21:ℚ) localReplay444_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(51814396473/2500000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20020955763/250000000000:ℚ),(47928875693/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(345247939397/2500000000000:ℚ),(-242147887841/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20020955763/250000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9434026652953/10000000000000:ℚ),(617787743521/2500000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9703209677687/10000000000000:ℚ),(348604718787/2500000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(10772173450161/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9434026652953/10000000000000:ℚ),(345247939397/2500000000000:ℚ),(323825459207/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8711550119403/10000000000000:ℚ),(844434497929/2500000000000:ℚ),(1017316715621/7500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(7/8:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3764912803551/5000000000000:ℚ),(154792833587/312500000000:ℚ),(40038613721/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(7/8:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(309979415097/400000000000:ℚ),(587791367159/1250000000000:ℚ),(288928942579/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(7/8:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4905916192297/7500000000000:ℚ),(587791367159/1250000000000:ℚ),(561447273853/1875000000000:ℚ)⟩⟩,⟨⟨(7/8:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3358863043827/5000000000000:ℚ),(183796387853/312500000000:ℚ),(288928942579/5000000000000:ℚ)⟩⟩,⟨⟨(7/8:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(139431559871/200000000000:ℚ),(28138162527/50000000000:ℚ),(128598727171/2500000000000:ℚ)⟩⟩,⟨⟨(7/8:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(5249317581059/10000000000000:ℚ),(46340944961/75000000000:ℚ),(561447273853/1875000000000:ℚ)⟩⟩,⟨⟨(7/8:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(5662687698109/10000000000000:ℚ),(28138162527/50000000000:ℚ),(1566087749783/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(718178295591/1000000000000:ℚ),(1058091317/1953125000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2599210498949/10000000000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(6699218750001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(6699218750001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(6699218750001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(6699218750001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(6699218750001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def localReplay444_tree : ScopedClippedTree 95 18 :=
  .split 1 true
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 576817005985754191072693790876352349301993978678081828039114822779413206334954354687274200854364731725147334847397009874538622026457216791032268013508768663789343072377985618136427600941972558324483457460424050851812104606904914864676422963560704 (-2703960444545654299969283433/762650500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(948928811/7626505000:ℚ),(-6677576189/7626505000:ℚ),(948928811/7626505000:ℚ),(0:ℚ),(-1/5:ℚ),(0:ℚ),(1016801/7626505:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 1196020469201303440688399025436850100727143412274419569160314415248362687740416904038799373065037598640368242398994258893863698223388286381370068190312489077476351581414474029156714427384161111378728840037236536433695946854213691151753908135325956 (-27665729500601614533/7812500000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(45561923/305060200:ℚ),(-259498277/305060200:ℚ),(45561923/305060200:ℚ),(0:ℚ),(-1/10:ℚ),(0:ℚ),(-46699/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1377757384897963316937877834922316548892571250489511937919930781778082985608736479363215984904474785612222665422293917117900847957948657856348593068343736285118554012979169576790558487945485260804420256862830701925729169122148858332902604032135298 (-2683732467388423794531899703/762650500000000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1817665675951992968634161819365977800982155796195894959627367363146015764314040595512091067273814517404754644114242874873877719598841728732264389216769662614988082381222617516447753873364492611491401988988329835117664880644107203314416619776508163 (-1755041909259197336487/500000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 false
  (.split 0 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 268258493050082707535318807646002565509636838549190300889369807044047080428661602682418831312528972590469581830622539113955913599386156843497068314704765648534767434634292204969339270232100572419802982892323923094233092380337138371742026706059520 (-2695683227309356749340722879/762650500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 868511719716701789005949482437678640891464129187278430864566122570346214649979272051228891577846430830093600663561392903517696297602430731647929165245714055532577048808273012790705570731612043657560501995564159213730239033446046557447344505622788 (-2700545770812828823230387723/762650500000000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1933908416199377900911119211480816741839395020816196468278317218576388759800511927493908220322665562814461300366724228608589661267701819477650302973309063214018670230325522442256947137790439058014572173129924561383977425813368951011487225565347970 (-536972567110060768504165221/152530100000000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1450610547775725898443620473549123480255993172637140520507255132353656021504627313996437432060437712253902360901333010568430708738805856217705709280354554572783697107330489379834334690829886000666879303803502759222374498214635936886054947008676099 (-339276939335020930529079/95331312500000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 false
  (.split 2 true
  (.split 0 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 445397969076860441939643885940741760762188155922990772453251334260235448569991988809808593907840366467135138734786811643436524359652088300277383380409455510673014922568644658910840970091265104089345973041963153023732183594217605381172564539080960 (-222052857996910685829/62500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1086728118169872842314228410432893901356117204562835672731164395426246262282164598920725722906420615658686324755599277901977837674700538902211998975527682596895816684985866838264159808053867981330553173894212728087413999475206045995383685993550084 (-1765031994038500850553/500000000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1304447176515303248532366940981494771175456517307215191077430463488261208506761178803015441706585073479305356108096496810517435578365708224638011368818336601133651011041415221135277274278766605378644936694597383675594084864149716282399857248329858 (-8813119127102254374095781/2508718750000000000000000:ℚ) true)))
  (.split 0 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 783219662430646550776618582862900071944864466728524582680442722742389787951454325402447933719211498157033759415075076520022461946962379993001286662740848786274040293130144269942074837329973611162293220720061596726336769056158679128351798056583424 (-2704927234325555242141951279/762650500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 768631557573525355328635410556808834199775557727922153784606013431163306370838605248969092467140909439793380454960616961090658393609988774123340993601983140461707340036894654303469701316584382864938290411940954454972433103589350632921915678654725 (-676108965943722434165016789/190662625000000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2138817802068344558552811785864681672427780719374817224351821847262825637572411100684866645047309322074827394926544220441386342616078967798278175134383590428638553838012757211451119591257561110311640367418597673148677420476550089142530822339485826 (-132497631701799717612254643/38132525000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 353293493170363590213103402091579750551927881276005747493354156721848452319800936546770255119570759045440140550898567631713462042944405938659746798947274515880215277631858470997173624278047559733236098358213106966230888922250667333036212084408576 (-55035321826926908361/15625000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 994454441397141710578696498743495289432218708304373941807890037094433927129451592343794264959958469129239537860640626749102842925259693607953044530316680384294017149904235576163893608975449844712039700440120345333650397263098050308104504794378500 (-269797920744923803905661191/76265050000000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1550346097355888868533641904454569849914678671174394860935157491305200208211209496695711121631219741100349978761793218554290690723223081404651259836745317325705071704374502401593216937533389081075627807092742999359778151815549229237961048630313090 (-167243596234579494374047647/47665656250000000000000000:ℚ) true)))
  (.split 0 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 679775811230135585192492175608506025483409263809601564201847495762699822125964236364711887968920115488723849944170273987134895413900685802587689241947192179696601206595884637669011275224910974835690062488405059290956455830477525727252513551155456 (-2687270117891949661907413703/762650500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 912820831904776216091710858330227308831977685454641852172015757674124266268036084619939542581233368646350280055821784102647085070604673760411016679986365497085748392261683307886723377583873441149569029743787996631079461549901077897791530145411332 (-141840571334138759202156603/40139500000000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1876567503304043300208834691898076523303875860468713303845228763059149862873327065968714954410862561720960225704717298799478813652961297769723939617020099948849166151004678823861436871845784928734922290924776461492889315471526216170849146856763522 (-349235308737045347871/100000000000000000000:ℚ) true)))))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1316869791591483940493280734262886300718207181246351114164294659412554764652480352700360757126461672087165828592866322705798202144202038365752657390182877191849220095274838013192499481865768010865204592447984995300202513796468348174105234065195267 (-1349947283456234811036533193/381325250000000000000000000:ℚ) true)))))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1516516447069300520340372853561403756519341135428398472046736994763305047931881468948777838883030565756168075435959045628425610275573450913428955989375059448285399138879959542522743277422031630286997222223686007460288174316178345004248575029149955 (-2681104502283884921803365357/762650500000000000000000000:ℚ) true))

private theorem localReplay444_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay444_model.capPower j) (localReplay444_model.caps j) (3:ℚ) := by
  decide +kernel

private def localReplay444_directCaps : Array ℕ := #[6782889580202792133933, 337125084690958815931632, 2654890199561579288571, 79094874456013121441, 254771354558437262695, 387705960765445695410, 165144188706446521916352, 2948416797069690105833, 645593902873024663510, 915780026065866318869, 162241125756383280812319, 2325190787550223019093, 11675881491710342043006, 543897699599964581239062, 9179489420042701507112, 58387738735942920425773, 16285215070447237667818, 6194353393449491732918, 87941249679589815748520, 157390881519991483160203, 289849461659801665205110, 9563610441479959968791, 1522071461581969658679244, 5186446806467607596035, 4199292537790266411084, 474038885838402493894229, 239501455690378153077, 15534825014352238495650, 1622114269695333024396, 57500799561553831562842, 5410391023339040343006, 133414649377815014421, 232904196065989801657207, 150175331071383121256314, 1629366337997464799910, 180518852032295629506823, 51513766912154702689, 250419275377322823226421, 29280657685540245235224, 105124375812879675295, 812107743609658011195, 26362973585849907913335, 517209254671574311883254, 42844725117147306653610, 436687347725230006134, 8123719578885794924917, 3293005091837150206183, 22239919416752302546395, 9009092278514935290994, 8074801890576778845937, 32896148028321026241500, 34587854061082384637, 1014733254949047509522, 962617621947866656865, 1070416209122810036359567, 606689088701626147807, 41520126382868035563662, 171948415731919743905233, 40009961371860366148117, 597537750969080875949, 5458574927237857420, 252063038610881736487748, 458232415989478403288, 710384818566190150970590, 5935321226265010357878, 6727749928422533092861, 101349495595079705164, 45951416953298797507926, 33015439634888029492623, 857894496183107151814809, 13688784246568464746938, 1029577227877768873836, 9618995296533658233017, 35205990567011024872245, 1940060839956780571241, 12836186503006163768074, 12946319804638544277711, 1507329017388862716520088, 5674820884587966162, 1188824377736248214194, 1008759534257874476736067, 78049633728552615007916, 201036498122845088473436, 74452617204084104284378, 59067483944522849584510, 833958704300056463934, 4200715259932403843065, 7658029154551947436436, 76708786145322835022864, 369456652451991009653932, 440475663636762245502571, 56051098793525233958505, 23182388632508004288369, 179560913697396934123430, 443318999906024096081354]

private def localReplay444_directCoeff (j : Fin 95) (i : Fin 3) : ℤ :=
  let code := localReplay444_supportWords[j.val/16]! >>> (86*(j.val%16))
  (((code >>> (2+28*i.val)) % (2^28)):ℤ)-100000000

private def localReplay444_directUpper (j : Fin 95) (i : Fin 3) : ℕ :=
  (localReplay444_directCaps[j.val]! >>> (27*i.val)) % (2^27)

private abbrev localReplay444_directValid (j : Fin 95) : Prop :=
  (∀ i : Fin 3, (localReplay444_directCoeff j i).natAbs≤100000000 ∧
    (localReplay444_directCoeff j i).natAbs^31≤(100000000:ℕ)^10*(localReplay444_directUpper j i)^21) ∧
  localReplay444_directUpper j 0 + localReplay444_directUpper j 1 + localReplay444_directUpper j 2≤100000000

private def localReplay444_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤95) (j : Fin n) :
    Fin 95 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay444_supportThrough32 : ∀ j : Fin 32,localReplay444_directValid (localReplay444_supportIndex 0 (by decide) j) := by
  decide +kernel

private theorem localReplay444_supportThrough64 : ∀ j : Fin 32,localReplay444_directValid (localReplay444_supportIndex 32 (by decide) j) := by
  decide +kernel

private theorem localReplay444_supportThrough95 : ∀ j : Fin 31,localReplay444_directValid (localReplay444_supportIndex 64 (by decide) j) := by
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
  by_cases h95 : j.val<95
  · let offset : Fin 31 := ⟨j.val-64,by omega⟩
    have atIndex : localReplay444_supportIndex 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := localReplay444_supportThrough95 offset
    rwa [atIndex] at valid
  omega

private def localReplay444_packedTree0 : ScopedClippedTree 95 18 :=
  .split 1 true
  (.split 0 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 576817005985754191072693790876352349301993978678081828039114822779413206334954354687274200854364731725147334847397009874538622026457216791032268013508768663789343072377985618136427600941972558324483457460424050851812104606904914864676422963560704 (-2703960444545654299969283433/762650500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(948928811/7626505000:ℚ),(-6677576189/7626505000:ℚ),(948928811/7626505000:ℚ),(0:ℚ),(-1/5:ℚ),(0:ℚ),(1016801/7626505:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 1196020469201303440688399025436850100727143412274419569160314415248362687740416904038799373065037598640368242398994258893863698223388286381370068190312489077476351581414474029156714427384161111378728840037236536433695946854213691151753908135325956 (-27665729500601614533/7812500000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(45561923/305060200:ℚ),(-259498277/305060200:ℚ),(45561923/305060200:ℚ),(0:ℚ),(-1/10:ℚ),(0:ℚ),(-46699/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1377757384897963316937877834922316548892571250489511937919930781778082985608736479363215984904474785612222665422293917117900847957948657856348593068343736285118554012979169576790558487945485260804420256862830701925729169122148858332902604032135298 (-2683732467388423794531899703/762650500000000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1817665675951992968634161819365977800982155796195894959627367363146015764314040595512091067273814517404754644114242874873877719598841728732264389216769662614988082381222617516447753873364492611491401988988329835117664880644107203314416619776508163 (-1755041909259197336487/500000000000000000000:ℚ) true))

private theorem localReplay444_packedTree0OK : localReplay444_packedTree0.check localReplay444_model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 2 false false)=true := by
  decide +kernel

private def localReplay444_packedTree1 : ScopedClippedTree 95 18 :=
  .split 1 false
  (.split 0 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 268258493050082707535318807646002565509636838549190300889369807044047080428661602682418831312528972590469581830622539113955913599386156843497068314704765648534767434634292204969339270232100572419802982892323923094233092380337138371742026706059520 (-2695683227309356749340722879/762650500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 868511719716701789005949482437678640891464129187278430864566122570346214649979272051228891577846430830093600663561392903517696297602430731647929165245714055532577048808273012790705570731612043657560501995564159213730239033446046557447344505622788 (-2700545770812828823230387723/762650500000000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1933908416199377900911119211480816741839395020816196468278317218576388759800511927493908220322665562814461300366724228608589661267701819477650302973309063214018670230325522442256947137790439058014572173129924561383977425813368951011487225565347970 (-536972567110060768504165221/152530100000000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1450610547775725898443620473549123480255993172637140520507255132353656021504627313996437432060437712253902360901333010568430708738805856217705709280354554572783697107330489379834334690829886000666879303803502759222374498214635936886054947008676099 (-339276939335020930529079/95331312500000000000000:ℚ) true))

private theorem localReplay444_packedTree1OK : localReplay444_packedTree1.check localReplay444_model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 2 false true).bisect 2 false false)=true := by
  decide +kernel

private def localReplay444_packedTree2 : ScopedClippedTree 95 18 :=
  .split 0 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 445397969076860441939643885940741760762188155922990772453251334260235448569991988809808593907840366467135138734786811643436524359652088300277383380409455510673014922568644658910840970091265104089345973041963153023732183594217605381172564539080960 (-222052857996910685829/62500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1086728118169872842314228410432893901356117204562835672731164395426246262282164598920725722906420615658686324755599277901977837674700538902211998975527682596895816684985866838264159808053867981330553173894212728087413999475206045995383685993550084 (-1765031994038500850553/500000000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1304447176515303248532366940981494771175456517307215191077430463488261208506761178803015441706585073479305356108096496810517435578365708224638011368818336601133651011041415221135277274278766605378644936694597383675594084864149716282399857248329858 (-8813119127102254374095781/2508718750000000000000000:ℚ) true))

private theorem localReplay444_packedTree2OK : localReplay444_packedTree2.check localReplay444_model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 2 false true).bisect 2 false true).bisect 1 true false).bisect 2 false false).bisect 2 true false)=true := by
  decide +kernel

private def localReplay444_packedTree3 : ScopedClippedTree 95 18 :=
  .split 0 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 783219662430646550776618582862900071944864466728524582680442722742389787951454325402447933719211498157033759415075076520022461946962379993001286662740848786274040293130144269942074837329973611162293220720061596726336769056158679128351798056583424 (-2704927234325555242141951279/762650500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 768631557573525355328635410556808834199775557727922153784606013431163306370838605248969092467140909439793380454960616961090658393609988774123340993601983140461707340036894654303469701316584382864938290411940954454972433103589350632921915678654725 (-676108965943722434165016789/190662625000000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2138817802068344558552811785864681672427780719374817224351821847262825637572411100684866645047309322074827394926544220441386342616078967798278175134383590428638553838012757211451119591257561110311640367418597673148677420476550089142530822339485826 (-132497631701799717612254643/38132525000000000000000000:ℚ) true))

private theorem localReplay444_packedTree3OK : localReplay444_packedTree3.check localReplay444_model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 2 false true).bisect 2 false true).bisect 1 true false).bisect 2 false false).bisect 2 true true)=true := by
  decide +kernel

private def localReplay444_packedTree4 : ScopedClippedTree 95 18 :=
  .split 2 true localReplay444_packedTree2 localReplay444_packedTree3

private theorem localReplay444_packedTree4OK : localReplay444_packedTree4.check localReplay444_model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 2 false true).bisect 2 false true).bisect 1 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay444_packedTree2OK,localReplay444_packedTree3OK⟩

private def localReplay444_packedTree5 : ScopedClippedTree 95 18 :=
  .split 0 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 353293493170363590213103402091579750551927881276005747493354156721848452319800936546770255119570759045440140550898567631713462042944405938659746798947274515880215277631858470997173624278047559733236098358213106966230888922250667333036212084408576 (-55035321826926908361/15625000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 994454441397141710578696498743495289432218708304373941807890037094433927129451592343794264959958469129239537860640626749102842925259693607953044530316680384294017149904235576163893608975449844712039700440120345333650397263098050308104504794378500 (-269797920744923803905661191/76265050000000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1550346097355888868533641904454569849914678671174394860935157491305200208211209496695711121631219741100349978761793218554290690723223081404651259836745317325705071704374502401593216937533389081075627807092742999359778151815549229237961048630313090 (-167243596234579494374047647/47665656250000000000000000:ℚ) true))

private theorem localReplay444_packedTree5OK : localReplay444_packedTree5.check localReplay444_model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 2 false true).bisect 2 false true).bisect 1 true false).bisect 2 false true).bisect 2 true false)=true := by
  decide +kernel

private def localReplay444_packedTree6 : ScopedClippedTree 95 18 :=
  .split 0 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 679775811230135585192492175608506025483409263809601564201847495762699822125964236364711887968920115488723849944170273987134895413900685802587689241947192179696601206595884637669011275224910974835690062488405059290956455830477525727252513551155456 (-2687270117891949661907413703/762650500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 912820831904776216091710858330227308831977685454641852172015757674124266268036084619939542581233368646350280055821784102647085070604673760411016679986365497085748392261683307886723377583873441149569029743787996631079461549901077897791530145411332 (-141840571334138759202156603/40139500000000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1876567503304043300208834691898076523303875860468713303845228763059149862873327065968714954410862561720960225704717298799478813652961297769723939617020099948849166151004678823861436871845784928734922290924776461492889315471526216170849146856763522 (-349235308737045347871/100000000000000000000:ℚ) true))

private theorem localReplay444_packedTree6OK : localReplay444_packedTree6.check localReplay444_model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 2 false true).bisect 2 false true).bisect 1 true false).bisect 2 false true).bisect 2 true true)=true := by
  decide +kernel

private def localReplay444_packedTree7 : ScopedClippedTree 95 18 :=
  .split 2 true localReplay444_packedTree5 localReplay444_packedTree6

private theorem localReplay444_packedTree7OK : localReplay444_packedTree7.check localReplay444_model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 2 false true).bisect 2 false true).bisect 1 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay444_packedTree5OK,localReplay444_packedTree6OK⟩

private def localReplay444_packedTree8 : ScopedClippedTree 95 18 :=
  .split 2 false localReplay444_packedTree4 localReplay444_packedTree7

private theorem localReplay444_packedTree8OK : localReplay444_packedTree8.check localReplay444_model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 2 false true).bisect 2 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay444_packedTree4OK,localReplay444_packedTree7OK⟩

private def localReplay444_packedTree9 : ScopedClippedTree 95 18 :=
  .leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1316869791591483940493280734262886300718207181246351114164294659412554764652480352700360757126461672087165828592866322705798202144202038365752657390182877191849220095274838013192499481865768010865204592447984995300202513796468348174105234065195267 (-1349947283456234811036533193/381325250000000000000000000:ℚ) true)

private theorem localReplay444_packedTree9OK : localReplay444_packedTree9.check localReplay444_model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 2 false true).bisect 2 false true).bisect 1 true true)=true := by
  decide +kernel

private def localReplay444_packedTree10 : ScopedClippedTree 95 18 :=
  .split 1 true localReplay444_packedTree8 localReplay444_packedTree9

private theorem localReplay444_packedTree10OK : localReplay444_packedTree10.check localReplay444_model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 2 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay444_packedTree8OK,localReplay444_packedTree9OK⟩

private def localReplay444_packedTree11 : ScopedClippedTree 95 18 :=
  .split 2 false localReplay444_packedTree1 localReplay444_packedTree10

private theorem localReplay444_packedTree11OK : localReplay444_packedTree11.check localReplay444_model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay444_packedTree1OK,localReplay444_packedTree10OK⟩

private def localReplay444_packedTree12 : ScopedClippedTree 95 18 :=
  .split 2 false localReplay444_packedTree0 localReplay444_packedTree11

private theorem localReplay444_packedTree12OK : localReplay444_packedTree12.check localReplay444_model ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay444_packedTree0OK,localReplay444_packedTree11OK⟩

private def localReplay444_packedTree13 : ScopedClippedTree 95 18 :=
  .leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1516516447069300520340372853561403756519341135428398472046736994763305047931881468948777838883030565756168075435959045628425610275573450913428955989375059448285399138879959542522743277422031630286997222223686007460288174316178345004248575029149955 (-2681104502283884921803365357/762650500000000000000000000:ℚ) true)

private theorem localReplay444_packedTree13OK : localReplay444_packedTree13.check localReplay444_model ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true true)=true := by
  decide +kernel

private def localReplay444_packedTree14 : ScopedClippedTree 95 18 :=
  .split 1 true localReplay444_packedTree12 localReplay444_packedTree13

private theorem localReplay444_packedTree14OK : localReplay444_packedTree14.check localReplay444_model (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay444_packedTree12OK,localReplay444_packedTree13OK⟩

private theorem localReplay444_tree_checked : localReplay444_tree.check localReplay444_model (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false)=true := by
  rw [show localReplay444_tree=localReplay444_packedTree14 from rfl]
  exact localReplay444_packedTree14OK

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

private theorem localReplay444_numeric300Collision68ScopedP3D1To31D10FloorShortPairMassPairDeficitRow63D1000DirectSupportTeaGrouped4Support16 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay444_model.core.parameters p X localReplay444_model.core.orders localReplay444_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay444_model.core.signs i (localReplay444_model.core.orders i 0))
    (bank : localReplay444_tree.BanksSound localReplay444_model p X (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false))
    (ranges : (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).Contains X localReplay444_model.core.orders localReplay444_model.core.signs) : False := by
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

theorem exclude300Collision68ScopedP3D1To31D10FloorShortPairMassPairDeficitRow63D1000DirectSupportTeaGrouped4Support16 {p : ℝ} (P : PairSignMatrix) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ))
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
    (region : (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).Contains (pairOrbitRow P) localReplay444_model.core.orders localReplay444_model.core.signs) : False := by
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
  apply localReplay444_numeric300Collision68ScopedP3D1To31D10FloorShortPairMassPairDeficitRow63D1000DirectSupportTeaGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  constructor
  · constructor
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
        · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 1 (pairFloor2 1)
    · constructor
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

private def localReplay445_supportWords : Array ℕ := #[614519845839256784671833593688283197421615219674241408518775706778139285219569765673822796033113258198179456775705072254662983063129229530738496705468877893775191732132306357458625611064559720569321023647319716039911336395690237800662511746491586001613027053117094697629691178520414489044869862060507555063372807686970626119133745430310992066943344688769482303272274912198797275686861599258447625591756331780758288,
  2231416252286139221611785113208989238298201377703124]

private def localReplay445_model : ClippedChartReplay 64 18 5 0 where
  core := ⟨⟨(27331/25000:ℚ),(2525301/1000000:ℚ),(693361/1000000:ℚ),(51984209979/200000000000:ℚ),(14586281633/80000000000:ℚ)⟩,![![0,1,2],![0,1,2],![1,0,2]],![![true,true,true],![true,false,true],![true,false,false]],
    (fun j => decodeChartSupport supportGrid310SharedP31D10N64 (by decide) (31/21:ℚ) localReplay445_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7121851197247/10000000000000:ℚ),(1639283959007/2500000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2050406932893/2500000000000:ℚ),(2198791383689/5000000000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20020955763/250000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8711550119403/10000000000000:ℚ),(844434497929/2500000000000:ℚ),(1017316715621/7500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(718178295591/1000000000000:ℚ),(1058091317/1953125000:ℚ),(14586281633/80000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def localReplay445_tree : ScopedClippedTree 18 5 :=
  .split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(45561923/305060200:ℚ),(-259498277/305060200:ℚ),(45561923/305060200:ℚ),(0:ℚ),(-1/10:ℚ),(0:ℚ),(-46699/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3085585390544606583557193713971798077609322570128423160263719897622229819204810182241109845108711262695077367425062565242018217352706724107839002035811487721963803970787307162215711214830975809665159191348707985995375713690919127688056476534550784 (-1355182656634590885493707069/381325250000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(45561923/305060200:ℚ),(-259498277/305060200:ℚ),(45561923/305060200:ℚ),(0:ℚ),(-1/10:ℚ),(0:ℚ),(-46699/15253010:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(948928811/7626505000:ℚ),(-6677576189/7626505000:ℚ),(948928811/7626505000:ℚ),(0:ℚ),(-1/5:ℚ),(0:ℚ),(1016801/7626505:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 2365744997641611988993105283593547744208498099242254753891489583388478246454257656505015422472944429841333340631284508302382964409077754054264342547199641999242837647963608432301992075669118122114950165835773014768397793943007959327908726432743680 (-28298375063795855957953191/8027900000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2656894028160180905906796876431192125867902724606322994420734968928107491372769172208239206277102424484087268842831229269722273884911524118454331635724137448848154231155794705503974566673524913105590311452160230435277553270873857590703918502908160 (-2702481141742783313406954303/762650500000000000000000000:ℚ) true)))

private theorem localReplay445_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay445_model.capPower j) (localReplay445_model.caps j) (3:ℚ) := by
  decide +kernel

private def localReplay445_directCaps : Array ℕ := #[6194353393449491732918, 1700966669275401819344965, 15360438117218607517056, 3596556668492300976443, 96324866712415983750194, 108781750450006119104760, 18127447736267478232205, 9063846134773598227242, 6233023415640467167, 126127795481005811, 1507329017388862716520088, 167050457377942920569389, 129720426676020764954175, 30885909313207176773120, 11933916359769744945564, 7890353309380283975, 28842825628353012747760, 31723414432739438312]

private def localReplay445_directCoeff (j : Fin 18) (i : Fin 3) : ℤ :=
  let code := localReplay445_supportWords[j.val/16]! >>> (86*(j.val%16))
  (((code >>> (2+28*i.val)) % (2^28)):ℤ)-100000000

private def localReplay445_directUpper (j : Fin 18) (i : Fin 3) : ℕ :=
  (localReplay445_directCaps[j.val]! >>> (27*i.val)) % (2^27)

private abbrev localReplay445_directValid (j : Fin 18) : Prop :=
  (∀ i : Fin 3, (localReplay445_directCoeff j i).natAbs≤100000000 ∧
    (localReplay445_directCoeff j i).natAbs^31≤(100000000:ℕ)^10*(localReplay445_directUpper j i)^21) ∧
  localReplay445_directUpper j 0 + localReplay445_directUpper j 1 + localReplay445_directUpper j 2≤100000000

private theorem localReplay445_support_checked : ∀ j,localReplay445_directValid j := by
  decide +kernel

private def localReplay445_packedTree0 : ScopedClippedTree 18 5 :=
  .split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(45561923/305060200:ℚ),(-259498277/305060200:ℚ),(45561923/305060200:ℚ),(0:ℚ),(-1/10:ℚ),(0:ℚ),(-46699/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3085585390544606583557193713971798077609322570128423160263719897622229819204810182241109845108711262695077367425062565242018217352706724107839002035811487721963803970787307162215711214830975809665159191348707985995375713690919127688056476534550784 (-1355182656634590885493707069/381325250000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(45561923/305060200:ℚ),(-259498277/305060200:ℚ),(45561923/305060200:ℚ),(0:ℚ),(-1/10:ℚ),(0:ℚ),(-46699/15253010:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(948928811/7626505000:ℚ),(-6677576189/7626505000:ℚ),(948928811/7626505000:ℚ),(0:ℚ),(-1/5:ℚ),(0:ℚ),(1016801/7626505:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 2365744997641611988993105283593547744208498099242254753891489583388478246454257656505015422472944429841333340631284508302382964409077754054264342547199641999242837647963608432301992075669118122114950165835773014768397793943007959327908726432743680 (-28298375063795855957953191/8027900000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2656894028160180905906796876431192125867902724606322994420734968928107491372769172208239206277102424484087268842831229269722273884911524118454331635724137448848154231155794705503974566673524913105590311452160230435277553270873857590703918502908160 (-2702481141742783313406954303/762650500000000000000000000:ℚ) true)))

private theorem localReplay445_packedTree0OK : localReplay445_packedTree0.check localReplay445_model (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true)=true := by
  decide +kernel

private theorem localReplay445_tree_checked : localReplay445_tree.check localReplay445_model (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true)=true := by
  rw [show localReplay445_tree=localReplay445_packedTree0 from rfl]
  exact localReplay445_packedTree0OK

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

private theorem localReplay445_numeric300Collision68ScopedP3D1To31D10FloorShortPairMassPairDeficitRow63D1000DirectSupportTebGrouped4Support16 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay445_model.core.parameters p X localReplay445_model.core.orders localReplay445_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay445_model.core.signs i (localReplay445_model.core.orders i 0))
    (bank : localReplay445_tree.BanksSound localReplay445_model p X (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true))
    (ranges : (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).Contains X localReplay445_model.core.orders localReplay445_model.core.signs) : False := by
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

theorem exclude300Collision68ScopedP3D1To31D10FloorShortPairMassPairDeficitRow63D1000DirectSupportTebGrouped4Support16 {p : ℝ} (P : PairSignMatrix) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ))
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
    (region : (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).Contains (pairOrbitRow P) localReplay445_model.core.orders localReplay445_model.core.signs) : False := by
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
  apply localReplay445_numeric300Collision68ScopedP3D1To31D10FloorShortPairMassPairDeficitRow63D1000DirectSupportTebGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  constructor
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
      · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(948928811/7626505000:ℚ),(-6677576189/7626505000:ℚ),(948928811/7626505000:ℚ),(0:ℚ),(-1/5:ℚ),(0:ℚ),(1016801/7626505:ℚ)]) (0:ℚ))
        have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(948928811/7626505000:ℚ),(-6677576189/7626505000:ℚ),(948928811/7626505000:ℚ),(0:ℚ),(-1/5:ℚ),(0:ℚ),(1016801/7626505:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (948928811/7626505000:ℚ) (-1016801/7626505:ℚ) (1/5:ℚ) 1 := by
          congr 1
          funext i
          fin_cases i <;> decide +kernel
        rw [h]
        exact stationaryPairDeficitRule.sound (948928811/7626505000:ℚ) (-1016801/7626505:ℚ) (1/5:ℚ) 1 (pairFloor1 1)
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

private def localReplay446_supportWords : Array ℕ := #[654992778515140360201183638790650874844368103811939630358289840341709441942914743923227850561405971509942488008808474805130245545488468294936163494191016057609455780424101477094044246749376967303680491182657618607831320971015209787453364701829396068675409358593227850779904150295968067238118234182116854149854849211473833272144812721025181138282712248949754434714709487073218897770189564531723496402324338960394154,
  458435086247987991619407041713933722598833589939207943418083328128498457778397409699588124314619047260233183702781876633547893209485619303730005058517400049783018038233689847933854207702343132859040438618736969965376708783544108974780883926678955361839456978988327145987160613151775104130395964159853609236638096708286640484479214828420837878839391993027048230828762693934247009268799551248889553061107326580726458,
  703101733528056871347046756732044406977424194850284322187787383618376996273695592088179456857383567205395532273454277751857556328635948323716660191417681699372170806701166140477178032917477349719237644165164405148681345808841996375175824321395442724479648445156667847218900490631511699541198187949415533966152553485230750683355463585014508369791138550287465285069221042848210807883499232887895172818045937029901834,
  1775928469795063099421312390332898067868828690428416488516040636619061278752871008502699093245978867573061630600302381258340028123158365792016543907007223796879933094666688898409328550525730963605334562695867277972210458910302130836822248339691413672105511697925326810337525688291596518316936870022338072162957310324005970175378816774562]

private def localReplay446_model : ClippedChartReplay 64 61 15 0 where
  core := ⟨⟨(27331/25000:ℚ),(2525301/1000000:ℚ),(693361/1000000:ℚ),(51984209979/200000000000:ℚ),(14586281633/80000000000:ℚ)⟩,![![0,1,2],![0,1,2],![1,0,2]],![![true,true,true],![true,false,true],![true,false,false]],
    (fun j => decodeChartSupport supportGrid310SharedP31D10N64 (by decide) (31/21:ℚ) localReplay446_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20020955763/250000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7792179692861/10000000000000:ℚ),(1630149639/3125000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8711550119403/10000000000000:ℚ),(844434497929/2500000000000:ℚ),(1017316715621/7500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7121851197247/10000000000000:ℚ),(1639283959007/2500000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2050406932893/2500000000000:ℚ),(2198791383689/5000000000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(9/16:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8402946179961/10000000000000:ℚ),(19974729353/50000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(9/16:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(9114329709461/10000000000000:ℚ),(6430447029/25000000000:ℚ),(10142931359/112500000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(718178295591/1000000000000:ℚ),(1058091317/1953125000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(9/16:ℚ),(5/8:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3963990443307/5000000000000:ℚ),(658299851093/1406250000000:ℚ),(10142931359/112500000000:ℚ)⟩⟩,⟨⟨(9/16:ℚ),(5/8:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8813962859141/10000000000000:ℚ),(38827054041/125000000000:ℚ),(661938628003/6250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(7/8:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3764912803551/5000000000000:ℚ),(154792833587/312500000000:ℚ),(282364698057/1750000000000:ℚ)⟩⟩,⟨⟨(7/8:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3358863043827/5000000000000:ℚ),(183796387853/312500000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(5/8:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7192673491109/10000000000000:ℚ),(1781321035041/3125000000000:ℚ),(661938628003/6250000000000:ℚ)⟩⟩,⟨⟨(5/8:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2076906325299/2500000000000:ℚ),(489538051999/1250000000000:ℚ),(1017316715621/7500000000000:ℚ)⟩⟩,⟨⟨(7/8:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5249317581059/10000000000000:ℚ),(6614707366479/8750000000000:ℚ),(282364698057/1750000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1779785156251/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1779785156251/10000000000000:ℚ),(1779785156251/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1779785156251/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1779785156251/10000000000000:ℚ),(1779785156251/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1779785156251/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1779785156251/10000000000000:ℚ),(1779785156251/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1779785156251/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1779785156251/10000000000000:ℚ),(1779785156251/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(6699218750001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(6699218750001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(2441406250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(2441406250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(6699218750001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def localReplay446_tree : ScopedClippedTree 61 15 :=
  .split 2 false
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2706212850847996024097685619209967417752519302368611118474744291257203065331066813294755679622658603625904589093419763788880467558005392546209947050778961188124328926257696595298405330013894843915121520633003371593007129862439504126094532523458816 (-2679885683610803221741733043/762650500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(45561923/305060200:ℚ),(-259498277/305060200:ℚ),(45561923/305060200:ℚ),(0:ℚ),(-1/10:ℚ),(0:ℚ),(-46699/15253010:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(948928811/7626505000:ℚ),(-6677576189/7626505000:ℚ),(948928811/7626505000:ℚ),(0:ℚ),(-1/5:ℚ),(0:ℚ),(1016801/7626505:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 2852313865754699261430068189024056616261211924088441089767811132216358646142046046134027969728955419404218080070307335305210049891182693677777107816377902166594911766379784800697808900419693556816421966840971305265164482887162877012530688933536003 (-1737870946787707375053/500000000000000000000:ℚ) true)))
  (.split 0 false
  (.split 1 false
  (.split 1 false
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1875125701464521545897607742603540685639569235260915724862623460240534267605018033912319679629928755368922902438336422290148666025287074187614659903138382171375739291878056638499644833183140676883941429410226558810496845364528756916207062434578688 (-2695988393838485727737460927/762650500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1413576864460276045655725076648719396038203036664085823627820621926970656387872520376136887078747965734154825886449304019455157587579209723493433286847841362608716478152538506007066842934286324712727077098477012685172536005024554255958067238031616 (-1778864177685019449199/500000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1876198418286411034667223963169262415498861371524100432481261580231783724659632606773815063098462204753371373463497496428570297506250498669211776581178772156161192027925600971405338671794834958936302229234740961248746719558242632022143560913387776 (-1620465878542383129598965431/457590300000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1927223731730415588495868308662514274101447381796656387544707493585681320992851680149163274175137225456957149929897797569829847078503667089575716479489956561295710037708613395491324354171257663836420233358564143262394760023204426986894053058937088 (-8118831415950089625014153327/2287951500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1672534205971989802572478735985569725605827319496969338476115295676504448583274499471756307405922220699794453324119510883758456822746812011738960593808811727915858289618321676872777176744189758998294988063016118485163613656895924894398789842764032 (-677797250250728708199105861/190662625000000000000000000:ℚ) true)))))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2182551693823857934918928385975476961281303001130917256171045640381844171702650481053316513260821991912925546638617849578011602370622915570178520336963797148983296850342712815731163885632534073445425462500128837360530273220249283627461420535120128 (-1354391554182735260529004571/381325250000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2361762291599192185657110062993590119146586599650200166869041608262924378415066713847499661455343744956292350439333179990069180321923598969768518187518607099039370206431898923035304118618318786766343160355556585534779586581059134678999892990230784 (-18989680802931072665528493337/5338553500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2089055191763703348637421945605739109814820576973022719389945992551951447349136147184482374120002797802095590731595488937277411797189226310095404739527141448811378093272855642605851300184500959625457743221745766455187856344426537124678085196513536 (-2714423015313737629937702721/762650500000000000000000000:ℚ) true)))))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2793530057048724795863898389852422508578483000046544670563086585490286141232572818702071462025203816031856433726010811295646686044723785721051932953906454932425658018151608316644708955318887878817404756462492065300094351400030705812005259747512450 (-443332806911668357961/125000000000000000000:ℚ) true)))

private theorem localReplay446_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay446_model.capPower j) (localReplay446_model.caps j) (3:ℚ) := by
  decide +kernel

private def localReplay446_directCaps : Array ℕ := #[49473627489587065000070, 3154828260575744799985, 10764524751155783416272, 337386128051941382787, 819145447425516085772, 312585598831847170939159, 217948181388331167518088, 5186446806467607596035, 155103216167961694562770, 11136684339510658674377, 1507329017388862716520088, 4200715259932403843065, 4199292537790266411084, 5117988236968196583, 156933713390917166669947, 32667616795285983386045, 87941249679589815748520, 236290524211070998714334, 93860330904582280860761, 1385586717359118773088, 127741540605791172909, 65714166197177810534189, 739259036145278725392, 247462244000567551351230, 68279344524666399315054, 214199593802488007084282, 69357686444453182542523, 702725721435633629778, 946173044437972191, 992709174999378230, 84573890501959740899970, 238005026157615959937564, 124895374403507468245150, 2493616294896135353709, 106417771916200333096145, 12521825440176218524, 100403898998856321645463, 3370582935645124075, 273125321990568629221894, 1178775157498825463522, 82669390247722028513183, 269308629400137112887047, 1194285550552316201415, 126218423470579538016, 82695150838939610122950, 1371804623228223354, 179166884546884141943967, 103526857232392476962333, 157390881519991483160203, 184199685244293349240, 8960839484343717854087, 20562739991947890, 1336317423362813899071, 271315504843033808313858, 2535978983737017535110, 658025865560260499, 203217566145146832631998, 64068954894641459779, 345986204985147788204, 582259713373684388235628, 364595432771047078334953]

private def localReplay446_directCoeff (j : Fin 61) (i : Fin 3) : ℤ :=
  let code := localReplay446_supportWords[j.val/16]! >>> (86*(j.val%16))
  (((code >>> (2+28*i.val)) % (2^28)):ℤ)-100000000

private def localReplay446_directUpper (j : Fin 61) (i : Fin 3) : ℕ :=
  (localReplay446_directCaps[j.val]! >>> (27*i.val)) % (2^27)

private abbrev localReplay446_directValid (j : Fin 61) : Prop :=
  (∀ i : Fin 3, (localReplay446_directCoeff j i).natAbs≤100000000 ∧
    (localReplay446_directCoeff j i).natAbs^31≤(100000000:ℕ)^10*(localReplay446_directUpper j i)^21) ∧
  localReplay446_directUpper j 0 + localReplay446_directUpper j 1 + localReplay446_directUpper j 2≤100000000

private def localReplay446_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤61) (j : Fin n) :
    Fin 61 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay446_supportThrough32 : ∀ j : Fin 32,localReplay446_directValid (localReplay446_supportIndex 0 (by decide) j) := by
  decide +kernel

private theorem localReplay446_supportThrough61 : ∀ j : Fin 29,localReplay446_directValid (localReplay446_supportIndex 32 (by decide) j) := by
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
  by_cases h61 : j.val<61
  · let offset : Fin 29 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay446_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay446_supportThrough61 offset
    rwa [atIndex] at valid
  omega

private def localReplay446_packedTree0 : ScopedClippedTree 61 15 :=
  .split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2706212850847996024097685619209967417752519302368611118474744291257203065331066813294755679622658603625904589093419763788880467558005392546209947050778961188124328926257696595298405330013894843915121520633003371593007129862439504126094532523458816 (-2679885683610803221741733043/762650500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(45561923/305060200:ℚ),(-259498277/305060200:ℚ),(45561923/305060200:ℚ),(0:ℚ),(-1/10:ℚ),(0:ℚ),(-46699/15253010:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(948928811/7626505000:ℚ),(-6677576189/7626505000:ℚ),(948928811/7626505000:ℚ),(0:ℚ),(-1/5:ℚ),(0:ℚ),(1016801/7626505:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 2852313865754699261430068189024056616261211924088441089767811132216358646142046046134027969728955419404218080070307335305210049891182693677777107816377902166594911766379784800697808900419693556816421966840971305265164482887162877012530688933536003 (-1737870946787707375053/500000000000000000000:ℚ) true))

private theorem localReplay446_packedTree0OK : localReplay446_packedTree0.check localReplay446_model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 false false).bisect 2 false false)=true := by
  decide +kernel

private def localReplay446_packedTree1 : ScopedClippedTree 61 15 :=
  .split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1875125701464521545897607742603540685639569235260915724862623460240534267605018033912319679629928755368922902438336422290148666025287074187614659903138382171375739291878056638499644833183140676883941429410226558810496845364528756916207062434578688 (-2695988393838485727737460927/762650500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1413576864460276045655725076648719396038203036664085823627820621926970656387872520376136887078747965734154825886449304019455157587579209723493433286847841362608716478152538506007066842934286324712727077098477012685172536005024554255958067238031616 (-1778864177685019449199/500000000000000000000:ℚ) true))

private theorem localReplay446_packedTree1OK : localReplay446_packedTree1.check localReplay446_model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 false false).bisect 2 false true).bisect 0 false false).bisect 1 false false).bisect 1 false false)=true := by
  decide +kernel

private def localReplay446_packedTree2 : ScopedClippedTree 61 15 :=
  .split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1876198418286411034667223963169262415498861371524100432481261580231783724659632606773815063098462204753371373463497496428570297506250498669211776581178772156161192027925600971405338671794834958936302229234740961248746719558242632022143560913387776 (-1620465878542383129598965431/457590300000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1927223731730415588495868308662514274101447381796656387544707493585681320992851680149163274175137225456957149929897797569829847078503667089575716479489956561295710037708613395491324354171257663836420233358564143262394760023204426986894053058937088 (-8118831415950089625014153327/2287951500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1672534205971989802572478735985569725605827319496969338476115295676504448583274499471756307405922220699794453324119510883758456822746812011738960593808811727915858289618321676872777176744189758998294988063016118485163613656895924894398789842764032 (-677797250250728708199105861/190662625000000000000000000:ℚ) true)))

private theorem localReplay446_packedTree2OK : localReplay446_packedTree2.check localReplay446_model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 false false).bisect 2 false true).bisect 0 false false).bisect 1 false false).bisect 1 false true)=true := by
  decide +kernel

private def localReplay446_packedTree3 : ScopedClippedTree 61 15 :=
  .split 1 false localReplay446_packedTree1 localReplay446_packedTree2

private theorem localReplay446_packedTree3OK : localReplay446_packedTree3.check localReplay446_model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 false false).bisect 2 false true).bisect 0 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay446_packedTree1OK,localReplay446_packedTree2OK⟩

private def localReplay446_packedTree4 : ScopedClippedTree 61 15 :=
  .split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2182551693823857934918928385975476961281303001130917256171045640381844171702650481053316513260821991912925546638617849578011602370622915570178520336963797148983296850342712815731163885632534073445425462500128837360530273220249283627461420535120128 (-1354391554182735260529004571/381325250000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2361762291599192185657110062993590119146586599650200166869041608262924378415066713847499661455343744956292350439333179990069180321923598969768518187518607099039370206431898923035304118618318786766343160355556585534779586581059134678999892990230784 (-18989680802931072665528493337/5338553500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2089055191763703348637421945605739109814820576973022719389945992551951447349136147184482374120002797802095590731595488937277411797189226310095404739527141448811378093272855642605851300184500959625457743221745766455187856344426537124678085196513536 (-2714423015313737629937702721/762650500000000000000000000:ℚ) true)))

private theorem localReplay446_packedTree4OK : localReplay446_packedTree4.check localReplay446_model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 false false).bisect 2 false true).bisect 0 false false).bisect 1 false true)=true := by
  decide +kernel

private def localReplay446_packedTree5 : ScopedClippedTree 61 15 :=
  .split 1 false localReplay446_packedTree3 localReplay446_packedTree4

private theorem localReplay446_packedTree5OK : localReplay446_packedTree5.check localReplay446_model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 false false).bisect 2 false true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay446_packedTree3OK,localReplay446_packedTree4OK⟩

private def localReplay446_packedTree6 : ScopedClippedTree 61 15 :=
  .leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2793530057048724795863898389852422508578483000046544670563086585490286141232572818702071462025203816031856433726010811295646686044723785721051932953906454932425658018151608316644708955318887878817404756462492065300094351400030705812005259747512450 (-443332806911668357961/125000000000000000000:ℚ) true)

private theorem localReplay446_packedTree6OK : localReplay446_packedTree6.check localReplay446_model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 false false).bisect 2 false true).bisect 0 false true)=true := by
  decide +kernel

private def localReplay446_packedTree7 : ScopedClippedTree 61 15 :=
  .split 0 false localReplay446_packedTree5 localReplay446_packedTree6

private theorem localReplay446_packedTree7OK : localReplay446_packedTree7.check localReplay446_model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 false false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay446_packedTree5OK,localReplay446_packedTree6OK⟩

private def localReplay446_packedTree8 : ScopedClippedTree 61 15 :=
  .split 2 false localReplay446_packedTree0 localReplay446_packedTree7

private theorem localReplay446_packedTree8OK : localReplay446_packedTree8.check localReplay446_model (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay446_packedTree0OK,localReplay446_packedTree7OK⟩

private theorem localReplay446_tree_checked : localReplay446_tree.check localReplay446_model (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 false false)=true := by
  rw [show localReplay446_tree=localReplay446_packedTree8 from rfl]
  exact localReplay446_packedTree8OK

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

private theorem localReplay446_numeric300Collision68ScopedP3D1To31D10FloorShortPairMassPairDeficitRow63D1000DirectSupportTfeGrouped4Support16 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay446_model.core.parameters p X localReplay446_model.core.orders localReplay446_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay446_model.core.signs i (localReplay446_model.core.orders i 0))
    (bank : localReplay446_tree.BanksSound localReplay446_model p X (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 false false))
    (ranges : (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 false false).Contains X localReplay446_model.core.orders localReplay446_model.core.signs) : False := by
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

theorem exclude300Collision68ScopedP3D1To31D10FloorShortPairMassPairDeficitRow63D1000DirectSupportTfeGrouped4Support16 {p : ℝ} (P : PairSignMatrix) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ))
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
    (region : (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 false false).Contains (pairOrbitRow P) localReplay446_model.core.orders localReplay446_model.core.signs) : False := by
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
  apply localReplay446_numeric300Collision68ScopedP3D1To31D10FloorShortPairMassPairDeficitRow63D1000DirectSupportTfeGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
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
      · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(948928811/7626505000:ℚ),(-6677576189/7626505000:ℚ),(948928811/7626505000:ℚ),(0:ℚ),(-1/5:ℚ),(0:ℚ),(1016801/7626505:ℚ)]) (0:ℚ))
        have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(948928811/7626505000:ℚ),(-6677576189/7626505000:ℚ),(948928811/7626505000:ℚ),(0:ℚ),(-1/5:ℚ),(0:ℚ),(1016801/7626505:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (948928811/7626505000:ℚ) (-1016801/7626505:ℚ) (1/5:ℚ) 1 := by
          congr 1
          funext i
          fin_cases i <;> decide +kernel
        rw [h]
        exact stationaryPairDeficitRule.sound (948928811/7626505000:ℚ) (-1016801/7626505:ℚ) (1/5:ℚ) 1 (pairFloor1 1)
  · constructor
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

private def localReplay447_supportWords : Array ℕ := #[740214841112034507408791916000928822760106933498522601696594007115251787807762662017844793970710962196183820467938890738827751994125858473298461737535467547955783323876609577392418102218429079274491720545913186918430717735857027425065020159923572782613767225872677063893047992458919721040499690562428301662806650390211218222534879912480705599012064143646015011054135327662580397070222149415009237473755431445027600,
  706701300365574905389470720385828434511893121611143496188310556096672515847121690976399470402774614393319281313237262787228621825790881594395783202335232016172262433764549742126076382994307241823560501356717117898159343082323470149447315956690106845654741434032352509716089679720697936266158834252810285080874640436064426425609078555239410540731901473024571771185693456653221931388482992654395087604426492179398315,
  776948037189440542947484944141772422479728520408259860485784701767290124231978624228876023333258054725115442025779206202317225110142189095213938747410784989138690748449032805679343605557230866948901790582776288170750464757671714596606675538313108271830837543393759078890795918500355134340603050250740030688344043049146362989451404448933131706736893547815655263507311797373451069014100264221455946889591653165359393,
  506245841568146988286850241111421247893680537468428634361946955866125011231876662157497759961435475371895940277327549695790245342952309118324366296321814018607150027569072678312813862630165286246675336090817803481740460220419250941851234016786344098753307009441263141211852995112485180806983928381417724769658779547747915987260972643640090922694281435031257654245527118436646339362213740819111484943369924510232994,
  614720425539919872433024277580495326520700818474129177415361352746787113017144523717195126165847574954455865136146947714933013153177696729333147079416594835798997730441889232763012165989013883600784122167008043822129021328336672433241070894046814627378320922214118149165283701104008151393274160348827999584262083516179985570542826080197559406597812775177586112956099378745993658514926731080669638526752475555036083,
  616569040156999767889453513561407570547211007948403958421600890695258745690026072984749716175836871884612086934511035266349354268858048671693394262990676811813937265419393776647595437454828425644131548891597385515917771392639164251769855559921559104848826159573417399075194948501932164015605773129944814228127379317290220315283124908200454359869463689952716031161129186335003130001147580581541634379535391029763717,
  51294903638858671187788075351933645072981276085603114870945092637031059997756239946171049769856176915977364444174087390633407135565164725992124836855849231226933146538002267794768686326833683894811841772696390718590861782850190693562]

private def localReplay447_model : ClippedChartReplay 64 105 14 0 where
  core := ⟨⟨(27331/25000:ℚ),(2525301/1000000:ℚ),(693361/1000000:ℚ),(51984209979/200000000000:ℚ),(14586281633/80000000000:ℚ)⟩,![![0,1,2],![0,1,2],![1,0,2]],![![true,true,true],![true,false,true],![true,false,false]],
    (fun j => decodeChartSupport supportGrid310SharedP31D10N64 (by decide) (31/21:ℚ) localReplay447_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20020955763/250000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(7/8:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(6180101674739/10000000000000:ℚ),(5064751938451/7500000000000:ℚ),(1017316715621/7500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(7/8:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3764912803551/5000000000000:ℚ),(154792833587/312500000000:ℚ),(282364698057/1750000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7121851197247/10000000000000:ℚ),(1639283959007/2500000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(7/8:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3358863043827/5000000000000:ℚ),(183796387853/312500000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(7/8:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5249317581059/10000000000000:ℚ),(6614707366479/8750000000000:ℚ),(282364698057/1750000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8711550119403/10000000000000:ℚ),(844434497929/2500000000000:ℚ),(1017316715621/7500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2050406932893/2500000000000:ℚ),(2198791383689/5000000000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(7/8:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3358863043827/5000000000000:ℚ),(183796387853/312500000000:ℚ),(288928942579/5000000000000:ℚ)⟩⟩,⟨⟨(7/8:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(5662687698109/10000000000000:ℚ),(28138162527/50000000000:ℚ),(1566087749783/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(718178295591/1000000000000:ℚ),(1058091317/1953125000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7792179692861/10000000000000:ℚ),(1630149639/3125000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(7/8:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(5249317581059/10000000000000:ℚ),(46340944961/75000000000:ℚ),(561447273853/1875000000000:ℚ)⟩⟩,⟨⟨(7/8:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(139431559871/200000000000:ℚ),(28138162527/50000000000:ℚ),(128598727171/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(6699218750001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(6699218750001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(6699218750001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(6699218750001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(6699218750001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(6699218750001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(6699218750001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(6699218750001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def localReplay447_tree : ScopedClippedTree 105 14 :=
  .split 2 false
  (.split 1 false
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2639555575724948413139367065844619693684109441980023296105093277642172672574162505313698645453031588304245987126757064734059848892566478948329657275703441376974742099626672223837128833587191913334324389664696086758630477692085714987044075845058816 (-876313729642247628471/250000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2991207069622635150585550480481936166432024774364715146522643265379816418338754834448977259254357617064681924491189768277444407955568549975301414062701848640497209690747526249288515971690014550971030582099093452123869373795779424573035036206301443 (-4598061628731854691999185601/1334638375000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3046833912104749015235144737209519276576174676675637538752702174623572371517321196337735314233192114419425214673800876230842699243082854454855792231054580335167285830431613973149482336136732269148883311389374768390509009517905969002996014974370048 (-2193277134808264167/625000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(948928811/7626505000:ℚ),(-6677576189/7626505000:ℚ),(948928811/7626505000:ℚ),(0:ℚ),(-1/5:ℚ),(0:ℚ),(1016801/7626505:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 2987639681901044651213450596506121264176354348584575815322462564960740090807777567100034171390100006431356372275624843400911070047552174509886448537865801324937538447616719707033829007320243611531093721487582601645242299784922657733291385784500483 (-1312165128490930929750673707/381325250000000000000000000:ℚ) true))))
  (.split 1 false
  (.split 0 false
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2667476922426171203905933918371417419315553505956303093416034050806939144446544802923405165488084036483402859529889458296128326226760663481560558139887279363677050520199292089771573633449520005792962209598232282784050469662839536452045176046485760 (-6222455309729274700699/1750000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2703671894551235390559861119759161714089431484230987977054798463454668056027296605663014717732848740260611640989707962880941321531215468512221210720682861071024513959749958782337283170613556127754353210597341255495878321218537357052008997353029888 (-777889095862613509629/218750000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2329906634054050042592004810551359332099009054905767323916205860032922646822643491664161482519243850176528169028039333755354909130793405893382617502911323401878125191986734243048633624464894062299717623631218071552103777265861957056871389356491008 (-9487625069754145349896042923/2669276750000000000000000000:ℚ) true))))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2410461067085543560140936964884244199622474197317201674008384487781741227952676952650780901448905686519518296261529225896630110555590696750087852105628141939950772816529408765726849041147322234200473057237295041454950234489844053966700370220216579 (-12455211705798188376339/3500000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3063474306779039969844182281941885147194757882381511483863131092873132027048501977073637237122660077913249171140639729246800091279630356684711589326274229151878702154984688374011835745972689420144297458828963328573398872729497125621080940327338240 (-1357128008445904931502523/381325250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(948928811/7626505000:ℚ),(-6677576189/7626505000:ℚ),(948928811/7626505000:ℚ),(0:ℚ),(-1/5:ℚ),(0:ℚ),(1016801/7626505:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 2252551675838426989554176669867742866801616549410202972645326070287460844514602270617078442612955531755712980917038940667789399566103359635728366728643621466063001866836149833360968735111131455459845205279754698648889834636997399296920034770125059 (-352619458613303436049/100000000000000000000:ℚ) true)))
  (.split 0 false
  (.split 1 true
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2557568952171611322938882650146201164163244629262946832275580988070898038262183203208675830834717453859229001161639475927499586349980461030087017065275045626033488327582312405836606827557659132436815056891310085121871766227510702218644020538507520 (-169163626188636986527875243/47665656250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2390330696169718822235520221076322670860403444244417392980178021853397984324972706594592051901291676348459649177894831933263838120544638636815006661111841657566390980715123076229557123917923423730298574382150887238993602942462282298993958720504064 (-84728930574287913357575709/23832828125000000000000000:ℚ) true)))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2913728648952278045018289894792872691766105707886597991338238462911505401339655867506461735289751528356987491557474377465116272935551203895218742378700935906337237121281488452249741264971609648967275428691443442373213109562293113681492010375983360 (-167796854039873827707/50000000000000000000:ℚ) true)))
  (.split 0 false
  (.split 1 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2630286228208372462049918836689792411209190868823001064814461061240447524418539190430507732160795771086915397600412842510962854191267764180635529074286193814386061108165390978410774369223465039835225417944245295457535513440086731978280691387220230 (-135601201551480377321521527/38132525000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2866336804294770948936508581843184655548158266111658327863086428915553683248275028819912962113898420156367870871944421497232323672757669508576477965625429610287030574501271150542229947704574408696456293645773126202365550691229418595171393297125643 (-2517778330525038396496245073/762650500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2662762271565086467884701000586980750942104300774022356093449702320776510102261426276387661062771960622215612526371867225819338823678430041936251294771097461931392620366489106997112230792854444443217439728135348395647159998617115269147861790806273 (-19001285223889238710825330487/5338553500000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(97/600:ℚ),(-503/600:ℚ),(-503/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 2480737823792939677319738840277540610023776514558403008295074699034659746022831791445638119299678569083211719735698041958855162885000135315867960766748292991173191919424681941282064477578760720101243999871192554814167854651026124301474572513415428 (-1777992996599583070791/500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2890442483924503959324768229346038319653104960489112988535401940894486567574777911728533432956678853437835818524903887516899919263581613881182820117782429431028389629874394530618860321899091457963829044583646511615560694641211629380115911842595077 (-710906742155307190184249697/213542140000000000000000000:ℚ) true))))))))

private theorem localReplay447_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay447_model.capPower j) (localReplay447_model.caps j) (3:ℚ) := by
  decide +kernel

private def localReplay447_directCaps : Array ℕ := #[6194353393449491732918, 87941249679589815748520, 417118916166564229134463, 120052222108707596219086, 1741536852731489867586, 16362410706345230422016, 662610544004088523640091, 204976041904426902582033, 483157971031304366855736, 156992727973733916755687, 18457233027876794545900, 147917992168910677657062, 269838738581239151540665, 2184474790649852657455, 19366006394880902505722, 173415104063268474904406, 20436925754730974462681, 765575999621606763453809, 5186446806467607596035, 2478099382993852446, 563638930387565922793, 914379158639568622709, 328309693580800482032722, 101320633780230410838503, 270880151419714389145971, 2407141885659797973361, 174461281548564321193, 2115758935366052960243, 251191224439025593956298, 121958847626303517476039, 269675438288839475672235, 109786374363328601037058, 234921790214703593388879, 232904196065989801657207, 189168622988970661634242, 254630838787331401322572, 122897357643325755870, 94393088391378796015243, 13280244433486929830, 1899015418886134858541, 909340404934952226580, 534941251261426709483, 477892047995131827, 384943182409116245637956, 267793523718808848168, 482980833630136221120455, 399599982158542216769404, 253095924566423596650511, 157390881519991483160203, 445194010050771054592471, 481496554433248417458766, 451212191825888429106, 84191965733535053354, 802601456119722259373, 166023886084077882054959, 87583592154343899356557, 474274961044865249471287, 295047909008674653496414, 682201723094889839272641, 5404576894378521982116, 806479617250097615568, 165144188706446521916352, 194094011099843440333897, 138628362588557911473336, 164602464552603881512, 3022952232362576670711, 821758890844773751983758, 82672438008363729863, 76585116786519254041137, 158185243959959399423046, 233644371107295030498435, 202054077761811418843, 3594675061728750497248, 12128402127454231535232, 632143600863156063590455, 2390821556174570492751, 241979506873444359145793, 442510701480594059727, 595416817143764111000, 28616164981727333579, 45452004766278589703345, 33083715483730369396, 346766616688171015042106, 58256387124667339980402, 340166357201957749009569, 77103969396489002424599, 1668076340452803312919385, 4199292537790266411084, 152849199558813719611876, 841799668547843971700, 68968131893023539319, 81060998057483996856578, 384882167421320572325022, 55502745556509838257616, 425753360531256033745435, 439394212230402343231, 408236322169088466851106, 13249332502357813058, 29776798659758128074300, 35844209953542589859072, 414241331909343667331988, 4200715259932403843065, 1359605590301627424246, 132162222313960510901294, 441565535391278074322708]

private def localReplay447_directCoeff (j : Fin 105) (i : Fin 3) : ℤ :=
  let code := localReplay447_supportWords[j.val/16]! >>> (86*(j.val%16))
  (((code >>> (2+28*i.val)) % (2^28)):ℤ)-100000000

private def localReplay447_directUpper (j : Fin 105) (i : Fin 3) : ℕ :=
  (localReplay447_directCaps[j.val]! >>> (27*i.val)) % (2^27)

private abbrev localReplay447_directValid (j : Fin 105) : Prop :=
  (∀ i : Fin 3, (localReplay447_directCoeff j i).natAbs≤100000000 ∧
    (localReplay447_directCoeff j i).natAbs^31≤(100000000:ℕ)^10*(localReplay447_directUpper j i)^21) ∧
  localReplay447_directUpper j 0 + localReplay447_directUpper j 1 + localReplay447_directUpper j 2≤100000000

private def localReplay447_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤105) (j : Fin n) :
    Fin 105 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay447_supportThrough32 : ∀ j : Fin 32,localReplay447_directValid (localReplay447_supportIndex 0 (by decide) j) := by
  decide +kernel

private theorem localReplay447_supportThrough64 : ∀ j : Fin 32,localReplay447_directValid (localReplay447_supportIndex 32 (by decide) j) := by
  decide +kernel

private theorem localReplay447_supportThrough96 : ∀ j : Fin 32,localReplay447_directValid (localReplay447_supportIndex 64 (by decide) j) := by
  decide +kernel

private theorem localReplay447_supportThrough105 : ∀ j : Fin 9,localReplay447_directValid (localReplay447_supportIndex 96 (by decide) j) := by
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
  by_cases h96 : j.val<96
  · let offset : Fin 32 := ⟨j.val-64,by omega⟩
    have atIndex : localReplay447_supportIndex 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := localReplay447_supportThrough96 offset
    rwa [atIndex] at valid
  by_cases h105 : j.val<105
  · let offset : Fin 9 := ⟨j.val-96,by omega⟩
    have atIndex : localReplay447_supportIndex 96 (by decide) offset=j := by
      apply Fin.ext
      change 96+(j.val-96)=j.val
      omega
    have valid := localReplay447_supportThrough105 offset
    rwa [atIndex] at valid
  omega

private def localReplay447_packedTree0 : ScopedClippedTree 105 14 :=
  .split 1 false
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2639555575724948413139367065844619693684109441980023296105093277642172672574162505313698645453031588304245987126757064734059848892566478948329657275703441376974742099626672223837128833587191913334324389664696086758630477692085714987044075845058816 (-876313729642247628471/250000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2991207069622635150585550480481936166432024774364715146522643265379816418338754834448977259254357617064681924491189768277444407955568549975301414062701848640497209690747526249288515971690014550971030582099093452123869373795779424573035036206301443 (-4598061628731854691999185601/1334638375000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3046833912104749015235144737209519276576174676675637538752702174623572371517321196337735314233192114419425214673800876230842699243082854454855792231054580335167285830431613973149482336136732269148883311389374768390509009517905969002996014974370048 (-2193277134808264167/625000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(948928811/7626505000:ℚ),(-6677576189/7626505000:ℚ),(948928811/7626505000:ℚ),(0:ℚ),(-1/5:ℚ),(0:ℚ),(1016801/7626505:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 2987639681901044651213450596506121264176354348584575815322462564960740090807777567100034171390100006431356372275624843400911070047552174509886448537865801324937538447616719707033829007320243611531093721487582601645242299784922657733291385784500483 (-1312165128490930929750673707/381325250000000000000000000:ℚ) true)))

private theorem localReplay447_packedTree0OK : localReplay447_packedTree0.check localReplay447_model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 false true).bisect 2 false false)=true := by
  decide +kernel

private def localReplay447_packedTree1 : ScopedClippedTree 105 14 :=
  .split 0 false
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2667476922426171203905933918371417419315553505956303093416034050806939144446544802923405165488084036483402859529889458296128326226760663481560558139887279363677050520199292089771573633449520005792962209598232282784050469662839536452045176046485760 (-6222455309729274700699/1750000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2703671894551235390559861119759161714089431484230987977054798463454668056027296605663014717732848740260611640989707962880941321531215468512221210720682861071024513959749958782337283170613556127754353210597341255495878321218537357052008997353029888 (-777889095862613509629/218750000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2329906634054050042592004810551359332099009054905767323916205860032922646822643491664161482519243850176528169028039333755354909130793405893382617502911323401878125191986734243048633624464894062299717623631218071552103777265861957056871389356491008 (-9487625069754145349896042923/2669276750000000000000000000:ℚ) true))))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2410461067085543560140936964884244199622474197317201674008384487781741227952676952650780901448905686519518296261529225896630110555590696750087852105628141939950772816529408765726849041147322234200473057237295041454950234489844053966700370220216579 (-12455211705798188376339/3500000000000000000000:ℚ) true))

private theorem localReplay447_packedTree1OK : localReplay447_packedTree1.check localReplay447_model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 false true).bisect 2 false true).bisect 1 false false)=true := by
  decide +kernel

private def localReplay447_packedTree2 : ScopedClippedTree 105 14 :=
  .split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3063474306779039969844182281941885147194757882381511483863131092873132027048501977073637237122660077913249171140639729246800091279630356684711589326274229151878702154984688374011835745972689420144297458828963328573398872729497125621080940327338240 (-1357128008445904931502523/381325250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(948928811/7626505000:ℚ),(-6677576189/7626505000:ℚ),(948928811/7626505000:ℚ),(0:ℚ),(-1/5:ℚ),(0:ℚ),(1016801/7626505:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 2252551675838426989554176669867742866801616549410202972645326070287460844514602270617078442612955531755712980917038940667789399566103359635728366728643621466063001866836149833360968735111131455459845205279754698648889834636997399296920034770125059 (-352619458613303436049/100000000000000000000:ℚ) true))

private theorem localReplay447_packedTree2OK : localReplay447_packedTree2.check localReplay447_model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 false true).bisect 2 false true).bisect 1 false true).bisect 2 false false)=true := by
  decide +kernel

private def localReplay447_packedTree3 : ScopedClippedTree 105 14 :=
  .split 1 true
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2557568952171611322938882650146201164163244629262946832275580988070898038262183203208675830834717453859229001161639475927499586349980461030087017065275045626033488327582312405836606827557659132436815056891310085121871766227510702218644020538507520 (-169163626188636986527875243/47665656250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2390330696169718822235520221076322670860403444244417392980178021853397984324972706594592051901291676348459649177894831933263838120544638636815006661111841657566390980715123076229557123917923423730298574382150887238993602942462282298993958720504064 (-84728930574287913357575709/23832828125000000000000000:ℚ) true)))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2913728648952278045018289894792872691766105707886597991338238462911505401339655867506461735289751528356987491557474377465116272935551203895218742378700935906337237121281488452249741264971609648967275428691443442373213109562293113681492010375983360 (-167796854039873827707/50000000000000000000:ℚ) true))

private theorem localReplay447_packedTree3OK : localReplay447_packedTree3.check localReplay447_model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 false true).bisect 2 false true).bisect 1 false true).bisect 2 false true).bisect 0 false false)=true := by
  decide +kernel

private def localReplay447_packedTree4 : ScopedClippedTree 105 14 :=
  .split 1 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2630286228208372462049918836689792411209190868823001064814461061240447524418539190430507732160795771086915397600412842510962854191267764180635529074286193814386061108165390978410774369223465039835225417944245295457535513440086731978280691387220230 (-135601201551480377321521527/38132525000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2866336804294770948936508581843184655548158266111658327863086428915553683248275028819912962113898420156367870871944421497232323672757669508576477965625429610287030574501271150542229947704574408696456293645773126202365550691229418595171393297125643 (-2517778330525038396496245073/762650500000000000000000000:ℚ) true))

private theorem localReplay447_packedTree4OK : localReplay447_packedTree4.check localReplay447_model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 false true).bisect 2 false true).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 false false)=true := by
  decide +kernel

private def localReplay447_packedTree5 : ScopedClippedTree 105 14 :=
  .split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2662762271565086467884701000586980750942104300774022356093449702320776510102261426276387661062771960622215612526371867225819338823678430041936251294771097461931392620366489106997112230792854444443217439728135348395647159998617115269147861790806273 (-19001285223889238710825330487/5338553500000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(97/600:ℚ),(-503/600:ℚ),(-503/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 2480737823792939677319738840277540610023776514558403008295074699034659746022831791445638119299678569083211719735698041958855162885000135315867960766748292991173191919424681941282064477578760720101243999871192554814167854651026124301474572513415428 (-1777992996599583070791/500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(759309547/7626505000:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(0:ℚ),(-3/10:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2890442483924503959324768229346038319653104960489112988535401940894486567574777911728533432956678853437835818524903887516899919263581613881182820117782429431028389629874394530618860321899091457963829044583646511615560694641211629380115911842595077 (-710906742155307190184249697/213542140000000000000000000:ℚ) true)))

private theorem localReplay447_packedTree5OK : localReplay447_packedTree5.check localReplay447_model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 false true).bisect 2 false true).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 false true)=true := by
  decide +kernel

private def localReplay447_packedTree6 : ScopedClippedTree 105 14 :=
  .split 0 false localReplay447_packedTree4 localReplay447_packedTree5

private theorem localReplay447_packedTree6OK : localReplay447_packedTree6.check localReplay447_model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 false true).bisect 2 false true).bisect 1 false true).bisect 2 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay447_packedTree4OK,localReplay447_packedTree5OK⟩

private def localReplay447_packedTree7 : ScopedClippedTree 105 14 :=
  .split 0 false localReplay447_packedTree3 localReplay447_packedTree6

private theorem localReplay447_packedTree7OK : localReplay447_packedTree7.check localReplay447_model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 false true).bisect 2 false true).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay447_packedTree3OK,localReplay447_packedTree6OK⟩

private def localReplay447_packedTree8 : ScopedClippedTree 105 14 :=
  .split 2 false localReplay447_packedTree2 localReplay447_packedTree7

private theorem localReplay447_packedTree8OK : localReplay447_packedTree8.check localReplay447_model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 false true).bisect 2 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay447_packedTree2OK,localReplay447_packedTree7OK⟩

private def localReplay447_packedTree9 : ScopedClippedTree 105 14 :=
  .split 1 false localReplay447_packedTree1 localReplay447_packedTree8

private theorem localReplay447_packedTree9OK : localReplay447_packedTree9.check localReplay447_model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay447_packedTree1OK,localReplay447_packedTree8OK⟩

private def localReplay447_packedTree10 : ScopedClippedTree 105 14 :=
  .split 2 false localReplay447_packedTree0 localReplay447_packedTree9

private theorem localReplay447_packedTree10OK : localReplay447_packedTree10.check localReplay447_model (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay447_packedTree0OK,localReplay447_packedTree9OK⟩

private theorem localReplay447_tree_checked : localReplay447_tree.check localReplay447_model (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 false true)=true := by
  rw [show localReplay447_tree=localReplay447_packedTree10 from rfl]
  exact localReplay447_packedTree10OK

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

private theorem localReplay447_numeric300Collision68ScopedP3D1To31D10FloorShortPairMassPairDeficitRow63D1000DirectSupportTffGrouped4Support16 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay447_model.core.parameters p X localReplay447_model.core.orders localReplay447_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay447_model.core.signs i (localReplay447_model.core.orders i 0))
    (bank : localReplay447_tree.BanksSound localReplay447_model p X (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 false true))
    (ranges : (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 false true).Contains X localReplay447_model.core.orders localReplay447_model.core.signs) : False := by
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

theorem exclude300Collision68ScopedP3D1To31D10FloorShortPairMassPairDeficitRow63D1000DirectSupportTffGrouped4Support16 {p : ℝ} (P : PairSignMatrix) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ))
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
    (region : (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 false true).Contains (pairOrbitRow P) localReplay447_model.core.orders localReplay447_model.core.signs) : False := by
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
  apply localReplay447_numeric300Collision68ScopedP3D1To31D10FloorShortPairMassPairDeficitRow63D1000DirectSupportTffGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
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
                · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(97/600:ℚ),(-503/600:ℚ),(-503/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(97/600:ℚ),(-503/600:ℚ),(-503/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=asRow (rowForm 0 - (fun j => ((503/600:ℚ) : ℚ)*sumRowForm j)) := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact (by simp only [rowOk,asRow_eval,asRow_bound,dot_sub,dot_mul_const,sumRowForm,dot_add,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (by simpa only [Fin.sum_univ_three] using massCap 0))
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
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000

theorem exclude300Collision68ScopedP3D1To31D10FloorShortPairMassPairDeficitRow63D1000DirectSupportCover {p : ℝ} (P : PairSignMatrix) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ))
    (ordered : OrderedChart p (((27331/25000:ℚ):ℚ):ℝ) (((2525301/1000000:ℚ):ℚ):ℝ)
      (((693361/1000000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,false,true],![true,false,false]])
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
    (region : (tailRatioRanges (1:ℚ)).Contains (pairOrbitRow P) ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,false,true],![true,false,false]]) : False := by
  rcases (tailRatioRanges (1:ℚ)).covers_bisection region 1 false with region | region
  · rcases ((tailRatioRanges (1:ℚ)).bisect 1 false false).covers_bisection region 0 false with region | region
    · exact exclude300Collision68ScopedP3D1To31D10FloorShortPairMassPairDeficitRow63D1000DirectSupportTeaGrouped4Support16 P hL hU ordered floor pairFloor0 pairFloor1 pairFloor2 massCap region
    · exact exclude300Collision68ScopedP3D1To31D10FloorShortPairMassPairDeficitRow63D1000DirectSupportTebGrouped4Support16 P hL hU ordered floor pairFloor0 pairFloor1 pairFloor2 massCap region
  · rcases ((tailRatioRanges (1:ℚ)).bisect 1 false true).covers_bisection region 1 false with region | region
    · exact exclude300Collision68ScopedP3D1To31D10FloorShortPairMassPairDeficitRow63D1000DirectSupportTfeGrouped4Support16 P hL hU ordered floor pairFloor0 pairFloor1 pairFloor2 massCap region
    · exact exclude300Collision68ScopedP3D1To31D10FloorShortPairMassPairDeficitRow63D1000DirectSupportTffGrouped4Support16 P hL hU ordered floor pairFloor0 pairFloor1 pairFloor2 massCap region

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

private def localReplay463_supportWords : Array ℕ := #[435244727425912852940393018035845834546170737449975355004260440904027648467807894798171839924197784424580981495172065419465539696710315302856565428105061179548641695703486757604782605124203537997216842991185339918337358512503644131128281575885726343202503294378257524136517417053208451563554873551456445982451876389915790030221344944007981899017602652006457918506408839586549897394108097949950577431180598441497163,
  913992478098704231156235004226317102781933499978191461637727532385285124326425405175462046967002202469659094629048018470649633695755779804865510166213161029958703432425499873928032997764493388865541553020201702675461543213962423468333950496710108571868879043860744052943875701031706749979914032835865754810023480804943296034068646260514282244985804086064704888826717493493278412486547865498649627163444133961095325,
  614888041526932084641755478630549709584784013428190999274987442166743527669931008064868254129860264317945819929042490231680533518227932470571633274051095628529637787178394953503561250261932214084913537875490147002697989132614416757257391521545784365069338219414201227622700830743660372199319318436694383648089004146346342377216846794399213006538133216240922337884663505617589304938920836936885922604418613902867499,
  596527958921361653594911499895470889333584227373960225380154819291323772414243378456765027286734655485763990309664304931989713568157169648969973807948107348467751046658978637311591161281500493879033303727927618128676180423812318255841019018945713918820678792919986551651909289645542130041385902722690358581199607181727521129472930656490829463232897526892700858910871861943240572981203120624052710348715297629873096,
  614287139332700085101571296061727737446004426725938884211719004617702170456446959450764486996229548719814561347508258127035335161513643261509683635594468811775419394326034402622673989149829068720757437301167619702634127277189511399773726915275065551905159775958106195095149406067848164688394330284831113296548726472384493367833194028067423332895877305520294560715468586172632500486251098548356361560705613302451103,
  755486990273466850699340069205065814963825114193828667127059309309511084153192535492089952811914709299993218148657638781179253934761699680833140662278633373848340494559337014383540145142930536489285647038968]

private def localReplay463_model : ClippedChartReplay 64 88 24 0 where
  core := ⟨⟨(27331/25000:ℚ),(2525301/1000000:ℚ),(693361/1000000:ℚ),(51984209979/200000000000:ℚ),(14586281633/80000000000:ℚ)⟩,![![0,1,2],![0,2,1],![1,2,0]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP31D10N64 (by decide) (31/21:ℚ) localReplay463_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(51814396473/2500000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20020955763/250000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20020955763/250000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(9703209677687/10000000000000:ℚ),(348604718787/2500000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(10772173450161/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(5/8:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8191850494029/10000000000000:ℚ),(138035538827/312500000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(5/8:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8980833331541/10000000000000:ℚ),(35489644593/125000000000:ℚ),(661938628003/6250000000000:ℚ)⟩⟩,⟨⟨(5/8:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2076906325299/2500000000000:ℚ),(489538051999/1250000000000:ℚ),(1017316715621/7500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(9434026652953/10000000000000:ℚ),(617787743521/2500000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(51814396473/2500000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8711550119403/10000000000000:ℚ),(844434497929/2500000000000:ℚ),(1017316715621/7500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9434026652953/10000000000000:ℚ),(617787743521/2500000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9703209677687/10000000000000:ℚ),(348604718787/2500000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7792179692861/10000000000000:ℚ),(1630149639/3125000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(718178295591/1000000000000:ℚ),(1058091317/1953125000:ℚ),(40038613721/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3717114388807/5000000000000:ℚ),(645622715167/1250000000000:ℚ),(128598727171/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6125338482173/10000000000000:ℚ),(645622715167/1250000000000:ℚ),(1566087749783/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(718178295591/1000000000000:ℚ),(1058091317/1953125000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(3/8:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(385181622357/400000000000:ℚ),(422273837549/2500000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(3/8:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1226235697303/1250000000000:ℚ),(4838576361/50000000000:ℚ),(83550496187/1875000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5781194206019/10000000000000:ℚ),(5463659407171/7500000000000:ℚ),(1017316715621/7500000000000:ℚ)⟩⟩,⟨⟨(3/8:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(9489857876213/10000000000000:ℚ),(113820154881/625000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2050406932893/2500000000000:ℚ),(2198791383689/5000000000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7121851197247/10000000000000:ℚ),(1639283959007/2500000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(2441406250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(527343750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(527343750001/10000000000000:ℚ),(527343750001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(527343750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(527343750001/10000000000000:ℚ),(527343750001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(527343750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(527343750001/10000000000000:ℚ),(527343750001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def localReplay463_tree : ScopedClippedTree 88 24 :=
  .split 1 false
  (.split 2 false
  (.split 1 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1928263108480141054460514791982626667886945266615161737385542787453634981087036164713414042922162053949402961941001635369272621601007370754341087400956902041288473281121837662659374210937931677853987017914777664822142632488724732113954864593916034 (-35708592778106588625710097/10034875000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2264131464309063906993358089205366849428145340014943082309818871532482233700888228555010335502741307466730725190874936811703813633806861428035662009667504545366489091814519242000638901317170014062592547081006578780433506182809749238176162012811394 (-1779622846348986984831/500000000000000000000:ℚ) true)))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2899886606350629019055794851633285675450899818999416083237278809161780868700970480685382894117241845059498194679631344799564294298954130159631773044382390469236149320228144501167526835320617913752895976232832653196972464818929302197906065905680514 (-33399942769629873/10000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 true
  (.split 0 false
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 899097224700105418879984065786915045700713175041175455310364948543746369230811299580556961015059143768676735010909492517669963065997126243391207342184192112815969556298732169035094680147901824558923437262564788053376661203604009790670674399817858 (-2711988769836947974085850147/762650500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 759893098612304873559569347644796915417615716566326553565082546652782115895852606302367478017878169915377344290951127218929253662959415829306072164634109386818615752652622072582146783446379841894671902251504614112273775259071130570222734402809986 (-271439003847527914178844257/76265050000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 571117286226867728688108895851534994197497534067523938582196481053658150829725519371488524149015323808304172037247242867905380188924642306431332113535756649682065572703333517651321949906050122922568733541091543050620711116077162812626296139559176 (-2711098657811734394032251213/762650500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1633697241503347927060052854568996032463528570276005261959028871038868093818938907194239464879122013219873611364757827848962503179037145030960670984922984551063938923105001948240461326124286595536066075354683038006241328488502741216680016724160642 (-2687274850760518416097772539/762650500000000000000000000:ℚ) true))))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2911342541662561838699120031726524806647847640557055176643432821888273260861089539455985811648461561189374496572301990214429287656807111921544804510454587919050747703290031953705451326469489884930258111530210857954454366100703433266936877781721217 (-838297194103140741/250000000000000000:ℚ) true)))
  (.split 0 false
  (.split 1 true
  (.split 2 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 764041958029987799508240460118368810026863757708142056330246785532657438895446628272023535624264637690525454126389888957096355887011848975754063634055205543487467080477165626349027744442504908161965256651434568564904167597870949590123258602901634 (-67803864466890223361637189/19066262500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 510425904454462140492711768710372273377032243725706555074786440705027671010723485746925802928780616114412097791182112758013790862903359930822775628013797770840309824451380907111604545757262612505521666706797727049317039941139881956737446787666050 (-1778252907258157149183/500000000000000000000:ℚ) true)))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2846786394353017939469866940448038845802672640289202736752781902829406267625972616449380574986006984202317321838854949717301736229172514355930784864625110736078644583703511663151882480744068833577678925479640748569682140343976163026049152414826625 (-819708793110668307/250000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 523511205558773086005215862019778968742566188324155621323334304531924713257054315073975180670232333828261565636178849134766029916265276286776817053655204664986401882645828895914578065047952512218495294622091340816294121363720170250401590216274194 (-2699347497696759029264174649/762650500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1134015827195728300319047561711774478900847811372259280024214465484116840165210157676284880872053069505656798407696421484702049867797679398323138289867975072719748710884757500382052387597741281096451458904088396793019019917080261017739718720598146 (-2690977634325383392833419937/762650500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 985118309548511143318280586412127658013125682090666806855190644362552405525334431487711468618788703321645286884902624868301706783725206958936605531429171188900832192240025125462349945114168887859124944732607129036811345627504265359254167802081557 (-1354569529278469376463925473/381325250000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1351643538952815590073215079036271349005266032494594217158283051251377951357643905910465722583227628427917044182481126547219275600166109172323247171550211031154377731647077633317559346449924101112020639025053357363799647071787015008481293315502357 (-337423197561965507599284999/95331312500000000000000000:ℚ) true))))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2637006362550940714739068507470908256113676201165748530956726107059198151584482174706163924596063583043337814773357685968617783368128022842549756419552862496200167098584594687192141176986622268940310571311206973981218628669955202904090124046626945 (-13729052356545174621/4000000000000000000:ℚ) true))))))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-259498277/305060200:ℚ),(45561923/305060200:ℚ),(45561923/305060200:ℚ),(-1/10:ℚ),(0:ℚ),(0:ℚ),(-46699/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2653082163940672433995126737189442859306291624319435605567925137919338415190931667083261334206614032464320288219967301885912687417222491360762602592501283577994423783978113654944347136730379740172541082486358056738799150284891959591500571920838786 (-2688828896493466453340919051/762650500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3033126870748434579941158272067291798047135926359169276368069457820136309133260397876706575643024031522886012856421691933514428429039121161907034775587362771490326484023349504438679390861200037249247819323557792428166489324339780903695116702359682 (-2690919580819318725630193771/762650500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2960758232888173851706072726016954906900351166508552291006800121427508872336627106478159197618778153083001770201128771914915432732424296884522482935522556723783170793431080256578423463299888098333836862346575040319071653726498581076438793051689090 (-135648987940576976971238223/38132525000000000000000000:ℚ) true))))

private theorem localReplay463_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay463_model.capPower j) (localReplay463_model.caps j) (3:ℚ) := by
  decide +kernel

private def localReplay463_directCaps : Array ℕ := #[6917857828423106069, 19540411315709231173774, 11711245629012565466503, 32191912777745503848, 234001787869019460313956, 778546274840471746163, 12629157215416937420, 14427060099408915945029, 9761137869000528410660, 9278184909004758629, 11190070971022258328329, 288244600241892284556505, 6608726211935928836288, 5300867074514419351848, 53287113325299512343007, 292058338938233706406212, 640400181091370007449471, 22578184247232505721019, 648800584766254620233724, 55996509645347222285210, 265442243977547474895065, 4401782247073520952365, 17113951611150324506, 9872212870510490928, 13302421324175669213593, 7968682187419871112896, 751505372747571340696170, 8987293345749618531458, 835645043024020546710087, 9368635034257136492906, 9373054875443506011116, 624083623021838270860976, 1797549621781189375304, 71123637547318023659301, 462557459018234639586, 3726254417773786655591, 37453077091588502289, 10174164687556111464769, 167044274953939504684936, 755649887218271042619133, 149852966426808466714194, 739441343444378665008017, 44750734822228643880, 64824453025435744172442, 1106524290390780681383650, 6982200718385784812580, 82416104671528320464, 51341337834888068621, 63816253231637652221295, 84443027780322421005959, 22673192186282686674425, 1213952236767028702248643, 54187651219076357956, 97415178094973813500099, 17483856462543749294592, 11426319020068441162403, 118274356378851905989856, 72687101734574086223115, 1226439241006822066177948, 716541225259357115648325, 821383060757775383428247, 41629006030467297543432, 822493660954578797802185, 9703798030704384518339, 677882395001940572215, 935870615171732921234730, 81335823606270737156, 23244602030592556481526, 46576354907680418586502, 28781874721309870308332, 20513879657002150978939, 16718813906538515413518, 12211157193245042495577, 932064388885379532657793, 10817989874965001360262, 13751285469731764212196, 511710059912408585382331, 420188088591403350919, 242129638867323712915635, 3874932027386305370, 4136029216467658475499, 807063451343221225053567, 1424897292437933931, 135109388001558835747, 381299081905572983007199, 312452284191424698423873, 470058744294040282, 804415118196195648951229]

private def localReplay463_directCoeff (j : Fin 88) (i : Fin 3) : ℤ :=
  let code := localReplay463_supportWords[j.val/16]! >>> (86*(j.val%16))
  (((code >>> (2+28*i.val)) % (2^28)):ℤ)-100000000

private def localReplay463_directUpper (j : Fin 88) (i : Fin 3) : ℕ :=
  (localReplay463_directCaps[j.val]! >>> (27*i.val)) % (2^27)

private abbrev localReplay463_directValid (j : Fin 88) : Prop :=
  (∀ i : Fin 3, (localReplay463_directCoeff j i).natAbs≤100000000 ∧
    (localReplay463_directCoeff j i).natAbs^31≤(100000000:ℕ)^10*(localReplay463_directUpper j i)^21) ∧
  localReplay463_directUpper j 0 + localReplay463_directUpper j 1 + localReplay463_directUpper j 2≤100000000

private def localReplay463_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤88) (j : Fin n) :
    Fin 88 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay463_supportThrough32 : ∀ j : Fin 32,localReplay463_directValid (localReplay463_supportIndex 0 (by decide) j) := by
  decide +kernel

private theorem localReplay463_supportThrough64 : ∀ j : Fin 32,localReplay463_directValid (localReplay463_supportIndex 32 (by decide) j) := by
  decide +kernel

private theorem localReplay463_supportThrough88 : ∀ j : Fin 24,localReplay463_directValid (localReplay463_supportIndex 64 (by decide) j) := by
  decide +kernel

private theorem localReplay463_support_checked : ∀ j,localReplay463_directValid j := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : localReplay463_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := localReplay463_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h64 : j.val<64
  · let offset : Fin 32 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay463_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay463_supportThrough64 offset
    rwa [atIndex] at valid
  by_cases h88 : j.val<88
  · let offset : Fin 24 := ⟨j.val-64,by omega⟩
    have atIndex : localReplay463_supportIndex 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := localReplay463_supportThrough88 offset
    rwa [atIndex] at valid
  omega

private def localReplay463_packedTree0 : ScopedClippedTree 88 24 :=
  .split 1 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1928263108480141054460514791982626667886945266615161737385542787453634981087036164713414042922162053949402961941001635369272621601007370754341087400956902041288473281121837662659374210937931677853987017914777664822142632488724732113954864593916034 (-35708592778106588625710097/10034875000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2264131464309063906993358089205366849428145340014943082309818871532482233700888228555010335502741307466730725190874936811703813633806861428035662009667504545366489091814519242000638901317170014062592547081006578780433506182809749238176162012811394 (-1779622846348986984831/500000000000000000000:ℚ) true)))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2899886606350629019055794851633285675450899818999416083237278809161780868700970480685382894117241845059498194679631344799564294298954130159631773044382390469236149320228144501167526835320617913752895976232832653196972464818929302197906065905680514 (-33399942769629873/10000000000000000:ℚ) true))

private theorem localReplay463_packedTree0OK : localReplay463_packedTree0.check localReplay463_model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  decide +kernel

private def localReplay463_packedTree1 : ScopedClippedTree 88 24 :=
  .split 0 false
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 899097224700105418879984065786915045700713175041175455310364948543746369230811299580556961015059143768676735010909492517669963065997126243391207342184192112815969556298732169035094680147901824558923437262564788053376661203604009790670674399817858 (-2711988769836947974085850147/762650500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 759893098612304873559569347644796915417615716566326553565082546652782115895852606302367478017878169915377344290951127218929253662959415829306072164634109386818615752652622072582146783446379841894671902251504614112273775259071130570222734402809986 (-271439003847527914178844257/76265050000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 571117286226867728688108895851534994197497534067523938582196481053658150829725519371488524149015323808304172037247242867905380188924642306431332113535756649682065572703333517651321949906050122922568733541091543050620711116077162812626296139559176 (-2711098657811734394032251213/762650500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1633697241503347927060052854568996032463528570276005261959028871038868093818938907194239464879122013219873611364757827848962503179037145030960670984922984551063938923105001948240461326124286595536066075354683038006241328488502741216680016724160642 (-2687274850760518416097772539/762650500000000000000000000:ℚ) true)))

private theorem localReplay463_packedTree1OK : localReplay463_packedTree1.check localReplay463_model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false true).bisect 2 false false).bisect 1 true false)=true := by
  decide +kernel

private def localReplay463_packedTree2 : ScopedClippedTree 88 24 :=
  .leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2911342541662561838699120031726524806647847640557055176643432821888273260861089539455985811648461561189374496572301990214429287656807111921544804510454587919050747703290031953705451326469489884930258111530210857954454366100703433266936877781721217 (-838297194103140741/250000000000000000:ℚ) true)

private theorem localReplay463_packedTree2OK : localReplay463_packedTree2.check localReplay463_model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false true).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def localReplay463_packedTree3 : ScopedClippedTree 88 24 :=
  .split 1 true localReplay463_packedTree1 localReplay463_packedTree2

private theorem localReplay463_packedTree3OK : localReplay463_packedTree3.check localReplay463_model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay463_packedTree1OK,localReplay463_packedTree2OK⟩

private def localReplay463_packedTree4 : ScopedClippedTree 88 24 :=
  .split 1 true
  (.split 2 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 764041958029987799508240460118368810026863757708142056330246785532657438895446628272023535624264637690525454126389888957096355887011848975754063634055205543487467080477165626349027744442504908161965256651434568564904167597870949590123258602901634 (-67803864466890223361637189/19066262500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 510425904454462140492711768710372273377032243725706555074786440705027671010723485746925802928780616114412097791182112758013790862903359930822775628013797770840309824451380907111604545757262612505521666706797727049317039941139881956737446787666050 (-1778252907258157149183/500000000000000000000:ℚ) true)))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2846786394353017939469866940448038845802672640289202736752781902829406267625972616449380574986006984202317321838854949717301736229172514355930784864625110736078644583703511663151882480744068833577678925479640748569682140343976163026049152414826625 (-819708793110668307/250000000000000000:ℚ) true))

private theorem localReplay463_packedTree4OK : localReplay463_packedTree4.check localReplay463_model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false true).bisect 2 false true).bisect 0 false false)=true := by
  decide +kernel

private def localReplay463_packedTree5 : ScopedClippedTree 88 24 :=
  .split 0 false
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 523511205558773086005215862019778968742566188324155621323334304531924713257054315073975180670232333828261565636178849134766029916265276286776817053655204664986401882645828895914578065047952512218495294622091340816294121363720170250401590216274194 (-2699347497696759029264174649/762650500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1134015827195728300319047561711774478900847811372259280024214465484116840165210157676284880872053069505656798407696421484702049867797679398323138289867975072719748710884757500382052387597741281096451458904088396793019019917080261017739718720598146 (-2690977634325383392833419937/762650500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 985118309548511143318280586412127658013125682090666806855190644362552405525334431487711468618788703321645286884902624868301706783725206958936605531429171188900832192240025125462349945114168887859124944732607129036811345627504265359254167802081557 (-1354569529278469376463925473/381325250000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1351643538952815590073215079036271349005266032494594217158283051251377951357643905910465722583227628427917044182481126547219275600166109172323247171550211031154377731647077633317559346449924101112020639025053357363799647071787015008481293315502357 (-337423197561965507599284999/95331312500000000000000000:ℚ) true)))

private theorem localReplay463_packedTree5OK : localReplay463_packedTree5.check localReplay463_model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false true).bisect 2 false true).bisect 0 false true).bisect 1 true false)=true := by
  decide +kernel

private def localReplay463_packedTree6 : ScopedClippedTree 88 24 :=
  .leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2637006362550940714739068507470908256113676201165748530956726107059198151584482174706163924596063583043337814773357685968617783368128022842549756419552862496200167098584594687192141176986622268940310571311206973981218628669955202904090124046626945 (-13729052356545174621/4000000000000000000:ℚ) true)

private theorem localReplay463_packedTree6OK : localReplay463_packedTree6.check localReplay463_model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false true).bisect 2 false true).bisect 0 false true).bisect 1 true true)=true := by
  decide +kernel

private def localReplay463_packedTree7 : ScopedClippedTree 88 24 :=
  .split 1 true localReplay463_packedTree5 localReplay463_packedTree6

private theorem localReplay463_packedTree7OK : localReplay463_packedTree7.check localReplay463_model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false true).bisect 2 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay463_packedTree5OK,localReplay463_packedTree6OK⟩

private def localReplay463_packedTree8 : ScopedClippedTree 88 24 :=
  .split 0 false localReplay463_packedTree4 localReplay463_packedTree7

private theorem localReplay463_packedTree8OK : localReplay463_packedTree8.check localReplay463_model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay463_packedTree4OK,localReplay463_packedTree7OK⟩

private def localReplay463_packedTree9 : ScopedClippedTree 88 24 :=
  .split 2 false localReplay463_packedTree3 localReplay463_packedTree8

private theorem localReplay463_packedTree9OK : localReplay463_packedTree9.check localReplay463_model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay463_packedTree3OK,localReplay463_packedTree8OK⟩

private def localReplay463_packedTree10 : ScopedClippedTree 88 24 :=
  .split 2 false localReplay463_packedTree0 localReplay463_packedTree9

private theorem localReplay463_packedTree10OK : localReplay463_packedTree10.check localReplay463_model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay463_packedTree0OK,localReplay463_packedTree9OK⟩

private def localReplay463_packedTree11 : ScopedClippedTree 88 24 :=
  .split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-259498277/305060200:ℚ),(45561923/305060200:ℚ),(45561923/305060200:ℚ),(-1/10:ℚ),(0:ℚ),(0:ℚ),(-46699/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2653082163940672433995126737189442859306291624319435605567925137919338415190931667083261334206614032464320288219967301885912687417222491360762602592501283577994423783978113654944347136730379740172541082486358056738799150284891959591500571920838786 (-2688828896493466453340919051/762650500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3033126870748434579941158272067291798047135926359169276368069457820136309133260397876706575643024031522886012856421691933514428429039121161907034775587362771490326484023349504438679390861200037249247819323557792428166489324339780903695116702359682 (-2690919580819318725630193771/762650500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2960758232888173851706072726016954906900351166508552291006800121427508872336627106478159197618778153083001770201128771914915432732424296884522482935522556723783170793431080256578423463299888098333836862346575040319071653726498581076438793051689090 (-135648987940576976971238223/38132525000000000000000000:ℚ) true)))

private theorem localReplay463_packedTree11OK : localReplay463_packedTree11.check localReplay463_model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true)=true := by
  decide +kernel

private def localReplay463_packedTree12 : ScopedClippedTree 88 24 :=
  .split 1 false localReplay463_packedTree10 localReplay463_packedTree11

private theorem localReplay463_packedTree12OK : localReplay463_packedTree12.check localReplay463_model ((tailRatioRanges (1:ℚ)).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay463_packedTree10OK,localReplay463_packedTree11OK⟩

private theorem localReplay463_tree_checked : localReplay463_tree.check localReplay463_model ((tailRatioRanges (1:ℚ)).bisect 0 false false)=true := by
  rw [show localReplay463_tree=localReplay463_packedTree12 from rfl]
  exact localReplay463_packedTree12OK

private theorem localReplay463_scoped_sound_of_rows {n ns nc : ℕ} {M : ClippedChartReplay n ns nc 0}
    {p : ℝ} {a : ℚ} {X : Matrix3} (base : ClippedRowsHold M p a X) {R : RatioRanges}
    (hR : R.Contains X M.core.orders M.core.signs) (localReplay463_tree : ScopedClippedTree ns nc)
    (banks : localReplay463_tree.BanksSound M p X R) (checking : localReplay463_tree.check M R=true) : False := by
  induction localReplay463_tree generalizing R with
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

private theorem localReplay463_numeric300Collision219ScopedP3D1To31D10FloorShortPairMassPairDeficitRow63D1000DirectSupportTaGrouped4Support16 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay463_model.core.parameters p X localReplay463_model.core.orders localReplay463_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay463_model.core.signs i (localReplay463_model.core.orders i 0))
    (bank : localReplay463_tree.BanksSound localReplay463_model p X ((tailRatioRanges (1:ℚ)).bisect 0 false false))
    (ranges : ((tailRatioRanges (1:ℚ)).bisect 0 false false).Contains X localReplay463_model.core.orders localReplay463_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(3 : ℝ) by norm_num).trans_le hL
  have hCore : ClippedRowsHold localReplay463_model p (3:ℚ) X := by
    refine ⟨chart,by norm_num,(by simpa using hL),localReplay463_cap_checked,mainPos,fun j => Fin.elim0 j,?_,?_⟩
    · simp only [localReplay463_model,asRow,Row.eval]
      simp
    · intro j
      apply lpSupportRow_of_norm_support
      intro x
      have h := localReplay463_support_checked j
      have power (i : Fin 3) :
          (localReplay463_directCoeff j i).natAbs^31 * (100000000:ℕ)^21 ≤
            (localReplay463_directUpper j i)^21 * (100000000:ℕ)^31 := by
        have H := Nat.mul_le_mul_right ((100000000:ℕ)^21) (h.1 i).2
        convert H using 1
        rw [show (31:ℕ)=10+21 from rfl,pow_add]
        ac_rfl
      have bound := integer_support_interval (b := (31/10:ℝ)) (m := 31) (n := 21) (D := 100000000)
        (by norm_num) (by norm_num) pPositive (by norm_num) hU (by norm_num)
        (localReplay463_directCoeff j) (localReplay463_directUpper j) (fun i => (h.1 i).1) power h.2 x
      change (∑ i : Fin 3, (((localReplay463_directCoeff j i : ℚ)/100000000 : ℚ) : ℝ)*x i) ≤ lpNorm p x
      norm_num only [Nat.cast_ofNat] at bound
      simpa only [Rat.cast_div,Rat.cast_intCast,Rat.cast_ofNat] using bound
  exact localReplay463_scoped_sound_of_rows hCore ranges localReplay463_tree bank localReplay463_tree_checked

theorem exclude300Collision219ScopedP3D1To31D10FloorShortPairMassPairDeficitRow63D1000DirectSupportTaGrouped4Support16 {p : ℝ} (P : PairSignMatrix) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ))
    (ordered : OrderedChart p (localReplay463_model.core.parameters.k:ℝ) (localReplay463_model.core.parameters.A:ℝ)
      (localReplay463_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay463_model.core.orders localReplay463_model.core.signs)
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
    (region : ((tailRatioRanges (1:ℚ)).bisect 0 false false).Contains (pairOrbitRow P) localReplay463_model.core.orders localReplay463_model.core.signs) : False := by
  have hA : (localReplay463_model.core.parameters.A:ℝ)<3 := by
    change (((2525301/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<localReplay463_model.core.parameters.k := by
    change (1:ℝ)<(((27331/25000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<localReplay463_model.core.parameters.d := by
    change (0:ℝ)<(((693361/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay463_model.core.parameters.firstTail:ℝ)=(251984209979/200000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)=(251984209979/200000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay463_model.core.parameters.firstTail:ℝ)+(localReplay463_model.core.parameters.secondTail:ℝ)=(576899828123/400000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)+(((14586281633/80000000000:ℚ):ℚ):ℝ)=(576899828123/400000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (3 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(251984209979/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(3:ℚ)) ⟨251984209979, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(576899828123/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(3:ℚ)) ⟨576899828123, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay463_model.core.signs i (localReplay463_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply localReplay463_numeric300Collision219ScopedP3D1To31D10FloorShortPairMassPairDeficitRow63D1000DirectSupportTaGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  constructor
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
      · exact fun _ j => Fin.elim0 j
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
        · exact fun _ j => Fin.elim0 j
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
          · exact fun _ j => Fin.elim0 j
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
          · exact fun _ j => Fin.elim0 j
  · constructor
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

private def localReplay464_supportWords : Array ℕ := #[896369542289109587557778890359009499048089704684759722347521396350467788120485128886413872849975775287159533100034955565925479922244731592524302451158572703355024826950936533265465276163995277691474668045968393121800691045867738341468631671411009307105048634810876224026681999178014743235510212093606361647106746773585855311489145077290744076548475741573272636587355574693878754262660528312076806808018156012389539,
  572212595964349267378144172534951001949141930572997869232358087417858527266084041116831531226093970494606335084257775333602044239033384721790808110446311812216742020049258713017667965857783482371054455772798212935440731330045184592260456160885782876253802225194732924703080024680403230090190939199374108829077552769821109664120989912880482143040772140302571997808173750401061178405078958116321168410208802325794285,
  919276872258381992084162044060330037661992674874323694602527293842655062764828430648863258301962887747486981958574142035522470766664061411961526517751892534382943107317945684162093270913889577549696781780965559828784278551633997242329146522004706587248912566705353320347104412204909985654933219673316530866260826083841919843184049648441301305324424547704235831159205179436343808501279146865024365367632811284258422,
  819782107927121795111931025915070273814095735339368947912843006743448015509091476786977650211585111875978120201614402809664048047356618284375552844819673644533364971908425187682878474093882974825897158592528128123137689384045844758049880103677979218375423391814052075453686870556969129017692950762752869328780859542573297423106747030534456985621690050014793534332771550761289457758498709675605978092269022998147828,
  885210424404387152686816904511689909341320449742398833154854269913977755328610103265336119342159880014259093473448963464832116065557642146860481473715666162051289795593264109683206171489397678336531123812892247763451011589272403104671314629214459964510382024258031404204343378752451028910443968426446216794138336596689745976282693725649907817195719308434179733521139137481831361946739487238730285419300290214573547,
  788188313500218265224940351264690077973296381771784873782184492940869239211878160097422108213568774583690830667271292783410574568786022443118672819099264586234315696978827875805178608079003555527841104892241936125497622746046784726804898265934513863920148271918575549604091527858850601497835708575412802888269301658165152687692851974039332372526346811962275829239555476234470230649094188137292359708765112979169059,
  10044736875734285315136577840701671907522586331534338913430101844610244140547947255147126042682749362393]

private def localReplay464_model : ClippedChartReplay 64 100 35 0 where
  core := ⟨⟨(27331/25000:ℚ),(2525301/1000000:ℚ),(693361/1000000:ℚ),(51984209979/200000000000:ℚ),(14586281633/80000000000:ℚ)⟩,![![0,1,2],![0,2,1],![1,2,0]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP31D10N64 (by decide) (31/21:ℚ) localReplay464_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8711550119403/10000000000000:ℚ),(844434497929/2500000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20020955763/250000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3717114388807/5000000000000:ℚ),(645622715167/1250000000000:ℚ),(128598727171/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(9/16:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1151302777819/1250000000000:ℚ),(75042114913/312500000000:ℚ),(361077389001/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20020955763/250000000000:ℚ),(47928875693/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(345247939397/2500000000000:ℚ),(-242147887841/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7121851197247/10000000000000:ℚ),(1639283959007/2500000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2050406932893/2500000000000:ℚ),(2198791383689/5000000000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9434026652953/10000000000000:ℚ),(345247939397/2500000000000:ℚ),(323825459207/2500000000000:ℚ)⟩⟩,⟨⟨(9/16:ℚ),(5/8:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8813962859141/10000000000000:ℚ),(38827054041/125000000000:ℚ),(361077389001/5000000000000:ℚ)⟩⟩,⟨⟨(9/16:ℚ),(5/8:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8937065861941/10000000000000:ℚ),(7272998797/25000000000:ℚ),(348767088721/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(51814396473/2500000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9434026652953/10000000000000:ℚ),(617787743521/2500000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9703209677687/10000000000000:ℚ),(348604718787/2500000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(5/8:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2273942390609/2500000000000:ℚ),(331909199751/1250000000000:ℚ),(348767088721/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(10772173450161/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(5/8:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4239187187457/5000000000000:ℚ),(230539936523/625000000000:ℚ),(40038613721/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2050406932893/2500000000000:ℚ),(2198791383689/5000000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(526921343293/625000000000:ℚ),(2084234503131/5000000000000:ℚ),(128598727171/2500000000000:ℚ)⟩⟩,⟨⟨(5/8:ℚ),(11/16:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8475358623391/10000000000000:ℚ),(11399784689/31250000000:ℚ),(348767088721/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20020955763/250000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7792179692861/10000000000000:ℚ),(145880382319/312500000000:ℚ),(161476910049/1250000000000:ℚ)⟩⟩,⟨⟨(5/8:ℚ),(11/16:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8625986399129/10000000000000:ℚ),(107151129811/312500000000:ℚ),(335073654563/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5781194206019/10000000000000:ℚ),(145880382319/312500000000:ℚ),(15520036183/39062500000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7121851197247/10000000000000:ℚ),(2084234503131/5000000000000:ℚ),(1566087749783/5000000000000:ℚ)⟩⟩,⟨⟨(11/16:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4053172657281/5000000000000:ℚ),(261542358219/625000000000:ℚ),(335073654563/5000000000000:ℚ)⟩⟩,⟨⟨(11/16:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4141761126051/5000000000000:ℚ),(15423600839/39062500000:ℚ),(40038613721/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7792179692861/10000000000000:ℚ),(792989072797/2500000000000:ℚ),(697007805853/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(5781194206019/10000000000000:ℚ),(1463317568411/2500000000000:ℚ),(697007805853/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6125338482173/10000000000000:ℚ),(645622715167/1250000000000:ℚ),(1566087749783/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(718178295591/1000000000000:ℚ),(1058091317/1953125000:ℚ),(40038613721/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(7/8:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(309979415097/400000000000:ℚ),(587791367159/1250000000000:ℚ),(288928942579/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(7/8:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3764912803551/5000000000000:ℚ),(154792833587/312500000000:ℚ),(40038613721/625000000000:ℚ)⟩⟩,⟨⟨(7/8:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3358863043827/5000000000000:ℚ),(183796387853/312500000000:ℚ),(288928942579/5000000000000:ℚ)⟩⟩,⟨⟨(7/8:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(139431559871/200000000000:ℚ),(28138162527/50000000000:ℚ),(128598727171/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1779785156251/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1779785156251/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1779785156251/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1779785156251/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1779785156251/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1779785156251/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(2441406250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(2441406250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3249511718751/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(3249511718751/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩],![⟨(2441406250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3249511718751/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2441406250001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(3249511718751/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(3249511718751/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(3249511718751/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(3249511718751/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(3249511718751/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def localReplay464_tree : ScopedClippedTree 100 35 :=
  .split 2 false
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2153421509037361416937506856566966441760630563978391413292639727027775480091069452162742069734158458616209425833011829762132478829405673373779511294875523603597616493157804097981281879011404414180493242385172191419825602029827048547734634601791618 (-1348008567918104622146143443/381325250000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2637226954012784228918870732164302986493657489603283639939467079109582503055060118529311176501856137391523748827291762651909543613504184246881620271311623905929321437731167857180194077962106106860194625043281427407983282230243163728139093246701697 (-84319269174913047355551639/23832828125000000000000000:ℚ) true)))
  (.split 0 false
  (.split 0 false
  (.split 1 true
  (.split 0 false
  (.split 1 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1301780621915436462676877709625565325271467513390463473837285362783492220862965691259560411267885625245070898601142590194769033783309305519419893013579740493335859494379388613559553325289007177676147001231537278795231955895457470157790532522737793 (-355917210921045920373/100000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 916080501179062588712901289881594920277083703831039070069839575522871017058938596914938661469861539988626477862822281046604792668910143471598066076143007195483080051221807573344632645330943319723564917284073155269135621917000892664027901878788225 (-269508179605883508202545327/76265050000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1482957346258940495196015339757119343727187677137343192483735542894824607027878437399783396596336321621011118773560142515205452131363365441753148703850369790624518852254362767936329805356948677456271307794486162709556250210632623524747840053022985 (-678138290043472598263851261/190662625000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1022507950228179104151262054612288529402170316427092722979176412960847898232313972368320296977472739287168856136639886895197866203928633460742831665763908227588990433903928921334375747715369879356431882568124014866648239680374524592557039218532481 (-887158223498266030221/250000000000000000000:ℚ) true))))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1898263737593545424690319308160822791883687858435965466114486882214363316929573104339983744347731238540277747470485346118678335456390320520408147054714100735224070784937803977536965367545239245666035445586897612571652396801959645721915972140556417 (-1335899280266611827090117801/381325250000000000000000000:ℚ) true)))
  (.split 2 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1409192540782932305077918000773615182579234274977426510083368982870833776504682129853807901664184240519356768688905210628798409882710758929239868305503646844973572890971452853342664167261650702851044383394785488663567284135611667229807304668033296 (-2698290677086395729722142777/762650500000000000000000000:ℚ) true))
  (.split 0 false
  (.split 1 true
  (.split 2 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1541962814350944891554851796877355571360353592643899277091739847314800707568324264903456039949941385367471966644313706919126283691567149032273766817379653308550930696875744100279651907103582205594555580962472284530406442468741455492924129327481107 (-339026233643412137939171673/95331312500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1985015621195636381679196637387965738052377464123890856654408719205935034993461292096774652748450676388057735975317936617492771783394191900294582322501489917965431719984332062392269125339184510878435091227538212565500197087337354422808483650965782 (-1776730717642524240387/500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2205820746017715777268514338705241956173094901392996996449082203828833270901375389530880068649221917476318377912415188468389287639266072069268044798569079279168633203947898319396944366711732192902333717374968286830281431447936247565574840268730643 (-882649757587587051969/250000000000000000000:ℚ) true))))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1484027640716211922483358485808856223709648786564683829518309625537190204348386622176996470223626361790828922792714136804139359487537818283234841974088167855935937074284880097769991742411210405367547009804378905478191293144211883331671967439741057 (-2671242114068085357387164733/762650500000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1447688941623801295972341373699857557580207887752209637611175118643538326740985687178900410706073815792926913957527708534926570033853653219221861456778936715459604840101041070772919405001268092242533732109355356046493471717884462347077655251439897 (-2710880714609687370382314753/762650500000000000000000000:ℚ) true))
  (.split 1 true
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2391017319327785811121744257436600496539308262639948462592468870504422197187527880607606094266680163362139762206910063739403265760841730160616671816082117870252475722768424862949155042527485075622862942668678723667345982833969182445516092678942849 (-2707408776953860715012718831/762650500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2336712072096882191798823135481974639142902375275210330679464712756408347128539652720945262126327600338699685595291995201544033220952788376967901948452254738853541931602260585442349737709773592470467802640403367317193819244708324437706382085533825 (-442068160296199143057/125000000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1029669267494434791803342631041984658523927230529606427921265525602912273475130903161113877640575204499383287273352709168491305898644199300929666280174215120615285030595341610070389155748793237193537889871528572399287683656901421327887352794034305 (-220090934632477146531/62500000000000000000:ℚ) true)))))))
  (.split 2 false
  (.split 2 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2742111929832601396613109308311029392236941010883390031091310342800857480002989874199021413191559065079490573687813431646403713646280105544301720620575792871322986151842047718170362599009813122307386918820642660766248250723829609507694483901141278 (-1344021557091196498970701809/381325250000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2896359799748126104137526699540223593791556303507378703193135629085268224065814506220856744287441442990403205845542190041287366910140161453885643307172060445124598178973144500948287430110027593066184645975580192211047629581995871507873993821790494 (-1357186726420024327530822819/381325250000000000000000000:ℚ) true)))
  (.split 2 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2591752658396426632498246475625569058404488109011877719615869035301245747769230272182620748905997720095131632466184840199981792506765224494084876786636334354063882338003577743900506477160921560170231889095501019070369001080863256711232554400436510 (-1341660278087170684914885009/381325250000000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3033645022354346014042753512986122154750774265439343564092912087768902226799737942977929223554857227744104185414470910482388472558577421782289139472196620926335406269667576907046426501065724919450630978545749672685892898444240089646117276787622175 (-135086933112480702042408351/38132525000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2849651869367822556037937411485955402054066441873697472416573518822699973360507311392292088503449149333663890002101391724907183598976056907913960548191403606100456484006239563310010499003932997750406571679735308770166540341825082809962146471747872 (-539771004368537639809482477/152530100000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3038765510453238702603848034217810512296380290294316281438265706895376796644829357586216048770460792041386094632444901996067678711786480873712917571600650550054909642500341709455408626028966804036714229812140493284376530806872010383054258354524449 (-88503696113220429747/25000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3066844388995438835687415993941523755354734154339027395261960195582898810741257644390078167741898289133129267103047950802208247802716083378510444588624562729630307234308866165836713999331587788766575492926161241427790591819952733549043195790410017 (-269390328521209111785001299/76265050000000000000000000:ℚ) true))))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2751003310327944975039575064983412037199362277764374673559986191049716980938400107062378590634288177813457963146877722830661970142425220168888834679796105496856675523871119966469210595602858415450438947064988978732417045932393080510678089625149726 (-1776682112309151082899/500000000000000000000:ℚ) true))))))

private theorem localReplay464_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay464_model.capPower j) (localReplay464_model.caps j) (3:ℚ) := by
  decide +kernel

private def localReplay464_directCaps : Array ℕ := #[462557459018234639586, 44750734822228643880, 28872883500242609659918, 58477072800990115553961, 276291596540404310220175, 20251797642080423288410, 247645550699820266895708, 53287113325299512343007, 73428417756508955216652, 56546746596287305613592, 134684193937588536472204, 55194684363130114594568, 255953217952550335820, 222109906912970281724556, 46576354907680418586502, 570663149307746037363648, 616628093896298110792272, 28960867248626403257617, 288312306050738221648019, 583895301596686360003452, 50037243660098903701774, 1036933768175223497094670, 13751285469731764212196, 11426319020068441162403, 19616709382871985227040, 81886339995738340707906, 472738493635364926440647, 524645098665812381140619, 20743329801694604383827, 57833967475247342533722, 538159175878476268669843, 34520145191987538563621, 167044274953939504684936, 716541225259357115648325, 20815190300509421070514, 739441343444378665008017, 742713281314892273565104, 5300867074514419351848, 511710059912408585382331, 71123637547318023659301, 281170805519616987401617, 26201278763768050926881, 473237950081096955884382, 85134786386505226608946, 107165206805400681684483, 8393739715573330335961, 527171420868625722479865, 640400181091370007449471, 409290954041028272338238, 35821363704363290008740, 35873119227358799942389, 582305458248416616274184, 348861745101225560622924, 598100158472679972779574, 4270857285279006270255, 444914830284453485381691, 231288746602527190426060, 89145097732099609645748, 43321460926360667487305, 470783751574508200780407, 581725088403014189663659, 29761879188726072151268, 259736264674141765726743, 357452234616611496592483, 16021182390222229196153, 118070331044634202777873, 339160423659385523826821, 95401786563048924887427, 140061230228256704115015, 50289233812645257129456, 535109140215917643139849, 187020171189178176557121, 29575053351360620256519, 388719491957937217416033, 139900197177150158777736, 191658718717588761657874, 544433782362959120371679, 374756793549610195032451, 195197266968566449765207, 537643495819482164701766, 71405135135801890224355, 556006003780566199754937, 52572503834825244361310, 267031951106127862156818, 241449631642951717671841, 46582085802517325745812, 569659747251262327427370, 571492910410985628294028, 551125219211870552078909, 114733889303531536926301, 395451715858616444476780, 324476337134353069292846, 577197512010052059513884, 561782411201021753751093, 322420480036969386913920, 279348178888497983136462, 559886936372470430420578, 31412702057429101318681, 433313640387637008763176, 229419454061826981982647]

private def localReplay464_directCoeff (j : Fin 100) (i : Fin 3) : ℤ :=
  let code := localReplay464_supportWords[j.val/16]! >>> (86*(j.val%16))
  (((code >>> (2+28*i.val)) % (2^28)):ℤ)-100000000

private def localReplay464_directUpper (j : Fin 100) (i : Fin 3) : ℕ :=
  (localReplay464_directCaps[j.val]! >>> (27*i.val)) % (2^27)

private abbrev localReplay464_directValid (j : Fin 100) : Prop :=
  (∀ i : Fin 3, (localReplay464_directCoeff j i).natAbs≤100000000 ∧
    (localReplay464_directCoeff j i).natAbs^31≤(100000000:ℕ)^10*(localReplay464_directUpper j i)^21) ∧
  localReplay464_directUpper j 0 + localReplay464_directUpper j 1 + localReplay464_directUpper j 2≤100000000

private def localReplay464_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤100) (j : Fin n) :
    Fin 100 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay464_supportThrough32 : ∀ j : Fin 32,localReplay464_directValid (localReplay464_supportIndex 0 (by decide) j) := by
  decide +kernel

private theorem localReplay464_supportThrough64 : ∀ j : Fin 32,localReplay464_directValid (localReplay464_supportIndex 32 (by decide) j) := by
  decide +kernel

private theorem localReplay464_supportThrough96 : ∀ j : Fin 32,localReplay464_directValid (localReplay464_supportIndex 64 (by decide) j) := by
  decide +kernel

private theorem localReplay464_supportThrough100 : ∀ j : Fin 4,localReplay464_directValid (localReplay464_supportIndex 96 (by decide) j) := by
  decide +kernel

private theorem localReplay464_support_checked : ∀ j,localReplay464_directValid j := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : localReplay464_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := localReplay464_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h64 : j.val<64
  · let offset : Fin 32 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay464_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay464_supportThrough64 offset
    rwa [atIndex] at valid
  by_cases h96 : j.val<96
  · let offset : Fin 32 := ⟨j.val-64,by omega⟩
    have atIndex : localReplay464_supportIndex 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := localReplay464_supportThrough96 offset
    rwa [atIndex] at valid
  by_cases h100 : j.val<100
  · let offset : Fin 4 := ⟨j.val-96,by omega⟩
    have atIndex : localReplay464_supportIndex 96 (by decide) offset=j := by
      apply Fin.ext
      change 96+(j.val-96)=j.val
      omega
    have valid := localReplay464_supportThrough100 offset
    rwa [atIndex] at valid
  omega

private def localReplay464_packedTree0 : ScopedClippedTree 100 35 :=
  .split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2153421509037361416937506856566966441760630563978391413292639727027775480091069452162742069734158458616209425833011829762132478829405673373779511294875523603597616493157804097981281879011404414180493242385172191419825602029827048547734634601791618 (-1348008567918104622146143443/381325250000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2637226954012784228918870732164302986493657489603283639939467079109582503055060118529311176501856137391523748827291762651909543613504184246881620271311623905929321437731167857180194077962106106860194625043281427407983282230243163728139093246701697 (-84319269174913047355551639/23832828125000000000000000:ℚ) true))

private theorem localReplay464_packedTree0OK : localReplay464_packedTree0.check localReplay464_model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false)=true := by
  decide +kernel

private def localReplay464_packedTree1 : ScopedClippedTree 100 35 :=
  .split 0 false
  (.split 1 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1301780621915436462676877709625565325271467513390463473837285362783492220862965691259560411267885625245070898601142590194769033783309305519419893013579740493335859494379388613559553325289007177676147001231537278795231955895457470157790532522737793 (-355917210921045920373/100000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 916080501179062588712901289881594920277083703831039070069839575522871017058938596914938661469861539988626477862822281046604792668910143471598066076143007195483080051221807573344632645330943319723564917284073155269135621917000892664027901878788225 (-269508179605883508202545327/76265050000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1482957346258940495196015339757119343727187677137343192483735542894824607027878437399783396596336321621011118773560142515205452131363365441753148703850369790624518852254362767936329805356948677456271307794486162709556250210632623524747840053022985 (-678138290043472598263851261/190662625000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1022507950228179104151262054612288529402170316427092722979176412960847898232313972368320296977472739287168856136639886895197866203928633460742831665763908227588990433903928921334375747715369879356431882568124014866648239680374524592557039218532481 (-887158223498266030221/250000000000000000000:ℚ) true)))

private theorem localReplay464_packedTree1OK : localReplay464_packedTree1.check localReplay464_model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 0 false false).bisect 0 false false).bisect 1 true false)=true := by
  decide +kernel

private def localReplay464_packedTree2 : ScopedClippedTree 100 35 :=
  .leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1898263737593545424690319308160822791883687858435965466114486882214363316929573104339983744347731238540277747470485346118678335456390320520408147054714100735224070784937803977536965367545239245666035445586897612571652396801959645721915972140556417 (-1335899280266611827090117801/381325250000000000000000000:ℚ) true)

private theorem localReplay464_packedTree2OK : localReplay464_packedTree2.check localReplay464_model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 0 false false).bisect 0 false false).bisect 1 true true)=true := by
  decide +kernel

private def localReplay464_packedTree3 : ScopedClippedTree 100 35 :=
  .split 1 true localReplay464_packedTree1 localReplay464_packedTree2

private theorem localReplay464_packedTree3OK : localReplay464_packedTree3.check localReplay464_model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 0 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay464_packedTree1OK,localReplay464_packedTree2OK⟩

private def localReplay464_packedTree4 : ScopedClippedTree 100 35 :=
  .leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1409192540782932305077918000773615182579234274977426510083368982870833776504682129853807901664184240519356768688905210628798409882710758929239868305503646844973572890971452853342664167261650702851044383394785488663567284135611667229807304668033296 (-2698290677086395729722142777/762650500000000000000000000:ℚ) true)

private theorem localReplay464_packedTree4OK : localReplay464_packedTree4.check localReplay464_model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 0 false false).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def localReplay464_packedTree5 : ScopedClippedTree 100 35 :=
  .split 1 true
  (.split 2 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1541962814350944891554851796877355571360353592643899277091739847314800707568324264903456039949941385367471966644313706919126283691567149032273766817379653308550930696875744100279651907103582205594555580962472284530406442468741455492924129327481107 (-339026233643412137939171673/95331312500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1985015621195636381679196637387965738052377464123890856654408719205935034993461292096774652748450676388057735975317936617492771783394191900294582322501489917965431719984332062392269125339184510878435091227538212565500197087337354422808483650965782 (-1776730717642524240387/500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2205820746017715777268514338705241956173094901392996996449082203828833270901375389530880068649221917476318377912415188468389287639266072069268044798569079279168633203947898319396944366711732192902333717374968286830281431447936247565574840268730643 (-882649757587587051969/250000000000000000000:ℚ) true))))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1484027640716211922483358485808856223709648786564683829518309625537190204348386622176996470223626361790828922792714136804139359487537818283234841974088167855935937074284880097769991742411210405367547009804378905478191293144211883331671967439741057 (-2671242114068085357387164733/762650500000000000000000000:ℚ) true))

private theorem localReplay464_packedTree5OK : localReplay464_packedTree5.check localReplay464_model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 0 false false).bisect 0 false true).bisect 2 true true).bisect 0 false false)=true := by
  decide +kernel

private def localReplay464_packedTree6 : ScopedClippedTree 100 35 :=
  .split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1447688941623801295972341373699857557580207887752209637611175118643538326740985687178900410706073815792926913957527708534926570033853653219221861456778936715459604840101041070772919405001268092242533732109355356046493471717884462347077655251439897 (-2710880714609687370382314753/762650500000000000000000000:ℚ) true))
  (.split 1 true
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2391017319327785811121744257436600496539308262639948462592468870504422197187527880607606094266680163362139762206910063739403265760841730160616671816082117870252475722768424862949155042527485075622862942668678723667345982833969182445516092678942849 (-2707408776953860715012718831/762650500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2336712072096882191798823135481974639142902375275210330679464712756408347128539652720945262126327600338699685595291995201544033220952788376967901948452254738853541931602260585442349737709773592470467802640403367317193819244708324437706382085533825 (-442068160296199143057/125000000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1029669267494434791803342631041984658523927230529606427921265525602912273475130903161113877640575204499383287273352709168491305898644199300929666280174215120615285030595341610070389155748793237193537889871528572399287683656901421327887352794034305 (-220090934632477146531/62500000000000000000:ℚ) true)))

private theorem localReplay464_packedTree6OK : localReplay464_packedTree6.check localReplay464_model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 0 false false).bisect 0 false true).bisect 2 true true).bisect 0 false true)=true := by
  decide +kernel

private def localReplay464_packedTree7 : ScopedClippedTree 100 35 :=
  .split 0 false localReplay464_packedTree5 localReplay464_packedTree6

private theorem localReplay464_packedTree7OK : localReplay464_packedTree7.check localReplay464_model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 0 false false).bisect 0 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay464_packedTree5OK,localReplay464_packedTree6OK⟩

private def localReplay464_packedTree8 : ScopedClippedTree 100 35 :=
  .split 2 true localReplay464_packedTree4 localReplay464_packedTree7

private theorem localReplay464_packedTree8OK : localReplay464_packedTree8.check localReplay464_model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 0 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay464_packedTree4OK,localReplay464_packedTree7OK⟩

private def localReplay464_packedTree9 : ScopedClippedTree 100 35 :=
  .split 0 false localReplay464_packedTree3 localReplay464_packedTree8

private theorem localReplay464_packedTree9OK : localReplay464_packedTree9.check localReplay464_model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay464_packedTree3OK,localReplay464_packedTree8OK⟩

private def localReplay464_packedTree10 : ScopedClippedTree 100 35 :=
  .split 2 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2742111929832601396613109308311029392236941010883390031091310342800857480002989874199021413191559065079490573687813431646403713646280105544301720620575792871322986151842047718170362599009813122307386918820642660766248250723829609507694483901141278 (-1344021557091196498970701809/381325250000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2896359799748126104137526699540223593791556303507378703193135629085268224065814506220856744287441442990403205845542190041287366910140161453885643307172060445124598178973144500948287430110027593066184645975580192211047629581995871507873993821790494 (-1357186726420024327530822819/381325250000000000000000000:ℚ) true))

private theorem localReplay464_packedTree10OK : localReplay464_packedTree10.check localReplay464_model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 0 false true).bisect 2 false false)=true := by
  decide +kernel

private def localReplay464_packedTree11 : ScopedClippedTree 100 35 :=
  .leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2591752658396426632498246475625569058404488109011877719615869035301245747769230272182620748905997720095131632466184840199981792506765224494084876786636334354063882338003577743900506477160921560170231889095501019070369001080863256711232554400436510 (-1341660278087170684914885009/381325250000000000000000000:ℚ) true)

private theorem localReplay464_packedTree11OK : localReplay464_packedTree11.check localReplay464_model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 0 false true).bisect 2 false true).bisect 2 true false)=true := by
  decide +kernel

private def localReplay464_packedTree12 : ScopedClippedTree 100 35 :=
  .split 0 false
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3033645022354346014042753512986122154750774265439343564092912087768902226799737942977929223554857227744104185414470910482388472558577421782289139472196620926335406269667576907046426501065724919450630978545749672685892898444240089646117276787622175 (-135086933112480702042408351/38132525000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2849651869367822556037937411485955402054066441873697472416573518822699973360507311392292088503449149333663890002101391724907183598976056907913960548191403606100456484006239563310010499003932997750406571679735308770166540341825082809962146471747872 (-539771004368537639809482477/152530100000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3038765510453238702603848034217810512296380290294316281438265706895376796644829357586216048770460792041386094632444901996067678711786480873712917571600650550054909642500341709455408626028966804036714229812140493284376530806872010383054258354524449 (-88503696113220429747/25000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3066844388995438835687415993941523755354734154339027395261960195582898810741257644390078167741898289133129267103047950802208247802716083378510444588624562729630307234308866165836713999331587788766575492926161241427790591819952733549043195790410017 (-269390328521209111785001299/76265050000000000000000000:ℚ) true)))

private theorem localReplay464_packedTree12OK : localReplay464_packedTree12.check localReplay464_model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false)=true := by
  decide +kernel

private def localReplay464_packedTree13 : ScopedClippedTree 100 35 :=
  .leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2751003310327944975039575064983412037199362277764374673559986191049716980938400107062378590634288177813457963146877722830661970142425220168888834679796105496856675523871119966469210595602858415450438947064988978732417045932393080510678089625149726 (-1776682112309151082899/500000000000000000000:ℚ) true)

private theorem localReplay464_packedTree13OK : localReplay464_packedTree13.check localReplay464_model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true)=true := by
  decide +kernel

private def localReplay464_packedTree14 : ScopedClippedTree 100 35 :=
  .split 1 true localReplay464_packedTree12 localReplay464_packedTree13

private theorem localReplay464_packedTree14OK : localReplay464_packedTree14.check localReplay464_model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 0 false true).bisect 2 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay464_packedTree12OK,localReplay464_packedTree13OK⟩

private def localReplay464_packedTree15 : ScopedClippedTree 100 35 :=
  .split 2 true localReplay464_packedTree11 localReplay464_packedTree14

private theorem localReplay464_packedTree15OK : localReplay464_packedTree15.check localReplay464_model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 0 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay464_packedTree11OK,localReplay464_packedTree14OK⟩

private def localReplay464_packedTree16 : ScopedClippedTree 100 35 :=
  .split 2 false localReplay464_packedTree10 localReplay464_packedTree15

private theorem localReplay464_packedTree16OK : localReplay464_packedTree16.check localReplay464_model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay464_packedTree10OK,localReplay464_packedTree15OK⟩

private def localReplay464_packedTree17 : ScopedClippedTree 100 35 :=
  .split 0 false localReplay464_packedTree9 localReplay464_packedTree16

private theorem localReplay464_packedTree17OK : localReplay464_packedTree17.check localReplay464_model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay464_packedTree9OK,localReplay464_packedTree16OK⟩

private def localReplay464_packedTree18 : ScopedClippedTree 100 35 :=
  .split 2 false localReplay464_packedTree0 localReplay464_packedTree17

private theorem localReplay464_packedTree18OK : localReplay464_packedTree18.check localReplay464_model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay464_packedTree0OK,localReplay464_packedTree17OK⟩

private theorem localReplay464_tree_checked : localReplay464_tree.check localReplay464_model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false)=true := by
  rw [show localReplay464_tree=localReplay464_packedTree18 from rfl]
  exact localReplay464_packedTree18OK

private theorem localReplay464_scoped_sound_of_rows {n ns nc : ℕ} {M : ClippedChartReplay n ns nc 0}
    {p : ℝ} {a : ℚ} {X : Matrix3} (base : ClippedRowsHold M p a X) {R : RatioRanges}
    (hR : R.Contains X M.core.orders M.core.signs) (localReplay464_tree : ScopedClippedTree ns nc)
    (banks : localReplay464_tree.BanksSound M p X R) (checking : localReplay464_tree.check M R=true) : False := by
  induction localReplay464_tree generalizing R with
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

private theorem localReplay464_numeric300Collision219ScopedP3D1To31D10FloorShortPairMassPairDeficitRow63D1000DirectSupportTbecGrouped4Support16 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay464_model.core.parameters p X localReplay464_model.core.orders localReplay464_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay464_model.core.signs i (localReplay464_model.core.orders i 0))
    (bank : localReplay464_tree.BanksSound localReplay464_model p X ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false))
    (ranges : ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false).Contains X localReplay464_model.core.orders localReplay464_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(3 : ℝ) by norm_num).trans_le hL
  have hCore : ClippedRowsHold localReplay464_model p (3:ℚ) X := by
    refine ⟨chart,by norm_num,(by simpa using hL),localReplay464_cap_checked,mainPos,fun j => Fin.elim0 j,?_,?_⟩
    · simp only [localReplay464_model,asRow,Row.eval]
      simp
    · intro j
      apply lpSupportRow_of_norm_support
      intro x
      have h := localReplay464_support_checked j
      have power (i : Fin 3) :
          (localReplay464_directCoeff j i).natAbs^31 * (100000000:ℕ)^21 ≤
            (localReplay464_directUpper j i)^21 * (100000000:ℕ)^31 := by
        have H := Nat.mul_le_mul_right ((100000000:ℕ)^21) (h.1 i).2
        convert H using 1
        rw [show (31:ℕ)=10+21 from rfl,pow_add]
        ac_rfl
      have bound := integer_support_interval (b := (31/10:ℝ)) (m := 31) (n := 21) (D := 100000000)
        (by norm_num) (by norm_num) pPositive (by norm_num) hU (by norm_num)
        (localReplay464_directCoeff j) (localReplay464_directUpper j) (fun i => (h.1 i).1) power h.2 x
      change (∑ i : Fin 3, (((localReplay464_directCoeff j i : ℚ)/100000000 : ℚ) : ℝ)*x i) ≤ lpNorm p x
      norm_num only [Nat.cast_ofNat] at bound
      simpa only [Rat.cast_div,Rat.cast_intCast,Rat.cast_ofNat] using bound
  exact localReplay464_scoped_sound_of_rows hCore ranges localReplay464_tree bank localReplay464_tree_checked

theorem exclude300Collision219ScopedP3D1To31D10FloorShortPairMassPairDeficitRow63D1000DirectSupportTbecGrouped4Support16 {p : ℝ} (P : PairSignMatrix) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ))
    (ordered : OrderedChart p (localReplay464_model.core.parameters.k:ℝ) (localReplay464_model.core.parameters.A:ℝ)
      (localReplay464_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay464_model.core.orders localReplay464_model.core.signs)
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
    (region : ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false).Contains (pairOrbitRow P) localReplay464_model.core.orders localReplay464_model.core.signs) : False := by
  have hA : (localReplay464_model.core.parameters.A:ℝ)<3 := by
    change (((2525301/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<localReplay464_model.core.parameters.k := by
    change (1:ℝ)<(((27331/25000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<localReplay464_model.core.parameters.d := by
    change (0:ℝ)<(((693361/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay464_model.core.parameters.firstTail:ℝ)=(251984209979/200000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)=(251984209979/200000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay464_model.core.parameters.firstTail:ℝ)+(localReplay464_model.core.parameters.secondTail:ℝ)=(576899828123/400000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)+(((14586281633/80000000000:ℚ):ℚ):ℝ)=(576899828123/400000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (3 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(251984209979/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(3:ℚ)) ⟨251984209979, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(576899828123/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(3:ℚ)) ⟨576899828123, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay464_model.core.signs i (localReplay464_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply localReplay464_numeric300Collision219ScopedP3D1To31D10FloorShortPairMassPairDeficitRow63D1000DirectSupportTbecGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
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
              · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 (pairFloor2 0)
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
                · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 (pairFloor2 0)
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
            · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 (pairFloor2 0)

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

private def localReplay465_supportWords : Array ℕ := #[606044831674939580705927595719468660991995662533357077064937921771420848504496154937575491619117733777902117598641768783531558555208390562132972103228984082896383634031664818472695483128652990754667452877353553113103344691467521323194071419047757957977877173782388868820974428944421337046759132628743517200359609041405358268285170778862187865577973662331927746209326001299772242019041907685496168000947687280564500,
  703519546253042167797078773232735336208973478530100325800293599314666957465028742975411802494769628427462541209931991561875466735879197795265386732622991993886947452768972393429343118550369684485255468552021653678275927484053350713286327035948900576376969373726105174124745095216035836079402405230101595425652268674334148346086904713425234178143616304135673528736449827247119102562329935486837226612048907320266502,
  565370120738800464382451192420231940656642949717907773269485995035821618156258606921645268429381546475898975329601088920313158657628048899988681412719882902295674953119792599390724757256998463996892870373145513677025521974355611360067219350351755223760198239170447061698963047256507812847568860895997994510453775874008288945137303427638288958767600797214263911671681766100209800282728719207689673150977666110370286,
  1825566680776213298482902051582828343607405808365520695144988650939670421175518642466426463427356506305971728424014076774974637819477255252051267030333334796607776568794588119811359214657291513423591546572636785600704775247956096759727096782038054200751524637417971504207050658053965376671793144828264492190307560450400053267043960764440]

private def localReplay465_model : ClippedChartReplay 64 61 17 0 where
  core := ⟨⟨(27331/25000:ℚ),(2525301/1000000:ℚ),(693361/1000000:ℚ),(51984209979/200000000000:ℚ),(14586281633/80000000000:ℚ)⟩,![![0,1,2],![0,2,1],![1,2,0]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP31D10N64 (by decide) (31/21:ℚ) localReplay465_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7121851197247/10000000000000:ℚ),(2084234503131/5000000000000:ℚ),(1566087749783/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20020955763/250000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(526921343293/625000000000:ℚ),(2084234503131/5000000000000:ℚ),(128598727171/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(942791009861/1250000000000:ℚ),(2084234503131/5000000000000:ℚ),(572805434071/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7792179692861/10000000000000:ℚ),(792989072797/2500000000000:ℚ),(697007805853/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7792179692861/10000000000000:ℚ),(792989072797/2500000000000:ℚ),(697007805853/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(5781194206019/10000000000000:ℚ),(1463317568411/2500000000000:ℚ),(697007805853/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6125338482173/10000000000000:ℚ),(645622715167/1250000000000:ℚ),(1566087749783/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(7/8:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3322199354149/5000000000000:ℚ),(587791367159/1250000000000:ℚ),(697007805853/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(7/8:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7192192820069/10000000000000:ℚ),(26346267737/62500000000:ℚ),(318070896717/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3521312425471/5000000000000:ℚ),(145880382319/312500000000:ℚ),(572805434071/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5781194206019/10000000000000:ℚ),(145880382319/312500000000:ℚ),(15520036183/39062500000:ℚ)⟩⟩,⟨⟨(7/8:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3294927727327/5000000000000:ℚ),(160029425953/312500000000:ℚ),(572805434071/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(25189642481/40000000000:ℚ),(645622715167/1250000000000:ℚ),(697007805853/2500000000000:ℚ)⟩⟩,⟨⟨(7/8:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(186140370657/312500000000:ℚ),(28138162527/50000000000:ℚ),(318070896717/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5781194206019/10000000000000:ℚ),(145880382319/312500000000:ℚ),(15520036183/39062500000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7792179692861/10000000000000:ℚ),(145880382319/312500000000:ℚ),(161476910049/1250000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(6699218750001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩],![⟨(6699218750001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def localReplay465_tree : ScopedClippedTree 61 17 :=
  .split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3080294529467567725442711887524898904575549451500570732162667263813688571820938326169111398941037570319432630526609569035852276541461413363516709121380476467136479207786655287062906669901128845035980451574037047858467464923248866055841550754046208 (-177389112754429024947/50000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2881670632797256691718907569975246028954341290313689808604712965747109494813670859278608733965644503271377190079643560138087304035982923335683042765949628960710713701904356951943999698865639310635445483796514494034906205654488503009297727508357376 (-88871370742877519493/25000000000000000000:ℚ) true))
  (.split 0 true
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3015224528295789583761454433472443328911959867419358203295415470485722106089144753878224069998578143903268758187438719489396968907616781363582551236471140239210774045719872015685540537290164222157842572209584810842600219879097264374109560755609859 (-222350350682640950421/62500000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2619855968960260030047836252912575983307750923167853238040713108832857189321284522439153027629284675088017855542612493036472581541329186661514552574853531812275432403944685940429359299924245108276278483142942849489224269495501682254163107792191749 (-71309116257594603023626509/20069750000000000000000000:ℚ) true))
  (.split 0 false
  (.split 2 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3048494612355575091607399099661961244954050735196473396145390620552509740960323874218074908080326275075175314677348366483570997082580306852901069487485056617037561162827755110245790638260702858662494204550708655780548980952456706333943219078222088 (-673954842854975785433018253/190662625000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2393493444812345083062579793766004096626611870132387799442939080055684907841888756197368365879454653768027274179436101213771319002941327359842366413250242973306667001883999522332348974907823628782727948412918657942243063976076797161592934675341576 (-338050179226533067079223513/95331312500000000000000000:ℚ) true)))
  (.split 2 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2932107051169726783401529753815807130761364116332145666356687048862097937333438670603278243431854545532241370042822106991921616385397396488005697440231050926454708440535053178979293403919941825718156851932533187524812677743378484844674262777434241 (-676115231258264551599469353/190662625000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2028373968294535555258469967498518529737718352257887039465886281467791468806371959736843678209638338823772063532955029696068755348751736700182841288508775181714148468621377208140152050479967094795577933160598671050473134104078252242311272842338574 (-1775862834388428223347/500000000000000000000:ℚ) true))))))
  (.split 2 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3088106915830558825705669177017029834391746967558871688842597313337684175850917830917681866530499164168249812172153758444030618037702341518986516013963706833347537974204247295645134682125932063950431147094007480590720860881499527435997855730434177 (-542516039820992511972230307/152530100000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1262679255046371548512022659302071162564004152640328834323257758938698218874323177690797126057863477224951280667403792980690931484693695561112788825260884771563797580005827321690327116482865903768142353210923426659131862457075238725723209775018255 (-108520946644921135640592489/30506020000000000000000000:ℚ) true)))))

private theorem localReplay465_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay465_model.capPower j) (localReplay465_model.caps j) (3:ℚ) := by
  decide +kernel

private def localReplay465_directCaps : Array ℕ := #[365890692964337794224680, 184692319228910794233094, 451697522644518104146424, 133590460216165122242773, 2517611246514647499903, 78493477885538318995532, 603572245093935804669452, 164461688710660002067414, 11352674000445886527407, 178297443236679557016940, 511710059912408585382331, 218868947716298901498479, 6813081573483541750026, 3025704328065385914531, 856606939416996469512218, 3151294789463074397670, 25795213588123218532231, 32682334267699380220077, 24327873105857577181151, 460954274443223081138473, 25661150393687284356596, 742713281314892273565104, 268752095214622209358415, 227310998404878022826059, 95975457661671033283812, 210638977812134695212502, 684765591416047738892913, 13751285469731764212196, 613114799758099875216101, 624336959292199579050655, 61456300660395629194376, 104247308050255607781986, 71123637547318023659301, 112201475103245332031194, 669044318259320280623318, 204112776625651487069932, 108499732807225446333291, 215610178217470516599947, 663708381408471601907923, 93685644861907654820708, 89131929177698559730741, 121612070613303248162977, 167044274953939504684936, 203983595793082223184971, 156248930489448867351800, 209101180465644862293082, 130492699947218564847509, 43100929289038144185111, 467909674501194006460, 23001147178608880234690, 666682523184479895294125, 355572255877176297028309, 633389392918991003320503, 4030019175903253915188, 331873684257218534738855, 322237943957433823690526, 812131622259343058638323, 749089694632067433942501, 7730518660035094232, 30812475807214702092843, 425568768455569889467536]

private def localReplay465_directCoeff (j : Fin 61) (i : Fin 3) : ℤ :=
  let code := localReplay465_supportWords[j.val/16]! >>> (86*(j.val%16))
  (((code >>> (2+28*i.val)) % (2^28)):ℤ)-100000000

private def localReplay465_directUpper (j : Fin 61) (i : Fin 3) : ℕ :=
  (localReplay465_directCaps[j.val]! >>> (27*i.val)) % (2^27)

private abbrev localReplay465_directValid (j : Fin 61) : Prop :=
  (∀ i : Fin 3, (localReplay465_directCoeff j i).natAbs≤100000000 ∧
    (localReplay465_directCoeff j i).natAbs^31≤(100000000:ℕ)^10*(localReplay465_directUpper j i)^21) ∧
  localReplay465_directUpper j 0 + localReplay465_directUpper j 1 + localReplay465_directUpper j 2≤100000000

private def localReplay465_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤61) (j : Fin n) :
    Fin 61 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay465_supportThrough32 : ∀ j : Fin 32,localReplay465_directValid (localReplay465_supportIndex 0 (by decide) j) := by
  decide +kernel

private theorem localReplay465_supportThrough61 : ∀ j : Fin 29,localReplay465_directValid (localReplay465_supportIndex 32 (by decide) j) := by
  decide +kernel

private theorem localReplay465_support_checked : ∀ j,localReplay465_directValid j := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : localReplay465_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := localReplay465_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h61 : j.val<61
  · let offset : Fin 29 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay465_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay465_supportThrough61 offset
    rwa [atIndex] at valid
  omega

private def localReplay465_packedTree0 : ScopedClippedTree 61 17 :=
  .leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3080294529467567725442711887524898904575549451500570732162667263813688571820938326169111398941037570319432630526609569035852276541461413363516709121380476467136479207786655287062906669901128845035980451574037047858467464923248866055841550754046208 (-177389112754429024947/50000000000000000000:ℚ) true)

private theorem localReplay465_packedTree0OK : localReplay465_packedTree0.check localReplay465_model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false false)=true := by
  decide +kernel

private def localReplay465_packedTree1 : ScopedClippedTree 61 17 :=
  .leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2881670632797256691718907569975246028954341290313689808604712965747109494813670859278608733965644503271377190079643560138087304035982923335683042765949628960710713701904356951943999698865639310635445483796514494034906205654488503009297727508357376 (-88871370742877519493/25000000000000000000:ℚ) true)

private theorem localReplay465_packedTree1OK : localReplay465_packedTree1.check localReplay465_model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 2 true false)=true := by
  decide +kernel

private def localReplay465_packedTree2 : ScopedClippedTree 61 17 :=
  .leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3015224528295789583761454433472443328911959867419358203295415470485722106089144753878224069998578143903268758187438719489396968907616781363582551236471140239210774045719872015685540537290164222157842572209584810842600219879097264374109560755609859 (-222350350682640950421/62500000000000000000:ℚ) true)

private theorem localReplay465_packedTree2OK : localReplay465_packedTree2.check localReplay465_model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 2 false false)=true := by
  decide +kernel

private def localReplay465_packedTree3 : ScopedClippedTree 61 17 :=
  .leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2619855968960260030047836252912575983307750923167853238040713108832857189321284522439153027629284675088017855542612493036472581541329186661514552574853531812275432403944685940429359299924245108276278483142942849489224269495501682254163107792191749 (-71309116257594603023626509/20069750000000000000000000:ℚ) true)

private theorem localReplay465_packedTree3OK : localReplay465_packedTree3.check localReplay465_model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 0 false false)=true := by
  decide +kernel

private def localReplay465_packedTree4 : ScopedClippedTree 61 17 :=
  .split 0 false
  (.split 2 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3048494612355575091607399099661961244954050735196473396145390620552509740960323874218074908080326275075175314677348366483570997082580306852901069487485056617037561162827755110245790638260702858662494204550708655780548980952456706333943219078222088 (-673954842854975785433018253/190662625000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2393493444812345083062579793766004096626611870132387799442939080055684907841888756197368365879454653768027274179436101213771319002941327359842366413250242973306667001883999522332348974907823628782727948412918657942243063976076797161592934675341576 (-338050179226533067079223513/95331312500000000000000000:ℚ) true)))
  (.split 2 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2932107051169726783401529753815807130761364116332145666356687048862097937333438670603278243431854545532241370042822106991921616385397396488005697440231050926454708440535053178979293403919941825718156851932533187524812677743378484844674262777434241 (-676115231258264551599469353/190662625000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2028373968294535555258469967498518529737718352257887039465886281467791468806371959736843678209638338823772063532955029696068755348751736700182841288508775181714148468621377208140152050479967094795577933160598671050473134104078252242311272842338574 (-1775862834388428223347/500000000000000000000:ℚ) true)))

private theorem localReplay465_packedTree4OK : localReplay465_packedTree4.check localReplay465_model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 0 false true)=true := by
  decide +kernel

private def localReplay465_packedTree5 : ScopedClippedTree 61 17 :=
  .split 0 false localReplay465_packedTree3 localReplay465_packedTree4

private theorem localReplay465_packedTree5OK : localReplay465_packedTree5.check localReplay465_model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay465_packedTree3OK,localReplay465_packedTree4OK⟩

private def localReplay465_packedTree6 : ScopedClippedTree 61 17 :=
  .split 2 false localReplay465_packedTree2 localReplay465_packedTree5

private theorem localReplay465_packedTree6OK : localReplay465_packedTree6.check localReplay465_model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 2 true true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay465_packedTree2OK,localReplay465_packedTree5OK⟩

private def localReplay465_packedTree7 : ScopedClippedTree 61 17 :=
  .split 2 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3088106915830558825705669177017029834391746967558871688842597313337684175850917830917681866530499164168249812172153758444030618037702341518986516013963706833347537974204247295645134682125932063950431147094007480590720860881499527435997855730434177 (-542516039820992511972230307/152530100000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1262679255046371548512022659302071162564004152640328834323257758938698218874323177690797126057863477224951280667403792980690931484693695561112788825260884771563797580005827321690327116482865903768142353210923426659131862457075238725723209775018255 (-108520946644921135640592489/30506020000000000000000000:ℚ) true))

private theorem localReplay465_packedTree7OK : localReplay465_packedTree7.check localReplay465_model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 2 true true).bisect 0 true true)=true := by
  decide +kernel

private def localReplay465_packedTree8 : ScopedClippedTree 61 17 :=
  .split 0 true localReplay465_packedTree6 localReplay465_packedTree7

private theorem localReplay465_packedTree8OK : localReplay465_packedTree8.check localReplay465_model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay465_packedTree6OK,localReplay465_packedTree7OK⟩

private def localReplay465_packedTree9 : ScopedClippedTree 61 17 :=
  .split 2 true localReplay465_packedTree1 localReplay465_packedTree8

private theorem localReplay465_packedTree9OK : localReplay465_packedTree9.check localReplay465_model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay465_packedTree1OK,localReplay465_packedTree8OK⟩

private def localReplay465_packedTree10 : ScopedClippedTree 61 17 :=
  .split 2 false localReplay465_packedTree0 localReplay465_packedTree9

private theorem localReplay465_packedTree10OK : localReplay465_packedTree10.check localReplay465_model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay465_packedTree0OK,localReplay465_packedTree9OK⟩

private theorem localReplay465_tree_checked : localReplay465_tree.check localReplay465_model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true)=true := by
  rw [show localReplay465_tree=localReplay465_packedTree10 from rfl]
  exact localReplay465_packedTree10OK

private theorem localReplay465_scoped_sound_of_rows {n ns nc : ℕ} {M : ClippedChartReplay n ns nc 0}
    {p : ℝ} {a : ℚ} {X : Matrix3} (base : ClippedRowsHold M p a X) {R : RatioRanges}
    (hR : R.Contains X M.core.orders M.core.signs) (localReplay465_tree : ScopedClippedTree ns nc)
    (banks : localReplay465_tree.BanksSound M p X R) (checking : localReplay465_tree.check M R=true) : False := by
  induction localReplay465_tree generalizing R with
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

private theorem localReplay465_numeric300Collision219ScopedP3D1To31D10FloorShortPairMassPairDeficitRow63D1000DirectSupportTbedGrouped4Support16 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay465_model.core.parameters p X localReplay465_model.core.orders localReplay465_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay465_model.core.signs i (localReplay465_model.core.orders i 0))
    (bank : localReplay465_tree.BanksSound localReplay465_model p X ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true))
    (ranges : ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true).Contains X localReplay465_model.core.orders localReplay465_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(3 : ℝ) by norm_num).trans_le hL
  have hCore : ClippedRowsHold localReplay465_model p (3:ℚ) X := by
    refine ⟨chart,by norm_num,(by simpa using hL),localReplay465_cap_checked,mainPos,fun j => Fin.elim0 j,?_,?_⟩
    · simp only [localReplay465_model,asRow,Row.eval]
      simp
    · intro j
      apply lpSupportRow_of_norm_support
      intro x
      have h := localReplay465_support_checked j
      have power (i : Fin 3) :
          (localReplay465_directCoeff j i).natAbs^31 * (100000000:ℕ)^21 ≤
            (localReplay465_directUpper j i)^21 * (100000000:ℕ)^31 := by
        have H := Nat.mul_le_mul_right ((100000000:ℕ)^21) (h.1 i).2
        convert H using 1
        rw [show (31:ℕ)=10+21 from rfl,pow_add]
        ac_rfl
      have bound := integer_support_interval (b := (31/10:ℝ)) (m := 31) (n := 21) (D := 100000000)
        (by norm_num) (by norm_num) pPositive (by norm_num) hU (by norm_num)
        (localReplay465_directCoeff j) (localReplay465_directUpper j) (fun i => (h.1 i).1) power h.2 x
      change (∑ i : Fin 3, (((localReplay465_directCoeff j i : ℚ)/100000000 : ℚ) : ℝ)*x i) ≤ lpNorm p x
      norm_num only [Nat.cast_ofNat] at bound
      simpa only [Rat.cast_div,Rat.cast_intCast,Rat.cast_ofNat] using bound
  exact localReplay465_scoped_sound_of_rows hCore ranges localReplay465_tree bank localReplay465_tree_checked

theorem exclude300Collision219ScopedP3D1To31D10FloorShortPairMassPairDeficitRow63D1000DirectSupportTbedGrouped4Support16 {p : ℝ} (P : PairSignMatrix) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ))
    (ordered : OrderedChart p (localReplay465_model.core.parameters.k:ℝ) (localReplay465_model.core.parameters.A:ℝ)
      (localReplay465_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay465_model.core.orders localReplay465_model.core.signs)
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
    (region : ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true).Contains (pairOrbitRow P) localReplay465_model.core.orders localReplay465_model.core.signs) : False := by
  have hA : (localReplay465_model.core.parameters.A:ℝ)<3 := by
    change (((2525301/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<localReplay465_model.core.parameters.k := by
    change (1:ℝ)<(((27331/25000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<localReplay465_model.core.parameters.d := by
    change (0:ℝ)<(((693361/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay465_model.core.parameters.firstTail:ℝ)=(251984209979/200000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)=(251984209979/200000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay465_model.core.parameters.firstTail:ℝ)+(localReplay465_model.core.parameters.secondTail:ℝ)=(576899828123/400000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)+(((14586281633/80000000000:ℚ):ℚ):ℝ)=(576899828123/400000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (3 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(251984209979/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(3:ℚ)) ⟨251984209979, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(576899828123/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(3:ℚ)) ⟨576899828123, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay465_model.core.signs i (localReplay465_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply localReplay465_numeric300Collision219ScopedP3D1To31D10FloorShortPairMassPairDeficitRow63D1000DirectSupportTbedGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  constructor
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
      · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
        have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 := by
          congr 1
          funext i
          fin_cases i <;> decide +kernel
        rw [h]
        exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 (pairFloor2 0)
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
            · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ))=stationaryPairDeficitRule (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact stationaryPairDeficitRule.sound (759309547/7626505000:ℚ) (-4110903/15253010:ℚ) (3/10:ℚ) 0 (pairFloor2 0)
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

private def localReplay466_supportWords : Array ℕ := #[951480065745420002801406070755606451000426664601482001344920379406520692692727674164890558339787211564413051492629697918674492777895911424653514688457025100765728856829339434606320038988999392621485118568781457826997738918093533842619278598191845968401616597883508700249255765467167358270592560207889780209011795517402766181062860609480483800141175947365601838757336390186603794731744157143577051645015162738923796,
  385172274386751813372044141481751579315717132216595163918083101476974205575366758044164065504566726906511533972388991149127507252913784517897985733883768859443130351368255966777691419760286852474096421369598601442712391050648009138470854837457734651665712576335655070847633897688026566204950167891101129939659827695146423707877801211941643477072401563020759884923915024980067598033749708640333606260185682400133528,
  341960595634139845169902370716852157408555157595930998112133089350234657831917931839195679869256137197696188623679422884643989792469342421036192425237956033582820372009432865166719790501662515127420436744876372110615491332683522893203838106284230645783211717141527362811833979851898712136583902981539188027653080714010531698542399591458986242967835853053304223312164611344720090510187381143753873682679467351980786,
  352033965314788174114246263656010684173177256671084993802083203478837215150330219836919956138065144445544285534896906610113867420858399221692671622738416495385284047883347586791430317929261682608390900323682801627775547938353474478282256446930452319844820786598996863839716718222118131289727989205864329266418088450508397407914981554849997838419930815350273429804153935596616451445902940947118528404779589456795683,
  393624163426257093713124580846345765107364853228257552633431327431074004749453642834049438931909393834279096402117163592577738194664166627887967289271735913810804100355002211080153955492743406884649387204810084731792986730686567022017642381804256096510233997242950994098386624025435872751369108352505960984168482031618463483134477592186333810609517602972014896368173910002577158272972775247118575531807397460769186,
  817282084220278221811374062998680988350417708992846615400597114552554935257191305097003384134180432898600686243357029253933154735112243642215691415242646337830988340534607882852116404511221406236912948075950821865512222688756377479964746952974839760150079698841535946040313666928688583919942050698843921944666958620586451734650252099950214494003202678171846184168980725642343431853124120930645991427380079045155858,
  2062872058783649410594696704330796075368665337554632061790092670025396866298692213937739965138949145743690606790313236311017210982920589261327124786300881788677959388621106044912286030809645942928715349843349553830030360663146159553967269167067743286194284338345429489589332751512791881162341276826663081538342214472019860139238243040108]

private def localReplay466_model : ClippedChartReplay 64 109 26 0 where
  core := ⟨⟨(27331/25000:ℚ),(2525301/1000000:ℚ),(693361/1000000:ℚ),(51984209979/200000000000:ℚ),(14586281633/80000000000:ℚ)⟩,![![0,1,2],![0,2,1],![1,2,0]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP31D10N64 (by decide) (31/21:ℚ) localReplay466_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2050406932893/2500000000000:ℚ),(2198791383689/5000000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7792179692861/10000000000000:ℚ),(1630149639/3125000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8711550119403/10000000000000:ℚ),(844434497929/2500000000000:ℚ),(1017316715621/7500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20020955763/250000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5781194206019/10000000000000:ℚ),(5463659407171/7500000000000:ℚ),(1017316715621/7500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(718178295591/1000000000000:ℚ),(1058091317/1953125000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8711550119403/10000000000000:ℚ),(844434497929/2500000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8865886394799/10000000000000:ℚ),(792989072797/2500000000000:ℚ),(40038613721/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7121851197247/10000000000000:ℚ),(1639283959007/2500000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2050406932893/2500000000000:ℚ),(2198791383689/5000000000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3717114388807/5000000000000:ℚ),(645622715167/1250000000000:ℚ),(128598727171/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(7/8:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(6180101674739/10000000000000:ℚ),(5064751938451/7500000000000:ℚ),(1017316715621/7500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(7/8:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3764912803551/5000000000000:ℚ),(154792833587/312500000000:ℚ),(282364698057/1750000000000:ℚ)⟩⟩,⟨⟨(7/8:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5249317581059/10000000000000:ℚ),(6614707366479/8750000000000:ℚ),(282364698057/1750000000000:ℚ)⟩⟩,⟨⟨(7/8:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3358863043827/5000000000000:ℚ),(183796387853/312500000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(718178295591/1000000000000:ℚ),(1058091317/1953125000:ℚ),(40038613721/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7121851197247/10000000000000:ℚ),(2084234503131/5000000000000:ℚ),(1566087749783/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(526921343293/625000000000:ℚ),(2084234503131/5000000000000:ℚ),(128598727171/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(942791009861/1250000000000:ℚ),(2084234503131/5000000000000:ℚ),(572805434071/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7792179692861/10000000000000:ℚ),(792989072797/2500000000000:ℚ),(697007805853/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7792179692861/10000000000000:ℚ),(145880382319/312500000000:ℚ),(161476910049/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(5781194206019/10000000000000:ℚ),(1463317568411/2500000000000:ℚ),(697007805853/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6125338482173/10000000000000:ℚ),(645622715167/1250000000000:ℚ),(1566087749783/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5781194206019/10000000000000:ℚ),(145880382319/312500000000:ℚ),(15520036183/39062500000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3521312425471/5000000000000:ℚ),(145880382319/312500000000:ℚ),(572805434071/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5781194206019/10000000000000:ℚ),(145880382319/312500000000:ℚ),(15520036183/39062500000:ℚ)⟩⟩]
  capPower := ![![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(6699218750001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(6699218750001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(6699218750001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(6699218750001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(6699218750001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def localReplay466_tree : ScopedClippedTree 109 26 :=
  .split 0 true
  (.split 2 false
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3065591114845233857227973473030549802799458014685877453678668290710378007692857732733594023950230341708762504164288414805555895483303419231596469224516472103977171223041832227210615148762333201800588244714928252560820496680485986113582902769012866 (-88694421582425646159/25000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3082793862767985160599378052077767315576438337696783575731694966806881984591006551864547235858001644674363960581011323012595349817291848941311641411447105969230791888345185565114986126697822497252765483601808720519247094186486904772457154998653058 (-135395663368851052979929529/38132525000000000000000000:ℚ) true)))
  (.split 1 false
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2293686578734068312905846058794298527972307337306211264203778957811504002398392725990464255063415401563737628109870681131380367352086246639229706687304336150745598339794769345177488231596196722939516210945280429215627556592697857537511128636903686 (-142813396344122625730045773/40139500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2422273324418733139055186228151587212159636941049062824578492077124256795769916887059902376095111144990453077186468482346820050709936371223122717781627266821818323970960367722690807734903417279986666624721006915581619129885167234534239236657406218 (-2714602140615217564486163559/762650500000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3081768837877449958151191084520208586786252442234194696789109115934571190848148947993227939598554955283344636789009851546012671118256053016685024040845686648373991297222327322425630911169117150836832021636237279410848181438156278630933086317633792 (-169188302823269638377358547/47665656250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3088037422617641470868299329224486144488742670789177248949953082265998573961274017422492282706216042560941451281902872829191582911547155124598583414876122912931154160793012861385002092745253900930236274627853033602218980755900439377854045379219712 (-9493817177717468739095543509/2669276750000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3029248691041636476595527328824054648046767181380510280270091078144189405206816332474612322989877923280826599408578847288273816570428169516296780305591982738082009776600104997239735076375700599422249151243706914216980348364547933647194524162588934 (-673575560675598710598290153/190662625000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2826214814466573600405297270340537253768078860990580161430496702834575236193338448745754005799954383105325454342625486319337387150322658326140156069442339265933342773061817399453251332379591398613591213836116288166890191278909082819723877928190081 (-2707888541853060337109870359/762650500000000000000000000:ℚ) true))))))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3014878937610260575105707592977845674490505234911352411934449302240580522057343254384825963268998205312231532763717508522951038046787503521903248237513622066822289654576694943306593098820716119418338792628007832380279586894191336306611672736641153 (-1324128534639479141216684511/381325250000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3066305295656698877374725378174699501773240359223706587928056157418290864230303768232270907793622231158501480781902888928544897374853903421500292717913524265234708757277216452110748815579625398638117007924150932862523734667038360433185314678616193 (-107737192121289810572208423/30506020000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 false
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3059237096170120738929814090026888984028533437819745107387044177476215206010630897898644222648420915608999822382122704395349276136989404676482057257813850900436827705207060750440663302337422900560157275282971860887110611287268469479468888026267778 (-167951317566036836759980063/47665656250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2339377194115523877131809582237035684050393076505096512164153427747907587828352139852751901432631869965024025639573844795531117630309301991649505181112589659788900233941294754252977356519362719370056993024213102443245020450148263146090644440629522 (-540581832012277606813925091/152530100000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3040451710649884355213524764474782957827295754739258454594819829122410796403157122506626710870702513796248108958354611136817801080652202410750606024167588351577915648165096968984543849368705894337181966168125956535606882529687418867225636433342593 (-54717071980090425723/15625000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2292274340161660582962836720142695641583235391583356990668821052342451938286313566970409336187879754775229042671459068004581340389200768832456040484917598999575251487711417822511069115216877289620166791519850664075603415075253378926647544759566610 (-1773562357740601143369/500000000000000000000:ℚ) true))))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3050962298634368306253378187597065037646964911612483970007111034004494143576202587495212290819800147860370599481641032652836809047950141345653073991106018889835228066980154725837517161000099746408733008636682719783979571196307001477678359091265665 (-1764009739326859773819/500000000000000000000:ℚ) true))
  (.split 1 false
  (.split 2 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3057976242362885190489635679246843934133543905629085548075541326440236392428062802272078990656635570390980679797591563980368789080594338854018904519161991281680533553065043931232961193078432804407665991517965572508673825540805243935959123266478209 (-1761038367235588126383/500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1025666765784167421945130522821732512558447220456821605000980684787838798677226130608009270937142295388192319174046508115464743562217700179385730740205959230254220936477735195701065786327559439960465625047943927728964859195479723475012630843425047 (-677511539181084251104168401/190662625000000000000000000:ℚ) true)))
  (.split 2 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3050514161180001844614171101394374328243373949221479207912994618792215924588917664000223828654018866631201375190890259146919250337989102172319650597242804417964030011471146215497252316309100518559868404635780783478590659714135366946338483073376385 (-107182358410933120975196853/30506020000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1166928130606099596298304278224204392933238482860724209177021496212251637644472240698969789146142444416697929377168216130318084610879064098372599327937678068343040854610242204735027897899197545931198272756984457507520619026268655261327562695815447 (-542826917398348230380503731/152530100000000000000000000:ℚ) true))))))))

private theorem localReplay466_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay466_model.capPower j) (localReplay466_model.caps j) (3:ℚ) := by
  decide +kernel

private def localReplay466_directCaps : Array ℕ := #[365890692964337794224680, 266199829662669384713303, 340050316767904405275804, 541092966930245942237494, 647280847724080308874, 661278159709142416548, 502684954446864493758995, 1111748575128226342394299, 391893234028198412731621, 376660230357517934394961, 344479163537266758344, 178866720705806049980848, 815013399336091196921, 407652372823841919502114, 364050881590593776498410, 742713281314892273565104, 38910122120717448357758, 818298977612630673138716, 372147029047356363818242, 3940131053379390726067, 494009715302812416665428, 12227873170303326796416, 776358936713472317089787, 11667336902300898619606, 763494638729593343220020, 486393119525309525885139, 9897080113548003161458, 777631726082806341228483, 490985097780564252353321, 149852966426808466714194, 292058338938233706406212, 420238897717885320872492, 491924368575385041873423, 1158641592977560630, 201838556774095847487764, 654719215003597968111833, 122737577371487353816, 646890427869449697170574, 574977338985983133610663, 549451242497789630001242, 338379174536289101242625, 201003264734343740276994, 235435751084643821279, 298405892109446320075465, 674410952184620499333081, 5300867074514419351848, 44750734822228643880, 542282178313178532107586, 10293702681181739475896, 1546098699776107517447, 840866388471559877683418, 838364170399579789847582, 1036933768175223497094670, 2487163780416839265856, 864646331067560408306570, 587897391671761916917271, 511710059912408585382331, 71123637547318023659301, 128763990471732164012528, 655073378472953154424312, 230993912319235178214271, 716541225259357115648325, 254736321861992857520236, 512943197258840012241388, 297360919998930676700631, 122904914706564348663558, 246256944358020749344088, 126517396476219131203485, 221457815971963801679198, 190063853715883487051496, 739441343444378665008017, 385318688707627308632714, 741958946048931732773198, 493683834632831146526273, 142082285792003775370267, 160504314468482263372836, 129246054610921393991981, 95588241529808057402548, 418527881236527091499856, 397565525349230832585314, 511488221241782850014329, 755649887218271042619133, 362088743655632662585401, 143668904975485080869021, 132124125207369196529552, 603465939064035014726620, 178297443236679557016940, 389406503735878328652654, 836365544693167312205670, 324392304754215236296655, 269246965189746363154652, 378453371108273211240050, 810744585328450888088738, 318798093548688830930345, 277163572724097423539192, 351048588154581285509310, 967946024051422322123014, 466986208332336859540019, 293840978661801333089936, 283336482144136530214869, 508289392633177570766619, 841211022121736367489458, 372952272490296512181931, 410206805229673538648248, 390675450248232119617040, 1044293965049134535090070, 543451979147696920769442, 658275178902065438542466, 755684188425026314405296]

private def localReplay466_directCoeff (j : Fin 109) (i : Fin 3) : ℤ :=
  let code := localReplay466_supportWords[j.val/16]! >>> (86*(j.val%16))
  (((code >>> (2+28*i.val)) % (2^28)):ℤ)-100000000

private def localReplay466_directUpper (j : Fin 109) (i : Fin 3) : ℕ :=
  (localReplay466_directCaps[j.val]! >>> (27*i.val)) % (2^27)

private abbrev localReplay466_directValid (j : Fin 109) : Prop :=
  (∀ i : Fin 3, (localReplay466_directCoeff j i).natAbs≤100000000 ∧
    (localReplay466_directCoeff j i).natAbs^31≤(100000000:ℕ)^10*(localReplay466_directUpper j i)^21) ∧
  localReplay466_directUpper j 0 + localReplay466_directUpper j 1 + localReplay466_directUpper j 2≤100000000

private def localReplay466_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤109) (j : Fin n) :
    Fin 109 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay466_supportThrough32 : ∀ j : Fin 32,localReplay466_directValid (localReplay466_supportIndex 0 (by decide) j) := by
  decide +kernel

private theorem localReplay466_supportThrough64 : ∀ j : Fin 32,localReplay466_directValid (localReplay466_supportIndex 32 (by decide) j) := by
  decide +kernel

private theorem localReplay466_supportThrough96 : ∀ j : Fin 32,localReplay466_directValid (localReplay466_supportIndex 64 (by decide) j) := by
  decide +kernel

private theorem localReplay466_supportThrough109 : ∀ j : Fin 13,localReplay466_directValid (localReplay466_supportIndex 96 (by decide) j) := by
  decide +kernel

private theorem localReplay466_support_checked : ∀ j,localReplay466_directValid j := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : localReplay466_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := localReplay466_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h64 : j.val<64
  · let offset : Fin 32 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay466_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay466_supportThrough64 offset
    rwa [atIndex] at valid
  by_cases h96 : j.val<96
  · let offset : Fin 32 := ⟨j.val-64,by omega⟩
    have atIndex : localReplay466_supportIndex 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := localReplay466_supportThrough96 offset
    rwa [atIndex] at valid
  by_cases h109 : j.val<109
  · let offset : Fin 13 := ⟨j.val-96,by omega⟩
    have atIndex : localReplay466_supportIndex 96 (by decide) offset=j := by
      apply Fin.ext
      change 96+(j.val-96)=j.val
      omega
    have valid := localReplay466_supportThrough109 offset
    rwa [atIndex] at valid
  omega

private def localReplay466_packedTree0 : ScopedClippedTree 109 26 :=
  .split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3065591114845233857227973473030549802799458014685877453678668290710378007692857732733594023950230341708762504164288414805555895483303419231596469224516472103977171223041832227210615148762333201800588244714928252560820496680485986113582902769012866 (-88694421582425646159/25000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3082793862767985160599378052077767315576438337696783575731694966806881984591006551864547235858001644674363960581011323012595349817291848941311641411447105969230791888345185565114986126697822497252765483601808720519247094186486904772457154998653058 (-135395663368851052979929529/38132525000000000000000000:ℚ) true))

private theorem localReplay466_packedTree0OK : localReplay466_packedTree0.check localReplay466_model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false)=true := by
  decide +kernel

private def localReplay466_packedTree1 : ScopedClippedTree 109 26 :=
  .split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2293686578734068312905846058794298527972307337306211264203778957811504002398392725990464255063415401563737628109870681131380367352086246639229706687304336150745598339794769345177488231596196722939516210945280429215627556592697857537511128636903686 (-142813396344122625730045773/40139500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2422273324418733139055186228151587212159636941049062824578492077124256795769916887059902376095111144990453077186468482346820050709936371223122717781627266821818323970960367722690807734903417279986666624721006915581619129885167234534239236657406218 (-2714602140615217564486163559/762650500000000000000000000:ℚ) true))

private theorem localReplay466_packedTree1OK : localReplay466_packedTree1.check localReplay466_model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 false true).bisect 1 false false)=true := by
  decide +kernel

private def localReplay466_packedTree2 : ScopedClippedTree 109 26 :=
  .split 2 false
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3081768837877449958151191084520208586786252442234194696789109115934571190848148947993227939598554955283344636789009851546012671118256053016685024040845686648373991297222327322425630911169117150836832021636237279410848181438156278630933086317633792 (-169188302823269638377358547/47665656250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3088037422617641470868299329224486144488742670789177248949953082265998573961274017422492282706216042560941451281902872829191582911547155124598583414876122912931154160793012861385002092745253900930236274627853033602218980755900439377854045379219712 (-9493817177717468739095543509/2669276750000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3029248691041636476595527328824054648046767181380510280270091078144189405206816332474612322989877923280826599408578847288273816570428169516296780305591982738082009776600104997239735076375700599422249151243706914216980348364547933647194524162588934 (-673575560675598710598290153/190662625000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2826214814466573600405297270340537253768078860990580161430496702834575236193338448745754005799954383105325454342625486319337387150322658326140156069442339265933342773061817399453251332379591398613591213836116288166890191278909082819723877928190081 (-2707888541853060337109870359/762650500000000000000000000:ℚ) true)))

private theorem localReplay466_packedTree2OK : localReplay466_packedTree2.check localReplay466_model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 false true).bisect 1 false true)=true := by
  decide +kernel

private def localReplay466_packedTree3 : ScopedClippedTree 109 26 :=
  .split 1 false localReplay466_packedTree1 localReplay466_packedTree2

private theorem localReplay466_packedTree3OK : localReplay466_packedTree3.check localReplay466_model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay466_packedTree1OK,localReplay466_packedTree2OK⟩

private def localReplay466_packedTree4 : ScopedClippedTree 109 26 :=
  .split 2 false localReplay466_packedTree0 localReplay466_packedTree3

private theorem localReplay466_packedTree4OK : localReplay466_packedTree4.check localReplay466_model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay466_packedTree0OK,localReplay466_packedTree3OK⟩

private def localReplay466_packedTree5 : ScopedClippedTree 109 26 :=
  .leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3014878937610260575105707592977845674490505234911352411934449302240580522057343254384825963268998205312231532763717508522951038046787503521903248237513622066822289654576694943306593098820716119418338792628007832380279586894191336306611672736641153 (-1324128534639479141216684511/381325250000000000000000000:ℚ) true)

private theorem localReplay466_packedTree5OK : localReplay466_packedTree5.check localReplay466_model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false false)=true := by
  decide +kernel

private def localReplay466_packedTree6 : ScopedClippedTree 109 26 :=
  .leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3066305295656698877374725378174699501773240359223706587928056157418290864230303768232270907793622231158501480781902888928544897374853903421500292717913524265234708757277216452110748815579625398638117007924150932862523734667038360433185314678616193 (-107737192121289810572208423/30506020000000000000000000:ℚ) true)

private theorem localReplay466_packedTree6OK : localReplay466_packedTree6.check localReplay466_model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false true).bisect 2 true false)=true := by
  decide +kernel

private def localReplay466_packedTree7 : ScopedClippedTree 109 26 :=
  .split 1 false
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3059237096170120738929814090026888984028533437819745107387044177476215206010630897898644222648420915608999822382122704395349276136989404676482057257813850900436827705207060750440663302337422900560157275282971860887110611287268469479468888026267778 (-167951317566036836759980063/47665656250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2339377194115523877131809582237035684050393076505096512164153427747907587828352139852751901432631869965024025639573844795531117630309301991649505181112589659788900233941294754252977356519362719370056993024213102443245020450148263146090644440629522 (-540581832012277606813925091/152530100000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3040451710649884355213524764474782957827295754739258454594819829122410796403157122506626710870702513796248108958354611136817801080652202410750606024167588351577915648165096968984543849368705894337181966168125956535606882529687418867225636433342593 (-54717071980090425723/15625000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2292274340161660582962836720142695641583235391583356990668821052342451938286313566970409336187879754775229042671459068004581340389200768832456040484917598999575251487711417822511069115216877289620166791519850664075603415075253378926647544759566610 (-1773562357740601143369/500000000000000000000:ℚ) true)))

private theorem localReplay466_packedTree7OK : localReplay466_packedTree7.check localReplay466_model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false true).bisect 2 true true).bisect 0 true false)=true := by
  decide +kernel

private def localReplay466_packedTree8 : ScopedClippedTree 109 26 :=
  .leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3050962298634368306253378187597065037646964911612483970007111034004494143576202587495212290819800147860370599481641032652836809047950141345653073991106018889835228066980154725837517161000099746408733008636682719783979571196307001477678359091265665 (-1764009739326859773819/500000000000000000000:ℚ) true)

private theorem localReplay466_packedTree8OK : localReplay466_packedTree8.check localReplay466_model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 2 false false)=true := by
  decide +kernel

private def localReplay466_packedTree9 : ScopedClippedTree 109 26 :=
  .split 1 false
  (.split 2 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3057976242362885190489635679246843934133543905629085548075541326440236392428062802272078990656635570390980679797591563980368789080594338854018904519161991281680533553065043931232961193078432804407665991517965572508673825540805243935959123266478209 (-1761038367235588126383/500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1025666765784167421945130522821732512558447220456821605000980684787838798677226130608009270937142295388192319174046508115464743562217700179385730740205959230254220936477735195701065786327559439960465625047943927728964859195479723475012630843425047 (-677511539181084251104168401/190662625000000000000000000:ℚ) true)))
  (.split 2 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3050514161180001844614171101394374328243373949221479207912994618792215924588917664000223828654018866631201375190890259146919250337989102172319650597242804417964030011471146215497252316309100518559868404635780783478590659714135366946338483073376385 (-107182358410933120975196853/30506020000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-6867195453/7626505000:ℚ),(759309547/7626505000:ℚ),(759309547/7626505000:ℚ),(-3/10:ℚ),(0:ℚ),(0:ℚ),(4110903/15253010:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1166928130606099596298304278224204392933238482860724209177021496212251637644472240698969789146142444416697929377168216130318084610879064098372599327937678068343040854610242204735027897899197545931198272756984457507520619026268655261327562695815447 (-542826917398348230380503731/152530100000000000000000000:ℚ) true)))

private theorem localReplay466_packedTree9OK : localReplay466_packedTree9.check localReplay466_model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 2 false true)=true := by
  decide +kernel

private def localReplay466_packedTree10 : ScopedClippedTree 109 26 :=
  .split 2 false localReplay466_packedTree8 localReplay466_packedTree9

private theorem localReplay466_packedTree10OK : localReplay466_packedTree10.check localReplay466_model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false true).bisect 2 true true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay466_packedTree8OK,localReplay466_packedTree9OK⟩

private def localReplay466_packedTree11 : ScopedClippedTree 109 26 :=
  .split 0 true localReplay466_packedTree7 localReplay466_packedTree10

private theorem localReplay466_packedTree11OK : localReplay466_packedTree11.check localReplay466_model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay466_packedTree7OK,localReplay466_packedTree10OK⟩

private def localReplay466_packedTree12 : ScopedClippedTree 109 26 :=
  .split 2 true localReplay466_packedTree6 localReplay466_packedTree11

private theorem localReplay466_packedTree12OK : localReplay466_packedTree12.check localReplay466_model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay466_packedTree6OK,localReplay466_packedTree11OK⟩

private def localReplay466_packedTree13 : ScopedClippedTree 109 26 :=
  .split 2 false localReplay466_packedTree5 localReplay466_packedTree12

private theorem localReplay466_packedTree13OK : localReplay466_packedTree13.check localReplay466_model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay466_packedTree5OK,localReplay466_packedTree12OK⟩

private def localReplay466_packedTree14 : ScopedClippedTree 109 26 :=
  .split 0 true localReplay466_packedTree4 localReplay466_packedTree13

private theorem localReplay466_packedTree14OK : localReplay466_packedTree14.check localReplay466_model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨localReplay466_packedTree4OK,localReplay466_packedTree13OK⟩

private theorem localReplay466_tree_checked : localReplay466_tree.check localReplay466_model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true)=true := by
  rw [show localReplay466_tree=localReplay466_packedTree14 from rfl]
  exact localReplay466_packedTree14OK

private theorem localReplay466_scoped_sound_of_rows {n ns nc : ℕ} {M : ClippedChartReplay n ns nc 0}
    {p : ℝ} {a : ℚ} {X : Matrix3} (base : ClippedRowsHold M p a X) {R : RatioRanges}
    (hR : R.Contains X M.core.orders M.core.signs) (localReplay466_tree : ScopedClippedTree ns nc)
    (banks : localReplay466_tree.BanksSound M p X R) (checking : localReplay466_tree.check M R=true) : False := by
  induction localReplay466_tree generalizing R with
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

private theorem localReplay466_numeric300Collision219ScopedP3D1To31D10FloorShortPairMassPairDeficitRow63D1000DirectSupportTbfGrouped4Support16 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay466_model.core.parameters p X localReplay466_model.core.orders localReplay466_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay466_model.core.signs i (localReplay466_model.core.orders i 0))
    (bank : localReplay466_tree.BanksSound localReplay466_model p X (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true))
    (ranges : (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).Contains X localReplay466_model.core.orders localReplay466_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(3 : ℝ) by norm_num).trans_le hL
  have hCore : ClippedRowsHold localReplay466_model p (3:ℚ) X := by
    refine ⟨chart,by norm_num,(by simpa using hL),localReplay466_cap_checked,mainPos,fun j => Fin.elim0 j,?_,?_⟩
    · simp only [localReplay466_model,asRow,Row.eval]
      simp
    · intro j
      apply lpSupportRow_of_norm_support
      intro x
      have h := localReplay466_support_checked j
      have power (i : Fin 3) :
          (localReplay466_directCoeff j i).natAbs^31 * (100000000:ℕ)^21 ≤
            (localReplay466_directUpper j i)^21 * (100000000:ℕ)^31 := by
        have H := Nat.mul_le_mul_right ((100000000:ℕ)^21) (h.1 i).2
        convert H using 1
        rw [show (31:ℕ)=10+21 from rfl,pow_add]
        ac_rfl
      have bound := integer_support_interval (b := (31/10:ℝ)) (m := 31) (n := 21) (D := 100000000)
        (by norm_num) (by norm_num) pPositive (by norm_num) hU (by norm_num)
        (localReplay466_directCoeff j) (localReplay466_directUpper j) (fun i => (h.1 i).1) power h.2 x
      change (∑ i : Fin 3, (((localReplay466_directCoeff j i : ℚ)/100000000 : ℚ) : ℝ)*x i) ≤ lpNorm p x
      norm_num only [Nat.cast_ofNat] at bound
      simpa only [Rat.cast_div,Rat.cast_intCast,Rat.cast_ofNat] using bound
  exact localReplay466_scoped_sound_of_rows hCore ranges localReplay466_tree bank localReplay466_tree_checked

theorem exclude300Collision219ScopedP3D1To31D10FloorShortPairMassPairDeficitRow63D1000DirectSupportTbfGrouped4Support16 {p : ℝ} (P : PairSignMatrix) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ))
    (ordered : OrderedChart p (localReplay466_model.core.parameters.k:ℝ) (localReplay466_model.core.parameters.A:ℝ)
      (localReplay466_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay466_model.core.orders localReplay466_model.core.signs)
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
    (region : (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).Contains (pairOrbitRow P) localReplay466_model.core.orders localReplay466_model.core.signs) : False := by
  have hA : (localReplay466_model.core.parameters.A:ℝ)<3 := by
    change (((2525301/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<localReplay466_model.core.parameters.k := by
    change (1:ℝ)<(((27331/25000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<localReplay466_model.core.parameters.d := by
    change (0:ℝ)<(((693361/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay466_model.core.parameters.firstTail:ℝ)=(251984209979/200000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)=(251984209979/200000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay466_model.core.parameters.firstTail:ℝ)+(localReplay466_model.core.parameters.secondTail:ℝ)=(576899828123/400000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)+(((14586281633/80000000000:ℚ):ℚ):ℝ)=(576899828123/400000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (3 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(251984209979/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(3:ℚ)) ⟨251984209979, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(576899828123/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(3:ℚ)) ⟨576899828123, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay466_model.core.signs i (localReplay466_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply localReplay466_numeric300Collision219ScopedP3D1To31D10FloorShortPairMassPairDeficitRow63D1000DirectSupportTbfGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  constructor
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

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000

theorem exclude300Collision219ScopedP3D1To31D10FloorShortPairMassPairDeficitRow63D1000DirectSupportCover {p : ℝ} (P : PairSignMatrix) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ))
    (ordered : OrderedChart p (((27331/25000:ℚ):ℚ):ℝ) (((2525301/1000000:ℚ):ℚ):ℝ)
      (((693361/1000000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,true,false],![true,true,true]])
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
    (region : (tailRatioRanges (1:ℚ)).Contains (pairOrbitRow P) ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,true,false],![true,true,true]]) : False := by
  rcases (tailRatioRanges (1:ℚ)).covers_bisection region 0 false with region | region
  · exact exclude300Collision219ScopedP3D1To31D10FloorShortPairMassPairDeficitRow63D1000DirectSupportTaGrouped4Support16 P hL hU ordered floor pairFloor0 pairFloor1 pairFloor2 massCap region
  · rcases ((tailRatioRanges (1:ℚ)).bisect 0 false true).covers_bisection region 1 false with region | region
    · rcases (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).covers_bisection region 0 true with region | region
      · exact exclude300Collision219ScopedP3D1To31D10FloorShortPairMassPairDeficitRow63D1000DirectSupportTbecGrouped4Support16 P hL hU ordered floor pairFloor0 pairFloor1 pairFloor2 massCap region
      · exact exclude300Collision219ScopedP3D1To31D10FloorShortPairMassPairDeficitRow63D1000DirectSupportTbedGrouped4Support16 P hL hU ordered floor pairFloor0 pairFloor1 pairFloor2 massCap region
    · exact exclude300Collision219ScopedP3D1To31D10FloorShortPairMassPairDeficitRow63D1000DirectSupportTbfGrouped4Support16 P hL hU ordered floor pairFloor0 pairFloor1 pairFloor2 massCap region

end HlawkaSchatten.MiddlePrimal
end

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6
open scoped BigOperators

namespace HlawkaSchatten.MiddlePrimal.PortableBridgePair68_219

set_option autoImplicit false

def indices : Fin 2 → Fin 409 := ![68,219]

theorem exclude {p κ : ℝ} {P : PairSignMatrix} (i : Fin 2)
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
      (representativePattern (68 : Fin 409)).1 (representativePattern (68 : Fin 409)).2 at fixed
    change (tailRatioRanges (1 : ℚ)).Contains (pairOrbitRow P) (representativePattern (68 : Fin 409)).1 (representativePattern (68 : Fin 409)).2 at ranges
    have pattern : representativePattern (68 : Fin 409) = (![![0,1,2],![0,1,2],![1,0,2]], ![![true,true,true],![true,false,true],![true,false,false]]) := by decide +kernel
    rw [pattern] at fixed ranges
    exact exclude300Collision68ScopedP3D1To31D10FloorShortPairMassPairDeficitRow63D1000DirectSupportCover P ha hb
      (by simpa only [Rat.cast_div, Rat.cast_ofNat] using fixed) floor pairFloor0 pairFloor1 pairFloor2 massCap ranges
  · change OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) (pairOrbitRow P)
      (representativePattern (219 : Fin 409)).1 (representativePattern (219 : Fin 409)).2 at fixed
    change (tailRatioRanges (1 : ℚ)).Contains (pairOrbitRow P) (representativePattern (219 : Fin 409)).1 (representativePattern (219 : Fin 409)).2 at ranges
    have pattern : representativePattern (219 : Fin 409) = (![![0,1,2],![0,2,1],![1,2,0]], ![![true,true,true],![true,true,false],![true,true,true]]) := by decide +kernel
    rw [pattern] at fixed ranges
    exact exclude300Collision219ScopedP3D1To31D10FloorShortPairMassPairDeficitRow63D1000DirectSupportCover P ha hb
      (by simpa only [Rat.cast_div, Rat.cast_ofNat] using fixed) floor pairFloor0 pairFloor1 pairFloor2 massCap ranges

end HlawkaSchatten.MiddlePrimal.PortableBridgePair68_219

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal

theorem solution (p : ℝ) (ha : 3 ≤ p) (hb : p ≤ 31/10) (j : Fin 2) :
    Lower300Adverse p ((![68,219] : Fin 2 → Fin 409) j) := by
  intro κ P _ state chart
  exact PortableBridgePair68_219.exclude j ha hb state chart

#print axioms solution
