-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate.original_middle_trial_close
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T02:26:56.655962+00:00
-- url     : https://prove2.me/submissions/13a9b248-f187-49e1-867b-56177fedf0a6

import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_9f.hex_bb.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ArithmeticGraph
import Definitions.hex_d0.hex_50.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_DirectAllocation
import Definitions.hex_06.hex_5d.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_DirectCoefficientFrame
import Definitions.hex_7e.hex_ce.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_DirectCoefficientMathematics
import Definitions.hex_bd.hex_d6.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_DirectEndpointMiddleFrameV3
import Definitions.hex_01.hex_11.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_DirectEndpointMiddleMathematicsV3
import Definitions.hex_b7.hex_f4.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_DirectEndpointMiddlePaymentsV3
import Definitions.hex_e7.hex_f4.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_DirectEndpointMiddleTemplate
import Definitions.hex_7a.hex_dc.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_DirectUniformCurvature
import Definitions.hex_6a.hex_3d.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_EndpointFinal_EndpointGuards
import Definitions.hex_d0.hex_83.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_EndpointNormalizedValues541
import Definitions.hex_a6.hex_67.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_NormalizedModelFrameV2_BoundsAt
import Definitions.hex_4c.hex_28.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ProjectedEndpointMathematicsV3
import Definitions.hex_a3.hex_a7.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_SourceTemplateDefinitions
import Definitions.hex_e4.hex_80.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_CyclicCoordinates
import Definitions.hex_1c.hex_f7.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_LargePairBase
import Definitions.hex_80.hex_74.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_LargePairChart
import Definitions.hex_55.hex_83.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_LargePairKernelFunction
import Definitions.hex_41.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_LargePairResponse
import Definitions.hex_7d.hex_3c.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_PairChart
import Definitions.hex_8a.hex_4a.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_SmallPairUnitPhysical
import Definitions.hex_5d.hex_45.Def_HlawkaDiagonal_v1_Data_AboveExponent_Cyclic_CostValues
import Definitions.hex_89.hex_6e.Def_HlawkaDiagonal_v1_Data_AboveExponent_Cyclic_ReferenceData
import Definitions.hex_bb.hex_1b.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_CriticalExponent
import Definitions.hex_bf.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
import Definitions.hex_08.hex_33.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpData
import Definitions.hex_6c.hex_44.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpReciprocal
import Definitions.hex_01.hex_0a.Def_HlawkaDiagonal_v1_IntervalPredicates
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.GetD
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sign.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Sign
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed
import Theorems.hex_f9.hex_07.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ArithmeticGraph_graphCheck_sound
import Theorems.hex_8c.hex_e8.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_DirectCoefficientTemplate_original_direct_trial_close
import Theorems.hex_d5.hex_f0.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_DirectEndpointMiddleTemplate_endpoint_values_enclosed
import Theorems.hex_fb.hex_17.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_DirectEndpointMiddleTemplate_eval_skeleton
import Theorems.hex_aa.hex_5a.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_EndpointFinal_all_endpoint_guards_sound
import Theorems.hex_77.hex_c3.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_EndpointNormalizedModel541_normalized_model
import Theorems.hex_25.hex_d0.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_GraphWitnessErasure_templateCheck_sound
import Theorems.hex_98.hex_77.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_NormalizedModelFrame_contains_at
import Theorems.hex_f2.hex_93.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ProjectedEndpointTemplate_base_32
import Theorems.hex_de.hex_44.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ProjectedEndpointTemplate_base_46
import Theorems.hex_49.hex_c3.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ProjectedEndpointTemplate_endpointR_eq_largePairR
import Theorems.hex_58.hex_b4.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ProjectedEndpointTemplate_endpointValue_eq_largePairK1
import Theorems.hex_cf.hex_f2.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_cyclicReference_norms
import Theorems.hex_48.hex_7a.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_normalized_reference_pair_length

namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.GraphWitnessErasure
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.GraphWitnessErasure
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.NormalizedModelFrame
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.NormalizedModelFrame
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SourceTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SourceTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
namespace HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
end HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure
set_option maxRecDepth 65536
private theorem direct_middle_small_eq {p tau : ℝ} (hp3 : 3 ≤ p) (hp34 : p ≤ (17/5 : ℝ)) :
    smallPairCoefficient p (normalizedModel p tau 0).r (normalizedModel p tau 0).C (3/10) =
      smallValue p tau := by
  by_cases hp : p ≤ 3
  · have he : p=3 := le_antisymm hp hp3
    subst p
    norm_num [smallPairCoefficient,smallValue,largePairB]
    <;> ring_nf <;> simp
  · simp only [smallPairCoefficient,if_pos hp34,if_neg hp,one_mul,smallValue,largePairB]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure
set_option maxRecDepth 65536
private theorem actual_model_789 (B : Fin 1080 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    v789 B thetaQ Dq p tau mu = (3/10 : ℝ)/largePairB p (3/10)-(2 : ℝ)^(1/p)*(normalizedModel p tau 0).r := by
  norm_num [v789, v788, v787, v764, v763, v762, v761, v760, v759, v758, v757, v756, v786, v785, v781, v780, v779, v778, v777, v776, v775, v774, v773, v770, v769, v772, v771, v784, v783, v782, v754,EndpointNormalizedModel541.v0,
    ProjectedEndpointTemplate.base_32,ProjectedEndpointTemplate.base_46,normalizedModel,largePairB,
    div_eq_mul_inv,sub_eq_add_neg]
  <;> ring_nf <;> simp
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure
set_option maxRecDepth 65536
private theorem actual_model_856 (B : Fin 1080 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    v856 B thetaQ Dq p tau mu = (2 : ℝ)^(1/p)*(normalizedModel p tau 0).C*(3/10 : ℝ)^(p-1)-2*(normalizedModel p tau 0).r^(p-1) := by
  norm_num [v856, v855, v854, v851, v853, v852, v850, v849, v768, v767, v766, v765, v848, v754, v847, v764, v763, v762, v761, v760, v759, v758, v757, v756,EndpointNormalizedModel541.v0,
    ProjectedEndpointTemplate.base_32,ProjectedEndpointTemplate.base_46,normalizedModel,largePairB,
    div_eq_mul_inv,sub_eq_add_neg]
  <;> ring_nf <;> simp
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem model_925 (B : Fin 1080 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    v925 B thetaQ Dq p tau mu = ProjectedEndpointTemplate.endpointR p tau (3/10) := by
  norm_num [v925, v924, v923, v922, v921, v920, v919, v918, v917, v916, v915, v914, v913, v912, v911, v910, v909, v908, v907, v906, v905, v904, v903, v902, v901, v900, v899, v869, v868, v867, v866, v865, v864, v863, v862, v861, v860, v859, v858, v857, v768, v767, v766, v765, v764, v763, v762, v761, v760, v759, v758, v757, v756, v754, smallValue, ProjectedEndpointTemplate.endpointValue,
    ProjectedEndpointTemplate.endpointR, ProjectedEndpointTemplate.endpointDistance,
    lo, hi, cd, co, cw, fixedM, fixedZ, fixedGoal, prefixBounds, DirectCoefficientTemplate.prefixBounds,
    ProjectedCoefficientTemplate.v103, EndpointNormalizedModel541.v0,
    ProjectedEndpointTemplate.base_32, ProjectedEndpointTemplate.base_46, normalizedModel,
    div_eq_mul_inv, sub_eq_add_neg] <;> ring <;> simp
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate


namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure
set_option maxRecDepth 65536
private theorem original_direct_middle_q_conditions {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true)
    (hsmall : (⟨13,789⟩ : NamedGuard) ∈ guards)
    (hR : (⟨14,925⟩ : NamedGuard) ∈ guards) (hG : (⟨20,856⟩ : NamedGuard) ∈ guards) :
    (2 : ℝ)^(1/p)*(normalizedModel p tau 0).r ≤ (3/10 : ℝ)/largePairB p (3/10) ∧
      0 < largePairR p (normalizedModel p tau 0).r (normalizedModel p tau 0).C ((2 : ℝ)^(1/p)) (3/10) ∧
      2*(normalizedModel p tau 0).r^(p-1) ≤
        (2 : ℝ)^(1/p)*(normalizedModel p tau 0).C*(3/10 : ℝ)^(p-1) := by
  obtain ⟨ys,heval,_hrel,hn⟩ := graphCheck_sound hinputs hcheck
  have hfull : evalGraph [p,tau,mu] nodes = some (values (actualBounds nodes) thetaQ Dq p tau mu) :=
    (templateCheck_sound hshape [p,tau,mu]).trans (eval_skeleton (actualBounds nodes) thetaQ Dq p tau mu)
  have hy : ys=values (actualBounds nodes) thetaQ Dq p tau mu := Option.some.inj (heval.symm.trans hfull)
  subst ys
  refine ⟨?_,?_,?_⟩
  · obtain ⟨x,hx,hpos⟩ := hn ⟨13,789⟩ hsmall
    change some (v789 (actualBounds nodes) thetaQ Dq p tau mu) = some x at hx
    rw [actual_model_789] at hx
    have he := Option.some.inj hx
    have hh : 0 ≤ (3/10 : ℝ)/largePairB p (3/10)-(2 : ℝ)^(1/p)*(normalizedModel p tau 0).r := by
      simpa [← he,guardHolds,(show guardStrict (13 : Fin 43)=false by decide)] using hpos
    exact sub_nonneg.mp hh
  · obtain ⟨x,hx,hpos⟩ := hn ⟨14,925⟩ hR
    change some (v925 (actualBounds nodes) thetaQ Dq p tau mu) = some x at hx
    rw [model_925] at hx
    have he := Option.some.inj hx
    have hh : 0 < ProjectedEndpointTemplate.endpointR p tau (3/10) := by
      simpa [← he,guardHolds,(show guardStrict (14 : Fin 43)=true by decide)] using hpos
    simpa only [ProjectedEndpointTemplate.endpointR_eq_largePairR p tau (3/10) (by norm_num)] using hh
  · obtain ⟨x,hx,hpos⟩ := hn ⟨20,856⟩ hG
    change some (v856 (actualBounds nodes) thetaQ Dq p tau mu) = some x at hx
    rw [actual_model_856] at hx
    have he := Option.some.inj hx
    have hh : 0 ≤ (2 : ℝ)^(1/p)*(normalizedModel p tau 0).C*(3/10 : ℝ)^(p-1)-
        2*(normalizedModel p tau 0).r^(p-1) := by
      simpa [← he,guardHolds,(show guardStrict (20 : Fin 43)=false by decide)] using hpos
    exact sub_nonneg.mp hh
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Set
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph SourceTemplate NormalizedModelFrame
set_option maxRecDepth 65536
private theorem middle_paid_allocation {nodes : List Node} {thetaQ Dq : ℚ} {p tau : ℝ}
    (hpaid : Payments (actualBounds nodes) thetaQ Dq p tau) :
    1/DirectCoefficientTemplate.directDiagonal (DirectCoefficientTemplate.actualBounds nodes)+
      (DirectCoefficientTemplate.hi (DirectCoefficientTemplate.actualBounds nodes) 1)^2/
        (2*DirectCoefficientTemplate.directOther (DirectCoefficientTemplate.actualBounds nodes)) ≤ (Dq : ℝ) ∧
      0 < DirectCoefficientTemplate.directFixedM (DirectCoefficientTemplate.actualBounds nodes) Dq ∧
      0 < DirectCoefficientTemplate.directFixedZ (DirectCoefficientTemplate.actualBounds nodes) Dq := by
  exact ⟨hpaid.D0_le,hpaid.M_pos,hpaid.Z_pos⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Set
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph SourceTemplate NormalizedModelFrame
set_option maxRecDepth 65536
private theorem original_middle_pair_length_floor {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true) :
    lo (actualBounds nodes) 68 ≤ (normalizedModel p tau 0).PStar := by
  have hr := endpoint_values_enclosed thetaQ Dq p tau mu hinputs hcheck hshape
  have hb := contains_at hr 68 (by change 68 < 1080; decide)
  change Contains (boundsAt nodes 68) (EndpointNormalizedModel541.v68 p tau mu) at hb
  have he : EndpointNormalizedModel541.v68 p tau mu = (normalizedModel p tau mu).PStar := by
    simpa only [EndpointNormalizedModel541.interpretedModel] using
      congrArg RealNormalizedRoots.PStar (EndpointNormalizedModel541.normalized_model p tau mu)
  rw [he] at hb
  exact hb.1
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Set
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph SourceTemplate NormalizedModelFrame
set_option maxRecDepth 65536
private theorem original_middle_scalar_payments {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true)
    (hpaid : Payments (actualBounds nodes) thetaQ Dq p tau)
    (hp3 : 3 ≤ p) (hp34 : p ≤ (17/5 : ℝ)) (ht : tau ∈ Ioo (1/2 : ℝ) 1)
    (htheta : 0 < (thetaQ : ℝ)) :
    smallPairCoefficient p (normalizedModel p tau 0).r (normalizedModel p tau 0).C (3/10)/
      (normalizedModel p tau 0).PStar ≤
        4*(thetaQ : ℝ)*DirectCoefficientTemplate.directFixedZ (DirectCoefficientTemplate.actualBounds nodes) Dq ∧
      max (largePairK1 p (normalizedModel p tau 0).r (normalizedModel p tau 0).C ((2 : ℝ)^(1/p)) (3/10))
        (largePairK1 p (normalizedModel p tau 0).r (normalizedModel p tau 0).C ((2 : ℝ)^(1/p)) (17/25))/
          (normalizedModel p tau 0).PStar ≤
            4*(thetaQ : ℝ)*DirectCoefficientTemplate.directFixedZ (DirectCoefficientTemplate.actualBounds nodes) Dq := by
  let B := actualBounds nodes
  let cy := normalizedModel p tau 0
  have hp2 : 2 < p := by linarith only [hp3]
  have hm : 0 < cy.PStar := by
    rw [normalized_reference_pair_length hp2 ht]
    exact (cyclicReference_norms hp2 ht).2.2.1
  have hf := original_middle_pair_length_floor thetaQ Dq p tau mu hinputs hcheck hshape
  have hz : 0 < fixedZ B Dq := hpaid.Z_pos
  have hmul := mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ 4*(thetaQ : ℝ)*fixedZ B Dq)
  have hgoal : fixedGoal B thetaQ Dq ≤ 4*(thetaQ : ℝ)*cy.PStar*fixedZ B Dq := by
    change 4*(thetaQ : ℝ)*lo B 68*fixedZ B Dq ≤ 4*(thetaQ : ℝ)*cy.PStar*fixedZ B Dq
    change 4*(thetaQ : ℝ)*fixedZ B Dq*lo B 68 ≤ 4*(thetaQ : ℝ)*fixedZ B Dq*cy.PStar at hmul
    nlinarith only [hmul]
  have hs := hpaid.small_strict.le.trans hgoal
  have hl := hpaid.large_strict.le.trans hgoal
  rw [ProjectedEndpointTemplate.endpointValue_eq_largePairK1 p tau (3/10) ht.2.le (by norm_num),
    ProjectedEndpointTemplate.endpointValue_eq_largePairK1 p tau (17/25) ht.2.le (by norm_num)] at hl
  change smallPairCoefficient p cy.r cy.C (3/10)/cy.PStar ≤ 4*(thetaQ : ℝ)*fixedZ B Dq ∧
    max (largePairK1 p cy.r cy.C ((2 : ℝ)^(1/p)) (3/10))
      (largePairK1 p cy.r cy.C ((2 : ℝ)^(1/p)) (17/25))/cy.PStar ≤ 4*(thetaQ : ℝ)*fixedZ B Dq
  constructor
  · rw [direct_middle_small_eq hp3 hp34]
    apply (div_le_iff₀ hm).mpr
    nlinarith only [hs]
  · apply (div_le_iff₀ hm).mpr
    nlinarith only [hl]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate


namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Set
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536
theorem _root_.solution {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hfull : endpointTemplateCheck nodes thetaQ Dq = true)
    (hdirect : DirectCoefficientTemplate.directTemplateCheck nodes thetaQ = true)
    (hpaid : Payments (actualBounds nodes) thetaQ Dq p tau)
    (hbase : ∀ g ∈ ([⟨27,11⟩,⟨34,22⟩,⟨29,47⟩] : List NamedGuard), g ∈ guards)
    (hscalar0 : ∀ g ∈ ([⟨12,128⟩,⟨11,140⟩,⟨10,149⟩] : List NamedGuard), g ∈ guards)
    (hscalar1 : ∀ g ∈ ([⟨12,380⟩,⟨11,392⟩,⟨10,401⟩] : List NamedGuard), g ∈ guards)
    (hscalar2 : ∀ g ∈ ([⟨12,626⟩,⟨11,633⟩,⟨10,642⟩] : List NamedGuard), g ∈ guards)
    (hcommon : ∀ g ∈ ([⟨22,749⟩,⟨23,752⟩,⟨24,753⟩] : List NamedGuard), g ∈ guards)
    (hfloor : (3 : ℝ) ≤ DirectCoefficientTemplate.lo (DirectCoefficientTemplate.actualBounds nodes) 0)
    (hbracket : (⟨40,120⟩ : NamedGuard) ∈ guards) (hsmall : (⟨13,789⟩ : NamedGuard) ∈ guards)
    (hR : (⟨14,925⟩ : NamedGuard) ∈ guards) (hG : (⟨20,856⟩ : NamedGuard) ∈ guards)
    (row : ℕ × ℚ × ℚ) (hrow : row ∈ EndpointFinal.guardRows)
    (hep : (row.2.1 : ℝ) ≤ p) (hrUpper : (normalizedModel p tau 0).r ≤ (row.2.2 : ℝ))
    (hp3 : 3 ≤ p) (hp34 : p ≤ (17/5 : ℝ)) (ht : tau ∈ Ioo (7/10 : ℝ) 1)
    (hmu0 : 0 ≤ mu) (hmu1 : mu ≤ 1) (htheta : 0 < (thetaQ : ℝ))
    (X : SharpTriple p) (hN : ∀ i, (19/50 : ℝ) ≤ _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X.inputs i))
    (hdiag : ∀ i, X.inputs i i ≤ 0) (hother : ∀ i m, m ≠ i → 0 ≤ X.inputs i m)
    (hW : ∀ m, 0 ≤ stationarityTotal X.inputs m) (hhead : ∀ i, 0 < stationarityPair X.inputs i i)
    (hTV : ∀ i, pairOffNorm p (cyclicCoordinates i
      (fun m => stationarityPair X.inputs i m/_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair X.inputs i))) ≤ 17/25)
    (hpC : criticalExponent < p) (hcost : cyclicCostPerInput p mu tau = 0)
    (hslope : cyclicCostSlope p mu tau = 0) : mu ≤ sharpReciprocal p := by
  have htHalf : tau ∈ Ioo (1/2 : ℝ) 1 := ⟨by linarith only [ht.1],ht.2⟩
  have hr : 0 ≤ (normalizedModel p tau 0).r := by change 0 ≤ (1-tau)/2; linarith only [ht.2]
  have ha := middle_paid_allocation hpaid
  have hpay := original_middle_scalar_payments thetaQ Dq p tau mu hinputs hcheck hfull hpaid
    hp3 hp34 htHalf htheta
  have hq := original_direct_middle_q_conditions thetaQ Dq p tau mu hinputs hcheck hfull hsmall hR hG
  have hg := EndpointFinal.all_endpoint_guards_sound row hrow hep hr hrUpper
  exact DirectCoefficientTemplate.original_direct_trial_close thetaQ Dq p tau mu (17/25)
    hinputs hcheck hdirect hbase hscalar0 hscalar1 hscalar2 hcommon hfloor ha.1 ha.2.1
    (by linarith only [hp3]) (by linarith only [hp34]) ht hmu0 hmu1 htheta
    (le_refl _) (by norm_num) hq.1 hpay.1 hpay.2 hq.2.1 hg.1 hq.2.2 hg.2.le
    X hN hdiag hother hW hhead hTV hpC hbracket hcost hslope
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
