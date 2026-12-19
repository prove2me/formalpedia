-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate.right_paid
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-15T14:46:36.046694+00:00
-- url     : https://prove2.me/submissions/4f44febd-583d-4c99-bdef-4699af689d24

import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_9f.hex_bb.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ArithmeticGraph
import Definitions.hex_3e.hex_32.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_LocalTrialEnclosuresV2
import Definitions.hex_f5.hex_38.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_LocalTrialFrameV2
import Definitions.hex_47.hex_5e.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_LocalTrialMathematicsV2
import Definitions.hex_02.hex_13.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_LocalTrialPayments
import Definitions.hex_6f.hex_e7.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_LocalTrialTemplate
import Definitions.hex_d4.hex_f5.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_LocalTrialUniformEnclosures
import Definitions.hex_a6.hex_67.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_NormalizedModelFrameV2_BoundsAt
import Definitions.hex_01.hex_0a.Def_HlawkaDiagonal_v1_IntervalPredicates
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.GetD
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sign.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Sign
import Mathlib.Topology.Order.Compact
import Theorems.hex_51.hex_15.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_LocalTrialEnclosures_point_endpoint_bounds
import Theorems.hex_6e.hex_88.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_LocalTrialTemplate_gamma_bounds
import Theorems.hex_c0.hex_7c.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_LocalTrialTemplate_local_values_enclosed
import Theorems.hex_b9.hex_59.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_NormalizedModelFrame_boundsAt_take
import Theorems.hex_98.hex_77.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_NormalizedModelFrame_contains_at

set_option autoImplicit false
open scoped BigOperators Topology ContDiff
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph.Indexed
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph.Indexed
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell541V2
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell541V2
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointSourceNormalized541
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointSourceNormalized541
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ExtraGraphGuards
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ExtraGraphGuards
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.GraphPrefixSemantics
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.GraphPrefixSemantics
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.GraphWitnessErasure
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.GraphWitnessErasure
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HalfPowerTrace
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HalfPowerTrace
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialEnclosures
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialEnclosures
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.NormalizedModelFrame
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.NormalizedModelFrame
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SemanticAuxiliary
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SemanticAuxiliary
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SourceTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SourceTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.VaryingPowerTrace
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.VaryingPowerTrace
namespace HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
end HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialEnclosures
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialEnclosures
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.NormalizedModelFrame
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.NormalizedModelFrame
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
namespace HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
end HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate LocalTrialEnclosures
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private noncomputable def lowerLine (B : Fin 257 → RatBounds) (P : Parameters) : ℝ :=
  (2-(P.l:ℝ))*(lo B 26+lo B 79*((P.B:ℝ)-(P.A:ℝ)))+
    (P.l:ℝ)*gammaLo B*(2-(P.B:ℝ))-2*hi B 68
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate LocalTrialEnclosures
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private noncomputable def rightSlope (B : Fin 257 → RatBounds) (P : Parameters) : ℝ :=
  (2-(P.u:ℝ))*lo B 214+2*lo B 236-(P.u:ℝ)*gammaHi B
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate LocalTrialEnclosures
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem model_161 (B : Fin 257 → RatBounds) (P : Parameters) :
    v161 B P = trialNorm 2 1 (P.B:ℝ) (P.E:ℝ) := by
  norm_num [v161, v160, v159, v158, v157, v156, v155, v154, v153, v152, v151, trialNorm, lo, hi, gammaLo, gammaHi,
    Rat.cast_inv, Rat.cast_sub, Rat.cast_div, div_eq_mul_inv, sub_eq_add_neg, lowerLine, rightSlope] <;> ring <;> simp
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate LocalTrialEnclosures
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem model_173 (B : Fin 257 → RatBounds) (P : Parameters) :
    v173 B P = trialNorm 2 1 (P.B:ℝ) (P.e:ℝ) := by
  norm_num [v173, v172, v171, v170, v169, v168, v167, v166, v165, v164, v163, trialNorm, lo, hi, gammaLo, gammaHi,
    Rat.cast_inv, Rat.cast_sub, Rat.cast_div, div_eq_mul_inv, sub_eq_add_neg, lowerLine, rightSlope] <;> ring <;> simp
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate LocalTrialEnclosures
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem model_188 (B : Fin 257 → RatBounds) (P : Parameters) :
    v188 B P = trialNorm 1 2 ((1-(P.B:ℝ))/2) (P.E:ℝ) := by
  norm_num [v188, v187, v186, v185, v184, v183, v182, v181, v180, v179, v178, v177, v176, v175, trialNorm, lo, hi, gammaLo, gammaHi,
    Rat.cast_inv, Rat.cast_sub, Rat.cast_div, div_eq_mul_inv, sub_eq_add_neg, lowerLine, rightSlope] <;> ring <;> simp
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate LocalTrialEnclosures
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem model_203 (B : Fin 257 → RatBounds) (P : Parameters) :
    v203 B P = trialNorm 1 2 ((1-(P.B:ℝ))/2) (P.e:ℝ) := by
  norm_num [v203, v202, v201, v200, v199, v198, v197, v196, v195, v194, v193, v192, v191, v190, trialNorm, lo, hi, gammaLo, gammaHi,
    Rat.cast_inv, Rat.cast_sub, Rat.cast_div, div_eq_mul_inv, sub_eq_add_neg, lowerLine, rightSlope] <;> ring <;> simp
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate LocalTrialEnclosures
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem model_214 (B : Fin 257 → RatBounds) (P : Parameters) :
    v214 B P = ((P.B:ℝ)/hi B 173)^((P.E:ℝ)-1) := by
  norm_num [v214, v213, v212, v211, v210, v209, v208, v207, v206, v205, v174, trialNorm, lo, hi, gammaLo, gammaHi,
    Rat.cast_inv, Rat.cast_sub, Rat.cast_div, div_eq_mul_inv, sub_eq_add_neg, lowerLine, rightSlope] <;> ring <;> simp
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate LocalTrialEnclosures
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem model_225 (B : Fin 257 → RatBounds) (P : Parameters) :
    v225 B P = ((P.B:ℝ)/lo B 161)^((P.e:ℝ)-1) := by
  norm_num [v225, v224, v223, v222, v221, v220, v219, v218, v217, v216, v162, trialNorm, lo, hi, gammaLo, gammaHi,
    Rat.cast_inv, Rat.cast_sub, Rat.cast_div, div_eq_mul_inv, sub_eq_add_neg, lowerLine, rightSlope] <;> ring <;> simp
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate LocalTrialEnclosures
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem model_236 (B : Fin 257 → RatBounds) (P : Parameters) :
    v236 B P = (((1-(P.B:ℝ))/2)/hi B 203)^((P.E:ℝ)-1) := by
  norm_num [v236, v235, v234, v233, v232, v231, v230, v229, v228, v227, v204, trialNorm, lo, hi, gammaLo, gammaHi,
    Rat.cast_inv, Rat.cast_sub, Rat.cast_div, div_eq_mul_inv, sub_eq_add_neg, lowerLine, rightSlope] <;> ring <;> simp
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate LocalTrialEnclosures
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem model_247 (B : Fin 257 → RatBounds) (P : Parameters) :
    v247 B P = (((1-(P.B:ℝ))/2)/lo B 188)^((P.e:ℝ)-1) := by
  norm_num [v247, v246, v245, v244, v243, v242, v241, v240, v239, v238, v189, trialNorm, lo, hi, gammaLo, gammaHi,
    Rat.cast_inv, Rat.cast_sub, Rat.cast_div, div_eq_mul_inv, sub_eq_add_neg, lowerLine, rightSlope] <;> ring <;> simp
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate LocalTrialEnclosures
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem model_256 (B : Fin 257 → RatBounds) (P : Parameters) :
    v256 B P = rightSlope B P := by
  norm_num [v256, v255, v254, v253, v252, v251, v250, v249, v237, v215, v115, v15, v14, v13, trialNorm, lo, hi, gammaLo, gammaHi,
    Rat.cast_inv, Rat.cast_sub, Rat.cast_div, div_eq_mul_inv, sub_eq_add_neg, lowerLine, rightSlope] <;> ring <;> simp
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure GraphPrefixSemantics NormalizedModelFrame LocalTrialEnclosures
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bound_161 (mode : Mode) (P : Parameters)
    {nodes : List Node} {guards : List NamedGuard}
    (hcheck : graphCheck [] nodes guards = true) (hshape : localTemplateCheck mode nodes P = true)
    (hindex : 161 < mode.size) :
    Contains (boundsAt nodes 161) (trialNorm 2 1 (P.B:ℝ) (P.E:ℝ)) := by
  have hr := local_values_enclosed mode P hcheck hshape
  have hlen : ((values (actualBounds nodes) P).take mode.size).length = mode.size := by
    cases mode <;> rfl
  have hb := contains_at hr 161 (by rw [hlen]; exact hindex)
  have he : ((values (actualBounds nodes) P).take mode.size).getD 161 0 =
      v161 (actualBounds nodes) P := by
    cases mode <;> simp only [Mode.size] at hindex ⊢ <;> first | omega | rfl
  rw [he, boundsAt_take nodes mode.size 161 hindex, model_161] at hb
  exact hb
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure GraphPrefixSemantics NormalizedModelFrame LocalTrialEnclosures
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bound_173 (mode : Mode) (P : Parameters)
    {nodes : List Node} {guards : List NamedGuard}
    (hcheck : graphCheck [] nodes guards = true) (hshape : localTemplateCheck mode nodes P = true)
    (hindex : 173 < mode.size) :
    Contains (boundsAt nodes 173) (trialNorm 2 1 (P.B:ℝ) (P.e:ℝ)) := by
  have hr := local_values_enclosed mode P hcheck hshape
  have hlen : ((values (actualBounds nodes) P).take mode.size).length = mode.size := by
    cases mode <;> rfl
  have hb := contains_at hr 173 (by rw [hlen]; exact hindex)
  have he : ((values (actualBounds nodes) P).take mode.size).getD 173 0 =
      v173 (actualBounds nodes) P := by
    cases mode <;> simp only [Mode.size] at hindex ⊢ <;> first | omega | rfl
  rw [he, boundsAt_take nodes mode.size 173 hindex, model_173] at hb
  exact hb
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure GraphPrefixSemantics NormalizedModelFrame LocalTrialEnclosures
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bound_188 (mode : Mode) (P : Parameters)
    {nodes : List Node} {guards : List NamedGuard}
    (hcheck : graphCheck [] nodes guards = true) (hshape : localTemplateCheck mode nodes P = true)
    (hindex : 188 < mode.size) :
    Contains (boundsAt nodes 188) (trialNorm 1 2 ((1-(P.B:ℝ))/2) (P.E:ℝ)) := by
  have hr := local_values_enclosed mode P hcheck hshape
  have hlen : ((values (actualBounds nodes) P).take mode.size).length = mode.size := by
    cases mode <;> rfl
  have hb := contains_at hr 188 (by rw [hlen]; exact hindex)
  have he : ((values (actualBounds nodes) P).take mode.size).getD 188 0 =
      v188 (actualBounds nodes) P := by
    cases mode <;> simp only [Mode.size] at hindex ⊢ <;> first | omega | rfl
  rw [he, boundsAt_take nodes mode.size 188 hindex, model_188] at hb
  exact hb
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure GraphPrefixSemantics NormalizedModelFrame LocalTrialEnclosures
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bound_203 (mode : Mode) (P : Parameters)
    {nodes : List Node} {guards : List NamedGuard}
    (hcheck : graphCheck [] nodes guards = true) (hshape : localTemplateCheck mode nodes P = true)
    (hindex : 203 < mode.size) :
    Contains (boundsAt nodes 203) (trialNorm 1 2 ((1-(P.B:ℝ))/2) (P.e:ℝ)) := by
  have hr := local_values_enclosed mode P hcheck hshape
  have hlen : ((values (actualBounds nodes) P).take mode.size).length = mode.size := by
    cases mode <;> rfl
  have hb := contains_at hr 203 (by rw [hlen]; exact hindex)
  have he : ((values (actualBounds nodes) P).take mode.size).getD 203 0 =
      v203 (actualBounds nodes) P := by
    cases mode <;> simp only [Mode.size] at hindex ⊢ <;> first | omega | rfl
  rw [he, boundsAt_take nodes mode.size 203 hindex, model_203] at hb
  exact hb
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure GraphPrefixSemantics NormalizedModelFrame LocalTrialEnclosures
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bound_214 (mode : Mode) (P : Parameters)
    {nodes : List Node} {guards : List NamedGuard}
    (hcheck : graphCheck [] nodes guards = true) (hshape : localTemplateCheck mode nodes P = true)
    (hindex : 214 < mode.size) :
    Contains (boundsAt nodes 214) (((P.B:ℝ)/hi (actualBounds nodes) 173)^((P.E:ℝ)-1)) := by
  have hr := local_values_enclosed mode P hcheck hshape
  have hlen : ((values (actualBounds nodes) P).take mode.size).length = mode.size := by
    cases mode <;> rfl
  have hb := contains_at hr 214 (by rw [hlen]; exact hindex)
  have he : ((values (actualBounds nodes) P).take mode.size).getD 214 0 =
      v214 (actualBounds nodes) P := by
    cases mode <;> simp only [Mode.size] at hindex ⊢ <;> first | omega | rfl
  rw [he, boundsAt_take nodes mode.size 214 hindex, model_214] at hb
  exact hb
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure GraphPrefixSemantics NormalizedModelFrame LocalTrialEnclosures
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bound_225 (mode : Mode) (P : Parameters)
    {nodes : List Node} {guards : List NamedGuard}
    (hcheck : graphCheck [] nodes guards = true) (hshape : localTemplateCheck mode nodes P = true)
    (hindex : 225 < mode.size) :
    Contains (boundsAt nodes 225) (((P.B:ℝ)/lo (actualBounds nodes) 161)^((P.e:ℝ)-1)) := by
  have hr := local_values_enclosed mode P hcheck hshape
  have hlen : ((values (actualBounds nodes) P).take mode.size).length = mode.size := by
    cases mode <;> rfl
  have hb := contains_at hr 225 (by rw [hlen]; exact hindex)
  have he : ((values (actualBounds nodes) P).take mode.size).getD 225 0 =
      v225 (actualBounds nodes) P := by
    cases mode <;> simp only [Mode.size] at hindex ⊢ <;> first | omega | rfl
  rw [he, boundsAt_take nodes mode.size 225 hindex, model_225] at hb
  exact hb
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure GraphPrefixSemantics NormalizedModelFrame LocalTrialEnclosures
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bound_236 (mode : Mode) (P : Parameters)
    {nodes : List Node} {guards : List NamedGuard}
    (hcheck : graphCheck [] nodes guards = true) (hshape : localTemplateCheck mode nodes P = true)
    (hindex : 236 < mode.size) :
    Contains (boundsAt nodes 236) ((((1-(P.B:ℝ))/2)/hi (actualBounds nodes) 203)^((P.E:ℝ)-1)) := by
  have hr := local_values_enclosed mode P hcheck hshape
  have hlen : ((values (actualBounds nodes) P).take mode.size).length = mode.size := by
    cases mode <;> rfl
  have hb := contains_at hr 236 (by rw [hlen]; exact hindex)
  have he : ((values (actualBounds nodes) P).take mode.size).getD 236 0 =
      v236 (actualBounds nodes) P := by
    cases mode <;> simp only [Mode.size] at hindex ⊢ <;> first | omega | rfl
  rw [he, boundsAt_take nodes mode.size 236 hindex, model_236] at hb
  exact hb
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure GraphPrefixSemantics NormalizedModelFrame LocalTrialEnclosures
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bound_247 (mode : Mode) (P : Parameters)
    {nodes : List Node} {guards : List NamedGuard}
    (hcheck : graphCheck [] nodes guards = true) (hshape : localTemplateCheck mode nodes P = true)
    (hindex : 247 < mode.size) :
    Contains (boundsAt nodes 247) ((((1-(P.B:ℝ))/2)/lo (actualBounds nodes) 188)^((P.e:ℝ)-1)) := by
  have hr := local_values_enclosed mode P hcheck hshape
  have hlen : ((values (actualBounds nodes) P).take mode.size).length = mode.size := by
    cases mode <;> rfl
  have hb := contains_at hr 247 (by rw [hlen]; exact hindex)
  have he : ((values (actualBounds nodes) P).take mode.size).getD 247 0 =
      v247 (actualBounds nodes) P := by
    cases mode <;> simp only [Mode.size] at hindex ⊢ <;> first | omega | rfl
  rw [he, boundsAt_take nodes mode.size 247 hindex, model_247] at hb
  exact hb
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure GraphPrefixSemantics NormalizedModelFrame LocalTrialEnclosures
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem bound_256 (mode : Mode) (P : Parameters)
    {nodes : List Node} {guards : List NamedGuard}
    (hcheck : graphCheck [] nodes guards = true) (hshape : localTemplateCheck mode nodes P = true)
    (hindex : 256 < mode.size) :
    Contains (boundsAt nodes 256) (rightSlope (actualBounds nodes) P) := by
  have hr := local_values_enclosed mode P hcheck hshape
  have hlen : ((values (actualBounds nodes) P).take mode.size).length = mode.size := by
    cases mode <;> rfl
  have hb := contains_at hr 256 (by rw [hlen]; exact hindex)
  have he : ((values (actualBounds nodes) P).take mode.size).getD 256 0 =
      v256 (actualBounds nodes) P := by
    cases mode <;> simp only [Mode.size] at hindex ⊢ <;> first | omega | rfl
  rw [he, boundsAt_take nodes mode.size 256 hindex, model_256] at hb
  exact hb
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialEnclosures

private theorem right_slope_transport {u XL YL gU X Y g : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hX : XL ≤ X) (hY : YL ≤ Y) (hg : g ≤ gU)
    (hstrict : 0 < (2-u)*XL+2*YL-u*gU) : 0 < (2-u)*X+2*Y-u*g := by
  have h1 := mul_le_mul_of_nonneg_left hX (by linarith : 0 ≤ 2-u)
  have h2 := mul_le_mul_of_nonneg_left hg hu0
  linarith
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialEnclosures

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph LocalTrialEnclosures NormalizedModelFrame
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem pointB_bounds (P : Parameters) {nodes : List Node}
    (hcheck : graphCheck [] nodes [] = true) (hshape : localTemplateCheck .full nodes P = true)
    {p : ℝ} (he : 1 ≤ (P.e:ℝ)) (hep : (P.e:ℝ) ≤ p) (hpE : p ≤ (P.E:ℝ))
    (ht0 : 0 ≤ (P.B:ℝ)) (ht1 : (P.B:ℝ) ≤ 1)
    (hML0 : 0 < lo (actualBounds nodes) 161) (hNL0 : 0 < lo (actualBounds nodes) 188) :
    (lo (actualBounds nodes) 161 ≤ trialM (P.B:ℝ) p ∧ trialM (P.B:ℝ) p ≤ hi (actualBounds nodes) 173) ∧
    (lo (actualBounds nodes) 188 ≤ trialN (P.B:ℝ) p ∧ trialN (P.B:ℝ) p ≤ hi (actualBounds nodes) 203) ∧
    (lo (actualBounds nodes) 214 ≤ trialX (P.B:ℝ) p ∧ trialX (P.B:ℝ) p ≤ hi (actualBounds nodes) 225) ∧
    (lo (actualBounds nodes) 236 ≤ trialY (P.B:ℝ) p ∧ trialY (P.B:ℝ) p ≤ hi (actualBounds nodes) 247) := by
  have h161 := bound_161 .full P hcheck hshape (by decide)
  have h173 := bound_173 .full P hcheck hshape (by decide)
  have h188 := bound_188 .full P hcheck hshape (by decide)
  have h203 := bound_203 .full P hcheck hshape (by decide)
  have h214 := bound_214 .full P hcheck hshape (by decide)
  have h225 := bound_225 .full P hcheck hshape (by decide)
  have h236 := bound_236 .full P hcheck hshape (by decide)
  have h247 := bound_247 .full P hcheck hshape (by decide)
  exact point_endpoint_bounds he hep hpE ht0 ht1 hML0 hNL0
    h161.1 h173.2 h188.1 h203.2 h214.1 h225.2 h236.1 h247.2
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate


namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph LocalTrialEnclosures NormalizedModelFrame
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem _root_.solution (P : Parameters) {nodes : List Node}
    (hcheck : graphCheck [] nodes [] = true) (hshape : localTemplateCheck .full nodes P = true)
    (hP : ParameterBounds P) {p : ℝ} (hep : (P.e:ℝ) ≤ p) (hpE : p ≤ (P.E:ℝ))
    (hML0 : 0 < lo (actualBounds nodes) 161) (hNL0 : 0 < lo (actualBounds nodes) 188)
    (hfinite : (0:ℚ) < (boundsAt nodes 256).lo) : 0 < rightActual P p := by
  have he0 : 0 < (P.e:ℝ) := lt_of_lt_of_le (by norm_num) hP.e_lower
  have hg := gamma_bounds .full P hcheck hshape he0 hep hpE
  have hb := pointB_bounds P hcheck hshape hP.e_lower hep hpE (hP.A_lower.trans hP.AB.le)
    hP.B_upper hML0 hNL0
  have hv := bound_256 .full P hcheck hshape (by decide)
  have hs : 0 < rightSlope (actualBounds nodes) P :=
    (show (0:ℝ) < ((boundsAt nodes 256).lo:ℝ) by exact_mod_cast hfinite).trans_le hv.1
  exact right_slope_transport (hP.l_lower.le.trans hP.lu) hP.u_upper hb.2.2.1.1 hb.2.2.2.1 hg.2 hs
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
