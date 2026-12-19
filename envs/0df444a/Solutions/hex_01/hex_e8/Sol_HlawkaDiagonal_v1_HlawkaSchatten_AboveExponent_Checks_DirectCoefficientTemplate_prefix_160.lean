-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate.prefix_160
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-15T10:54:25.473679+00:00
-- url     : https://prove2.me/submissions/dbb90970-a7b7-4131-b04c-ba25564c375d

import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_9f.hex_bb.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ArithmeticGraph
import Definitions.hex_13.hex_d3.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_DirectCoefficientTemplateV2
import Definitions.hex_e8.hex_c8.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ProjectedCoefficientTemplate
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
import Theorems.hex_f5.hex_b2.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_DirectCoefficientTemplate_prefix_140
import Theorems.hex_af.hex_90.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_SourceTemplate_source_evalGraph_append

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

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_141 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 141) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu), (v125 B thetaQ p tau mu), (v126 B thetaQ p tau mu), (v127 B thetaQ p tau mu), (v128 B thetaQ p tau mu), (v129 B thetaQ p tau mu), (v130 B thetaQ p tau mu), (v131 B thetaQ p tau mu), (v132 B thetaQ p tau mu), (v133 B thetaQ p tau mu), (v134 B thetaQ p tau mu), (v135 B thetaQ p tau mu), (v136 B thetaQ p tau mu), (v137 B thetaQ p tau mu), (v138 B thetaQ p tau mu), (v139 B thetaQ p tau mu), (v140 B thetaQ p tau mu)]) := by
  have hs : (skeleton B thetaQ).take 141 = (skeleton B thetaQ).take 140 ++
      [(skeleton B thetaQ).getD 140 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_140 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_142 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 142) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu), (v125 B thetaQ p tau mu), (v126 B thetaQ p tau mu), (v127 B thetaQ p tau mu), (v128 B thetaQ p tau mu), (v129 B thetaQ p tau mu), (v130 B thetaQ p tau mu), (v131 B thetaQ p tau mu), (v132 B thetaQ p tau mu), (v133 B thetaQ p tau mu), (v134 B thetaQ p tau mu), (v135 B thetaQ p tau mu), (v136 B thetaQ p tau mu), (v137 B thetaQ p tau mu), (v138 B thetaQ p tau mu), (v139 B thetaQ p tau mu), (v140 B thetaQ p tau mu), (v141 B thetaQ p tau mu)]) := by
  have hs : (skeleton B thetaQ).take 142 = (skeleton B thetaQ).take 141 ++
      [(skeleton B thetaQ).getD 141 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_141 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_143 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 143) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu), (v125 B thetaQ p tau mu), (v126 B thetaQ p tau mu), (v127 B thetaQ p tau mu), (v128 B thetaQ p tau mu), (v129 B thetaQ p tau mu), (v130 B thetaQ p tau mu), (v131 B thetaQ p tau mu), (v132 B thetaQ p tau mu), (v133 B thetaQ p tau mu), (v134 B thetaQ p tau mu), (v135 B thetaQ p tau mu), (v136 B thetaQ p tau mu), (v137 B thetaQ p tau mu), (v138 B thetaQ p tau mu), (v139 B thetaQ p tau mu), (v140 B thetaQ p tau mu), (v141 B thetaQ p tau mu), (v142 B thetaQ p tau mu)]) := by
  have hs : (skeleton B thetaQ).take 143 = (skeleton B thetaQ).take 142 ++
      [(skeleton B thetaQ).getD 142 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_142 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_144 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 144) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu), (v125 B thetaQ p tau mu), (v126 B thetaQ p tau mu), (v127 B thetaQ p tau mu), (v128 B thetaQ p tau mu), (v129 B thetaQ p tau mu), (v130 B thetaQ p tau mu), (v131 B thetaQ p tau mu), (v132 B thetaQ p tau mu), (v133 B thetaQ p tau mu), (v134 B thetaQ p tau mu), (v135 B thetaQ p tau mu), (v136 B thetaQ p tau mu), (v137 B thetaQ p tau mu), (v138 B thetaQ p tau mu), (v139 B thetaQ p tau mu), (v140 B thetaQ p tau mu), (v141 B thetaQ p tau mu), (v142 B thetaQ p tau mu), (v143 B thetaQ p tau mu)]) := by
  have hs : (skeleton B thetaQ).take 144 = (skeleton B thetaQ).take 143 ++
      [(skeleton B thetaQ).getD 143 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_143 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_145 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 145) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu), (v125 B thetaQ p tau mu), (v126 B thetaQ p tau mu), (v127 B thetaQ p tau mu), (v128 B thetaQ p tau mu), (v129 B thetaQ p tau mu), (v130 B thetaQ p tau mu), (v131 B thetaQ p tau mu), (v132 B thetaQ p tau mu), (v133 B thetaQ p tau mu), (v134 B thetaQ p tau mu), (v135 B thetaQ p tau mu), (v136 B thetaQ p tau mu), (v137 B thetaQ p tau mu), (v138 B thetaQ p tau mu), (v139 B thetaQ p tau mu), (v140 B thetaQ p tau mu), (v141 B thetaQ p tau mu), (v142 B thetaQ p tau mu), (v143 B thetaQ p tau mu), (v144 B thetaQ p tau mu)]) := by
  have hs : (skeleton B thetaQ).take 145 = (skeleton B thetaQ).take 144 ++
      [(skeleton B thetaQ).getD 144 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_144 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_146 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 146) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu), (v125 B thetaQ p tau mu), (v126 B thetaQ p tau mu), (v127 B thetaQ p tau mu), (v128 B thetaQ p tau mu), (v129 B thetaQ p tau mu), (v130 B thetaQ p tau mu), (v131 B thetaQ p tau mu), (v132 B thetaQ p tau mu), (v133 B thetaQ p tau mu), (v134 B thetaQ p tau mu), (v135 B thetaQ p tau mu), (v136 B thetaQ p tau mu), (v137 B thetaQ p tau mu), (v138 B thetaQ p tau mu), (v139 B thetaQ p tau mu), (v140 B thetaQ p tau mu), (v141 B thetaQ p tau mu), (v142 B thetaQ p tau mu), (v143 B thetaQ p tau mu), (v144 B thetaQ p tau mu), (v145 B thetaQ p tau mu)]) := by
  have hs : (skeleton B thetaQ).take 146 = (skeleton B thetaQ).take 145 ++
      [(skeleton B thetaQ).getD 145 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_145 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_147 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 147) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu), (v125 B thetaQ p tau mu), (v126 B thetaQ p tau mu), (v127 B thetaQ p tau mu), (v128 B thetaQ p tau mu), (v129 B thetaQ p tau mu), (v130 B thetaQ p tau mu), (v131 B thetaQ p tau mu), (v132 B thetaQ p tau mu), (v133 B thetaQ p tau mu), (v134 B thetaQ p tau mu), (v135 B thetaQ p tau mu), (v136 B thetaQ p tau mu), (v137 B thetaQ p tau mu), (v138 B thetaQ p tau mu), (v139 B thetaQ p tau mu), (v140 B thetaQ p tau mu), (v141 B thetaQ p tau mu), (v142 B thetaQ p tau mu), (v143 B thetaQ p tau mu), (v144 B thetaQ p tau mu), (v145 B thetaQ p tau mu), (v146 B thetaQ p tau mu)]) := by
  have hs : (skeleton B thetaQ).take 147 = (skeleton B thetaQ).take 146 ++
      [(skeleton B thetaQ).getD 146 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_146 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_148 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 148) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu), (v125 B thetaQ p tau mu), (v126 B thetaQ p tau mu), (v127 B thetaQ p tau mu), (v128 B thetaQ p tau mu), (v129 B thetaQ p tau mu), (v130 B thetaQ p tau mu), (v131 B thetaQ p tau mu), (v132 B thetaQ p tau mu), (v133 B thetaQ p tau mu), (v134 B thetaQ p tau mu), (v135 B thetaQ p tau mu), (v136 B thetaQ p tau mu), (v137 B thetaQ p tau mu), (v138 B thetaQ p tau mu), (v139 B thetaQ p tau mu), (v140 B thetaQ p tau mu), (v141 B thetaQ p tau mu), (v142 B thetaQ p tau mu), (v143 B thetaQ p tau mu), (v144 B thetaQ p tau mu), (v145 B thetaQ p tau mu), (v146 B thetaQ p tau mu), (v147 B thetaQ p tau mu)]) := by
  have hs : (skeleton B thetaQ).take 148 = (skeleton B thetaQ).take 147 ++
      [(skeleton B thetaQ).getD 147 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_147 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_149 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 149) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu), (v125 B thetaQ p tau mu), (v126 B thetaQ p tau mu), (v127 B thetaQ p tau mu), (v128 B thetaQ p tau mu), (v129 B thetaQ p tau mu), (v130 B thetaQ p tau mu), (v131 B thetaQ p tau mu), (v132 B thetaQ p tau mu), (v133 B thetaQ p tau mu), (v134 B thetaQ p tau mu), (v135 B thetaQ p tau mu), (v136 B thetaQ p tau mu), (v137 B thetaQ p tau mu), (v138 B thetaQ p tau mu), (v139 B thetaQ p tau mu), (v140 B thetaQ p tau mu), (v141 B thetaQ p tau mu), (v142 B thetaQ p tau mu), (v143 B thetaQ p tau mu), (v144 B thetaQ p tau mu), (v145 B thetaQ p tau mu), (v146 B thetaQ p tau mu), (v147 B thetaQ p tau mu), (v148 B thetaQ p tau mu)]) := by
  have hs : (skeleton B thetaQ).take 149 = (skeleton B thetaQ).take 148 ++
      [(skeleton B thetaQ).getD 148 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_148 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_150 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 150) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu), (v125 B thetaQ p tau mu), (v126 B thetaQ p tau mu), (v127 B thetaQ p tau mu), (v128 B thetaQ p tau mu), (v129 B thetaQ p tau mu), (v130 B thetaQ p tau mu), (v131 B thetaQ p tau mu), (v132 B thetaQ p tau mu), (v133 B thetaQ p tau mu), (v134 B thetaQ p tau mu), (v135 B thetaQ p tau mu), (v136 B thetaQ p tau mu), (v137 B thetaQ p tau mu), (v138 B thetaQ p tau mu), (v139 B thetaQ p tau mu), (v140 B thetaQ p tau mu), (v141 B thetaQ p tau mu), (v142 B thetaQ p tau mu), (v143 B thetaQ p tau mu), (v144 B thetaQ p tau mu), (v145 B thetaQ p tau mu), (v146 B thetaQ p tau mu), (v147 B thetaQ p tau mu), (v148 B thetaQ p tau mu), (v149 B thetaQ p tau mu)]) := by
  have hs : (skeleton B thetaQ).take 150 = (skeleton B thetaQ).take 149 ++
      [(skeleton B thetaQ).getD 149 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_149 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_151 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 151) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu), (v125 B thetaQ p tau mu), (v126 B thetaQ p tau mu), (v127 B thetaQ p tau mu), (v128 B thetaQ p tau mu), (v129 B thetaQ p tau mu), (v130 B thetaQ p tau mu), (v131 B thetaQ p tau mu), (v132 B thetaQ p tau mu), (v133 B thetaQ p tau mu), (v134 B thetaQ p tau mu), (v135 B thetaQ p tau mu), (v136 B thetaQ p tau mu), (v137 B thetaQ p tau mu), (v138 B thetaQ p tau mu), (v139 B thetaQ p tau mu), (v140 B thetaQ p tau mu), (v141 B thetaQ p tau mu), (v142 B thetaQ p tau mu), (v143 B thetaQ p tau mu), (v144 B thetaQ p tau mu), (v145 B thetaQ p tau mu), (v146 B thetaQ p tau mu), (v147 B thetaQ p tau mu), (v148 B thetaQ p tau mu), (v149 B thetaQ p tau mu), (v150 B thetaQ p tau mu)]) := by
  have hs : (skeleton B thetaQ).take 151 = (skeleton B thetaQ).take 150 ++
      [(skeleton B thetaQ).getD 150 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_150 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_152 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 152) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu), (v125 B thetaQ p tau mu), (v126 B thetaQ p tau mu), (v127 B thetaQ p tau mu), (v128 B thetaQ p tau mu), (v129 B thetaQ p tau mu), (v130 B thetaQ p tau mu), (v131 B thetaQ p tau mu), (v132 B thetaQ p tau mu), (v133 B thetaQ p tau mu), (v134 B thetaQ p tau mu), (v135 B thetaQ p tau mu), (v136 B thetaQ p tau mu), (v137 B thetaQ p tau mu), (v138 B thetaQ p tau mu), (v139 B thetaQ p tau mu), (v140 B thetaQ p tau mu), (v141 B thetaQ p tau mu), (v142 B thetaQ p tau mu), (v143 B thetaQ p tau mu), (v144 B thetaQ p tau mu), (v145 B thetaQ p tau mu), (v146 B thetaQ p tau mu), (v147 B thetaQ p tau mu), (v148 B thetaQ p tau mu), (v149 B thetaQ p tau mu), (v150 B thetaQ p tau mu), (v151 B thetaQ p tau mu)]) := by
  have hs : (skeleton B thetaQ).take 152 = (skeleton B thetaQ).take 151 ++
      [(skeleton B thetaQ).getD 151 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_151 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_153 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 153) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu), (v125 B thetaQ p tau mu), (v126 B thetaQ p tau mu), (v127 B thetaQ p tau mu), (v128 B thetaQ p tau mu), (v129 B thetaQ p tau mu), (v130 B thetaQ p tau mu), (v131 B thetaQ p tau mu), (v132 B thetaQ p tau mu), (v133 B thetaQ p tau mu), (v134 B thetaQ p tau mu), (v135 B thetaQ p tau mu), (v136 B thetaQ p tau mu), (v137 B thetaQ p tau mu), (v138 B thetaQ p tau mu), (v139 B thetaQ p tau mu), (v140 B thetaQ p tau mu), (v141 B thetaQ p tau mu), (v142 B thetaQ p tau mu), (v143 B thetaQ p tau mu), (v144 B thetaQ p tau mu), (v145 B thetaQ p tau mu), (v146 B thetaQ p tau mu), (v147 B thetaQ p tau mu), (v148 B thetaQ p tau mu), (v149 B thetaQ p tau mu), (v150 B thetaQ p tau mu), (v151 B thetaQ p tau mu), (v152 B thetaQ p tau mu)]) := by
  have hs : (skeleton B thetaQ).take 153 = (skeleton B thetaQ).take 152 ++
      [(skeleton B thetaQ).getD 152 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_152 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_154 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 154) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu), (v125 B thetaQ p tau mu), (v126 B thetaQ p tau mu), (v127 B thetaQ p tau mu), (v128 B thetaQ p tau mu), (v129 B thetaQ p tau mu), (v130 B thetaQ p tau mu), (v131 B thetaQ p tau mu), (v132 B thetaQ p tau mu), (v133 B thetaQ p tau mu), (v134 B thetaQ p tau mu), (v135 B thetaQ p tau mu), (v136 B thetaQ p tau mu), (v137 B thetaQ p tau mu), (v138 B thetaQ p tau mu), (v139 B thetaQ p tau mu), (v140 B thetaQ p tau mu), (v141 B thetaQ p tau mu), (v142 B thetaQ p tau mu), (v143 B thetaQ p tau mu), (v144 B thetaQ p tau mu), (v145 B thetaQ p tau mu), (v146 B thetaQ p tau mu), (v147 B thetaQ p tau mu), (v148 B thetaQ p tau mu), (v149 B thetaQ p tau mu), (v150 B thetaQ p tau mu), (v151 B thetaQ p tau mu), (v152 B thetaQ p tau mu), (v153 B thetaQ p tau mu)]) := by
  have hs : (skeleton B thetaQ).take 154 = (skeleton B thetaQ).take 153 ++
      [(skeleton B thetaQ).getD 153 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_153 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_155 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 155) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu), (v125 B thetaQ p tau mu), (v126 B thetaQ p tau mu), (v127 B thetaQ p tau mu), (v128 B thetaQ p tau mu), (v129 B thetaQ p tau mu), (v130 B thetaQ p tau mu), (v131 B thetaQ p tau mu), (v132 B thetaQ p tau mu), (v133 B thetaQ p tau mu), (v134 B thetaQ p tau mu), (v135 B thetaQ p tau mu), (v136 B thetaQ p tau mu), (v137 B thetaQ p tau mu), (v138 B thetaQ p tau mu), (v139 B thetaQ p tau mu), (v140 B thetaQ p tau mu), (v141 B thetaQ p tau mu), (v142 B thetaQ p tau mu), (v143 B thetaQ p tau mu), (v144 B thetaQ p tau mu), (v145 B thetaQ p tau mu), (v146 B thetaQ p tau mu), (v147 B thetaQ p tau mu), (v148 B thetaQ p tau mu), (v149 B thetaQ p tau mu), (v150 B thetaQ p tau mu), (v151 B thetaQ p tau mu), (v152 B thetaQ p tau mu), (v153 B thetaQ p tau mu), (v154 B thetaQ p tau mu)]) := by
  have hs : (skeleton B thetaQ).take 155 = (skeleton B thetaQ).take 154 ++
      [(skeleton B thetaQ).getD 154 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_154 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_156 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 156) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu), (v125 B thetaQ p tau mu), (v126 B thetaQ p tau mu), (v127 B thetaQ p tau mu), (v128 B thetaQ p tau mu), (v129 B thetaQ p tau mu), (v130 B thetaQ p tau mu), (v131 B thetaQ p tau mu), (v132 B thetaQ p tau mu), (v133 B thetaQ p tau mu), (v134 B thetaQ p tau mu), (v135 B thetaQ p tau mu), (v136 B thetaQ p tau mu), (v137 B thetaQ p tau mu), (v138 B thetaQ p tau mu), (v139 B thetaQ p tau mu), (v140 B thetaQ p tau mu), (v141 B thetaQ p tau mu), (v142 B thetaQ p tau mu), (v143 B thetaQ p tau mu), (v144 B thetaQ p tau mu), (v145 B thetaQ p tau mu), (v146 B thetaQ p tau mu), (v147 B thetaQ p tau mu), (v148 B thetaQ p tau mu), (v149 B thetaQ p tau mu), (v150 B thetaQ p tau mu), (v151 B thetaQ p tau mu), (v152 B thetaQ p tau mu), (v153 B thetaQ p tau mu), (v154 B thetaQ p tau mu), (v155 B thetaQ p tau mu)]) := by
  have hs : (skeleton B thetaQ).take 156 = (skeleton B thetaQ).take 155 ++
      [(skeleton B thetaQ).getD 155 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_155 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_157 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 157) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu), (v125 B thetaQ p tau mu), (v126 B thetaQ p tau mu), (v127 B thetaQ p tau mu), (v128 B thetaQ p tau mu), (v129 B thetaQ p tau mu), (v130 B thetaQ p tau mu), (v131 B thetaQ p tau mu), (v132 B thetaQ p tau mu), (v133 B thetaQ p tau mu), (v134 B thetaQ p tau mu), (v135 B thetaQ p tau mu), (v136 B thetaQ p tau mu), (v137 B thetaQ p tau mu), (v138 B thetaQ p tau mu), (v139 B thetaQ p tau mu), (v140 B thetaQ p tau mu), (v141 B thetaQ p tau mu), (v142 B thetaQ p tau mu), (v143 B thetaQ p tau mu), (v144 B thetaQ p tau mu), (v145 B thetaQ p tau mu), (v146 B thetaQ p tau mu), (v147 B thetaQ p tau mu), (v148 B thetaQ p tau mu), (v149 B thetaQ p tau mu), (v150 B thetaQ p tau mu), (v151 B thetaQ p tau mu), (v152 B thetaQ p tau mu), (v153 B thetaQ p tau mu), (v154 B thetaQ p tau mu), (v155 B thetaQ p tau mu), (v156 B thetaQ p tau mu)]) := by
  have hs : (skeleton B thetaQ).take 157 = (skeleton B thetaQ).take 156 ++
      [(skeleton B thetaQ).getD 156 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_156 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_158 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 158) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu), (v125 B thetaQ p tau mu), (v126 B thetaQ p tau mu), (v127 B thetaQ p tau mu), (v128 B thetaQ p tau mu), (v129 B thetaQ p tau mu), (v130 B thetaQ p tau mu), (v131 B thetaQ p tau mu), (v132 B thetaQ p tau mu), (v133 B thetaQ p tau mu), (v134 B thetaQ p tau mu), (v135 B thetaQ p tau mu), (v136 B thetaQ p tau mu), (v137 B thetaQ p tau mu), (v138 B thetaQ p tau mu), (v139 B thetaQ p tau mu), (v140 B thetaQ p tau mu), (v141 B thetaQ p tau mu), (v142 B thetaQ p tau mu), (v143 B thetaQ p tau mu), (v144 B thetaQ p tau mu), (v145 B thetaQ p tau mu), (v146 B thetaQ p tau mu), (v147 B thetaQ p tau mu), (v148 B thetaQ p tau mu), (v149 B thetaQ p tau mu), (v150 B thetaQ p tau mu), (v151 B thetaQ p tau mu), (v152 B thetaQ p tau mu), (v153 B thetaQ p tau mu), (v154 B thetaQ p tau mu), (v155 B thetaQ p tau mu), (v156 B thetaQ p tau mu), (v157 B thetaQ p tau mu)]) := by
  have hs : (skeleton B thetaQ).take 158 = (skeleton B thetaQ).take 157 ++
      [(skeleton B thetaQ).getD 157 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_157 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_159 (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 159) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu), (v125 B thetaQ p tau mu), (v126 B thetaQ p tau mu), (v127 B thetaQ p tau mu), (v128 B thetaQ p tau mu), (v129 B thetaQ p tau mu), (v130 B thetaQ p tau mu), (v131 B thetaQ p tau mu), (v132 B thetaQ p tau mu), (v133 B thetaQ p tau mu), (v134 B thetaQ p tau mu), (v135 B thetaQ p tau mu), (v136 B thetaQ p tau mu), (v137 B thetaQ p tau mu), (v138 B thetaQ p tau mu), (v139 B thetaQ p tau mu), (v140 B thetaQ p tau mu), (v141 B thetaQ p tau mu), (v142 B thetaQ p tau mu), (v143 B thetaQ p tau mu), (v144 B thetaQ p tau mu), (v145 B thetaQ p tau mu), (v146 B thetaQ p tau mu), (v147 B thetaQ p tau mu), (v148 B thetaQ p tau mu), (v149 B thetaQ p tau mu), (v150 B thetaQ p tau mu), (v151 B thetaQ p tau mu), (v152 B thetaQ p tau mu), (v153 B thetaQ p tau mu), (v154 B thetaQ p tau mu), (v155 B thetaQ p tau mu), (v156 B thetaQ p tau mu), (v157 B thetaQ p tau mu), (v158 B thetaQ p tau mu)]) := by
  have hs : (skeleton B thetaQ).take 159 = (skeleton B thetaQ).take 158 ++
      [(skeleton B thetaQ).getD 158 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_158 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem _root_.solution (B : Fin 754 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 160) = some ((ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu).take 121 ++ [(v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu), (v125 B thetaQ p tau mu), (v126 B thetaQ p tau mu), (v127 B thetaQ p tau mu), (v128 B thetaQ p tau mu), (v129 B thetaQ p tau mu), (v130 B thetaQ p tau mu), (v131 B thetaQ p tau mu), (v132 B thetaQ p tau mu), (v133 B thetaQ p tau mu), (v134 B thetaQ p tau mu), (v135 B thetaQ p tau mu), (v136 B thetaQ p tau mu), (v137 B thetaQ p tau mu), (v138 B thetaQ p tau mu), (v139 B thetaQ p tau mu), (v140 B thetaQ p tau mu), (v141 B thetaQ p tau mu), (v142 B thetaQ p tau mu), (v143 B thetaQ p tau mu), (v144 B thetaQ p tau mu), (v145 B thetaQ p tau mu), (v146 B thetaQ p tau mu), (v147 B thetaQ p tau mu), (v148 B thetaQ p tau mu), (v149 B thetaQ p tau mu), (v150 B thetaQ p tau mu), (v151 B thetaQ p tau mu), (v152 B thetaQ p tau mu), (v153 B thetaQ p tau mu), (v154 B thetaQ p tau mu), (v155 B thetaQ p tau mu), (v156 B thetaQ p tau mu), (v157 B thetaQ p tau mu), (v158 B thetaQ p tau mu), (v159 B thetaQ p tau mu)]) := by
  have hs : (skeleton B thetaQ).take 160 = (skeleton B thetaQ).take 159 ++
      [(skeleton B thetaQ).getD 159 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_159 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
