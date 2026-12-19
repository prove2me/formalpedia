-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate.prefix_60
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-15T10:48:04.139015+00:00
-- url     : https://prove2.me/submissions/cc7df56c-da39-4d4e-a2ce-0766e16aa71e

import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_9f.hex_bb.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ArithmeticGraph
import Definitions.hex_d0.hex_83.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_EndpointNormalizedValues541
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
import Theorems.hex_b9.hex_34.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ProjectedCoefficientTemplate_prefix_40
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

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_41 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 41) = some [(EndpointNormalizedModel541.v0 p tau mu), (EndpointNormalizedModel541.v1 p tau mu), (EndpointNormalizedModel541.v2 p tau mu), (EndpointNormalizedModel541.v3 p tau mu), (EndpointNormalizedModel541.v4 p tau mu), (EndpointNormalizedModel541.v5 p tau mu), (EndpointNormalizedModel541.v6 p tau mu), (EndpointNormalizedModel541.v7 p tau mu), (EndpointNormalizedModel541.v8 p tau mu), (EndpointNormalizedModel541.v9 p tau mu), (EndpointNormalizedModel541.v10 p tau mu), (EndpointNormalizedModel541.v11 p tau mu), (EndpointNormalizedModel541.v12 p tau mu), (EndpointNormalizedModel541.v13 p tau mu), (EndpointNormalizedModel541.v14 p tau mu), (EndpointNormalizedModel541.v15 p tau mu), (EndpointNormalizedModel541.v16 p tau mu), (EndpointNormalizedModel541.v17 p tau mu), (EndpointNormalizedModel541.v18 p tau mu), (EndpointNormalizedModel541.v19 p tau mu), (EndpointNormalizedModel541.v20 p tau mu), (EndpointNormalizedModel541.v21 p tau mu), (EndpointNormalizedModel541.v22 p tau mu), (EndpointNormalizedModel541.v23 p tau mu), (EndpointNormalizedModel541.v24 p tau mu), (EndpointNormalizedModel541.v25 p tau mu), (EndpointNormalizedModel541.v26 p tau mu), (EndpointNormalizedModel541.v27 p tau mu), (EndpointNormalizedModel541.v28 p tau mu), (EndpointNormalizedModel541.v29 p tau mu), (EndpointNormalizedModel541.v30 p tau mu), (EndpointNormalizedModel541.v31 p tau mu), (EndpointNormalizedModel541.v32 p tau mu), (EndpointNormalizedModel541.v33 p tau mu), (EndpointNormalizedModel541.v34 p tau mu), (EndpointNormalizedModel541.v35 p tau mu), (EndpointNormalizedModel541.v36 p tau mu), (EndpointNormalizedModel541.v37 p tau mu), (EndpointNormalizedModel541.v38 p tau mu), (EndpointNormalizedModel541.v39 p tau mu), (EndpointNormalizedModel541.v40 p tau mu)] := by
  have hs : (skeleton B thetaQ).take 41 = (skeleton B thetaQ).take 40 ++
      [(skeleton B thetaQ).getD 40 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_40 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_42 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 42) = some [(EndpointNormalizedModel541.v0 p tau mu), (EndpointNormalizedModel541.v1 p tau mu), (EndpointNormalizedModel541.v2 p tau mu), (EndpointNormalizedModel541.v3 p tau mu), (EndpointNormalizedModel541.v4 p tau mu), (EndpointNormalizedModel541.v5 p tau mu), (EndpointNormalizedModel541.v6 p tau mu), (EndpointNormalizedModel541.v7 p tau mu), (EndpointNormalizedModel541.v8 p tau mu), (EndpointNormalizedModel541.v9 p tau mu), (EndpointNormalizedModel541.v10 p tau mu), (EndpointNormalizedModel541.v11 p tau mu), (EndpointNormalizedModel541.v12 p tau mu), (EndpointNormalizedModel541.v13 p tau mu), (EndpointNormalizedModel541.v14 p tau mu), (EndpointNormalizedModel541.v15 p tau mu), (EndpointNormalizedModel541.v16 p tau mu), (EndpointNormalizedModel541.v17 p tau mu), (EndpointNormalizedModel541.v18 p tau mu), (EndpointNormalizedModel541.v19 p tau mu), (EndpointNormalizedModel541.v20 p tau mu), (EndpointNormalizedModel541.v21 p tau mu), (EndpointNormalizedModel541.v22 p tau mu), (EndpointNormalizedModel541.v23 p tau mu), (EndpointNormalizedModel541.v24 p tau mu), (EndpointNormalizedModel541.v25 p tau mu), (EndpointNormalizedModel541.v26 p tau mu), (EndpointNormalizedModel541.v27 p tau mu), (EndpointNormalizedModel541.v28 p tau mu), (EndpointNormalizedModel541.v29 p tau mu), (EndpointNormalizedModel541.v30 p tau mu), (EndpointNormalizedModel541.v31 p tau mu), (EndpointNormalizedModel541.v32 p tau mu), (EndpointNormalizedModel541.v33 p tau mu), (EndpointNormalizedModel541.v34 p tau mu), (EndpointNormalizedModel541.v35 p tau mu), (EndpointNormalizedModel541.v36 p tau mu), (EndpointNormalizedModel541.v37 p tau mu), (EndpointNormalizedModel541.v38 p tau mu), (EndpointNormalizedModel541.v39 p tau mu), (EndpointNormalizedModel541.v40 p tau mu), (EndpointNormalizedModel541.v41 p tau mu)] := by
  have hs : (skeleton B thetaQ).take 42 = (skeleton B thetaQ).take 41 ++
      [(skeleton B thetaQ).getD 41 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_41 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_43 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 43) = some [(EndpointNormalizedModel541.v0 p tau mu), (EndpointNormalizedModel541.v1 p tau mu), (EndpointNormalizedModel541.v2 p tau mu), (EndpointNormalizedModel541.v3 p tau mu), (EndpointNormalizedModel541.v4 p tau mu), (EndpointNormalizedModel541.v5 p tau mu), (EndpointNormalizedModel541.v6 p tau mu), (EndpointNormalizedModel541.v7 p tau mu), (EndpointNormalizedModel541.v8 p tau mu), (EndpointNormalizedModel541.v9 p tau mu), (EndpointNormalizedModel541.v10 p tau mu), (EndpointNormalizedModel541.v11 p tau mu), (EndpointNormalizedModel541.v12 p tau mu), (EndpointNormalizedModel541.v13 p tau mu), (EndpointNormalizedModel541.v14 p tau mu), (EndpointNormalizedModel541.v15 p tau mu), (EndpointNormalizedModel541.v16 p tau mu), (EndpointNormalizedModel541.v17 p tau mu), (EndpointNormalizedModel541.v18 p tau mu), (EndpointNormalizedModel541.v19 p tau mu), (EndpointNormalizedModel541.v20 p tau mu), (EndpointNormalizedModel541.v21 p tau mu), (EndpointNormalizedModel541.v22 p tau mu), (EndpointNormalizedModel541.v23 p tau mu), (EndpointNormalizedModel541.v24 p tau mu), (EndpointNormalizedModel541.v25 p tau mu), (EndpointNormalizedModel541.v26 p tau mu), (EndpointNormalizedModel541.v27 p tau mu), (EndpointNormalizedModel541.v28 p tau mu), (EndpointNormalizedModel541.v29 p tau mu), (EndpointNormalizedModel541.v30 p tau mu), (EndpointNormalizedModel541.v31 p tau mu), (EndpointNormalizedModel541.v32 p tau mu), (EndpointNormalizedModel541.v33 p tau mu), (EndpointNormalizedModel541.v34 p tau mu), (EndpointNormalizedModel541.v35 p tau mu), (EndpointNormalizedModel541.v36 p tau mu), (EndpointNormalizedModel541.v37 p tau mu), (EndpointNormalizedModel541.v38 p tau mu), (EndpointNormalizedModel541.v39 p tau mu), (EndpointNormalizedModel541.v40 p tau mu), (EndpointNormalizedModel541.v41 p tau mu), (EndpointNormalizedModel541.v42 p tau mu)] := by
  have hs : (skeleton B thetaQ).take 43 = (skeleton B thetaQ).take 42 ++
      [(skeleton B thetaQ).getD 42 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_42 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_44 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 44) = some [(EndpointNormalizedModel541.v0 p tau mu), (EndpointNormalizedModel541.v1 p tau mu), (EndpointNormalizedModel541.v2 p tau mu), (EndpointNormalizedModel541.v3 p tau mu), (EndpointNormalizedModel541.v4 p tau mu), (EndpointNormalizedModel541.v5 p tau mu), (EndpointNormalizedModel541.v6 p tau mu), (EndpointNormalizedModel541.v7 p tau mu), (EndpointNormalizedModel541.v8 p tau mu), (EndpointNormalizedModel541.v9 p tau mu), (EndpointNormalizedModel541.v10 p tau mu), (EndpointNormalizedModel541.v11 p tau mu), (EndpointNormalizedModel541.v12 p tau mu), (EndpointNormalizedModel541.v13 p tau mu), (EndpointNormalizedModel541.v14 p tau mu), (EndpointNormalizedModel541.v15 p tau mu), (EndpointNormalizedModel541.v16 p tau mu), (EndpointNormalizedModel541.v17 p tau mu), (EndpointNormalizedModel541.v18 p tau mu), (EndpointNormalizedModel541.v19 p tau mu), (EndpointNormalizedModel541.v20 p tau mu), (EndpointNormalizedModel541.v21 p tau mu), (EndpointNormalizedModel541.v22 p tau mu), (EndpointNormalizedModel541.v23 p tau mu), (EndpointNormalizedModel541.v24 p tau mu), (EndpointNormalizedModel541.v25 p tau mu), (EndpointNormalizedModel541.v26 p tau mu), (EndpointNormalizedModel541.v27 p tau mu), (EndpointNormalizedModel541.v28 p tau mu), (EndpointNormalizedModel541.v29 p tau mu), (EndpointNormalizedModel541.v30 p tau mu), (EndpointNormalizedModel541.v31 p tau mu), (EndpointNormalizedModel541.v32 p tau mu), (EndpointNormalizedModel541.v33 p tau mu), (EndpointNormalizedModel541.v34 p tau mu), (EndpointNormalizedModel541.v35 p tau mu), (EndpointNormalizedModel541.v36 p tau mu), (EndpointNormalizedModel541.v37 p tau mu), (EndpointNormalizedModel541.v38 p tau mu), (EndpointNormalizedModel541.v39 p tau mu), (EndpointNormalizedModel541.v40 p tau mu), (EndpointNormalizedModel541.v41 p tau mu), (EndpointNormalizedModel541.v42 p tau mu), (EndpointNormalizedModel541.v43 p tau mu)] := by
  have hs : (skeleton B thetaQ).take 44 = (skeleton B thetaQ).take 43 ++
      [(skeleton B thetaQ).getD 43 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_43 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_45 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 45) = some [(EndpointNormalizedModel541.v0 p tau mu), (EndpointNormalizedModel541.v1 p tau mu), (EndpointNormalizedModel541.v2 p tau mu), (EndpointNormalizedModel541.v3 p tau mu), (EndpointNormalizedModel541.v4 p tau mu), (EndpointNormalizedModel541.v5 p tau mu), (EndpointNormalizedModel541.v6 p tau mu), (EndpointNormalizedModel541.v7 p tau mu), (EndpointNormalizedModel541.v8 p tau mu), (EndpointNormalizedModel541.v9 p tau mu), (EndpointNormalizedModel541.v10 p tau mu), (EndpointNormalizedModel541.v11 p tau mu), (EndpointNormalizedModel541.v12 p tau mu), (EndpointNormalizedModel541.v13 p tau mu), (EndpointNormalizedModel541.v14 p tau mu), (EndpointNormalizedModel541.v15 p tau mu), (EndpointNormalizedModel541.v16 p tau mu), (EndpointNormalizedModel541.v17 p tau mu), (EndpointNormalizedModel541.v18 p tau mu), (EndpointNormalizedModel541.v19 p tau mu), (EndpointNormalizedModel541.v20 p tau mu), (EndpointNormalizedModel541.v21 p tau mu), (EndpointNormalizedModel541.v22 p tau mu), (EndpointNormalizedModel541.v23 p tau mu), (EndpointNormalizedModel541.v24 p tau mu), (EndpointNormalizedModel541.v25 p tau mu), (EndpointNormalizedModel541.v26 p tau mu), (EndpointNormalizedModel541.v27 p tau mu), (EndpointNormalizedModel541.v28 p tau mu), (EndpointNormalizedModel541.v29 p tau mu), (EndpointNormalizedModel541.v30 p tau mu), (EndpointNormalizedModel541.v31 p tau mu), (EndpointNormalizedModel541.v32 p tau mu), (EndpointNormalizedModel541.v33 p tau mu), (EndpointNormalizedModel541.v34 p tau mu), (EndpointNormalizedModel541.v35 p tau mu), (EndpointNormalizedModel541.v36 p tau mu), (EndpointNormalizedModel541.v37 p tau mu), (EndpointNormalizedModel541.v38 p tau mu), (EndpointNormalizedModel541.v39 p tau mu), (EndpointNormalizedModel541.v40 p tau mu), (EndpointNormalizedModel541.v41 p tau mu), (EndpointNormalizedModel541.v42 p tau mu), (EndpointNormalizedModel541.v43 p tau mu), (EndpointNormalizedModel541.v44 p tau mu)] := by
  have hs : (skeleton B thetaQ).take 45 = (skeleton B thetaQ).take 44 ++
      [(skeleton B thetaQ).getD 44 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_44 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_46 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 46) = some [(EndpointNormalizedModel541.v0 p tau mu), (EndpointNormalizedModel541.v1 p tau mu), (EndpointNormalizedModel541.v2 p tau mu), (EndpointNormalizedModel541.v3 p tau mu), (EndpointNormalizedModel541.v4 p tau mu), (EndpointNormalizedModel541.v5 p tau mu), (EndpointNormalizedModel541.v6 p tau mu), (EndpointNormalizedModel541.v7 p tau mu), (EndpointNormalizedModel541.v8 p tau mu), (EndpointNormalizedModel541.v9 p tau mu), (EndpointNormalizedModel541.v10 p tau mu), (EndpointNormalizedModel541.v11 p tau mu), (EndpointNormalizedModel541.v12 p tau mu), (EndpointNormalizedModel541.v13 p tau mu), (EndpointNormalizedModel541.v14 p tau mu), (EndpointNormalizedModel541.v15 p tau mu), (EndpointNormalizedModel541.v16 p tau mu), (EndpointNormalizedModel541.v17 p tau mu), (EndpointNormalizedModel541.v18 p tau mu), (EndpointNormalizedModel541.v19 p tau mu), (EndpointNormalizedModel541.v20 p tau mu), (EndpointNormalizedModel541.v21 p tau mu), (EndpointNormalizedModel541.v22 p tau mu), (EndpointNormalizedModel541.v23 p tau mu), (EndpointNormalizedModel541.v24 p tau mu), (EndpointNormalizedModel541.v25 p tau mu), (EndpointNormalizedModel541.v26 p tau mu), (EndpointNormalizedModel541.v27 p tau mu), (EndpointNormalizedModel541.v28 p tau mu), (EndpointNormalizedModel541.v29 p tau mu), (EndpointNormalizedModel541.v30 p tau mu), (EndpointNormalizedModel541.v31 p tau mu), (EndpointNormalizedModel541.v32 p tau mu), (EndpointNormalizedModel541.v33 p tau mu), (EndpointNormalizedModel541.v34 p tau mu), (EndpointNormalizedModel541.v35 p tau mu), (EndpointNormalizedModel541.v36 p tau mu), (EndpointNormalizedModel541.v37 p tau mu), (EndpointNormalizedModel541.v38 p tau mu), (EndpointNormalizedModel541.v39 p tau mu), (EndpointNormalizedModel541.v40 p tau mu), (EndpointNormalizedModel541.v41 p tau mu), (EndpointNormalizedModel541.v42 p tau mu), (EndpointNormalizedModel541.v43 p tau mu), (EndpointNormalizedModel541.v44 p tau mu), (EndpointNormalizedModel541.v45 p tau mu)] := by
  have hs : (skeleton B thetaQ).take 46 = (skeleton B thetaQ).take 45 ++
      [(skeleton B thetaQ).getD 45 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_45 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_47 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 47) = some [(EndpointNormalizedModel541.v0 p tau mu), (EndpointNormalizedModel541.v1 p tau mu), (EndpointNormalizedModel541.v2 p tau mu), (EndpointNormalizedModel541.v3 p tau mu), (EndpointNormalizedModel541.v4 p tau mu), (EndpointNormalizedModel541.v5 p tau mu), (EndpointNormalizedModel541.v6 p tau mu), (EndpointNormalizedModel541.v7 p tau mu), (EndpointNormalizedModel541.v8 p tau mu), (EndpointNormalizedModel541.v9 p tau mu), (EndpointNormalizedModel541.v10 p tau mu), (EndpointNormalizedModel541.v11 p tau mu), (EndpointNormalizedModel541.v12 p tau mu), (EndpointNormalizedModel541.v13 p tau mu), (EndpointNormalizedModel541.v14 p tau mu), (EndpointNormalizedModel541.v15 p tau mu), (EndpointNormalizedModel541.v16 p tau mu), (EndpointNormalizedModel541.v17 p tau mu), (EndpointNormalizedModel541.v18 p tau mu), (EndpointNormalizedModel541.v19 p tau mu), (EndpointNormalizedModel541.v20 p tau mu), (EndpointNormalizedModel541.v21 p tau mu), (EndpointNormalizedModel541.v22 p tau mu), (EndpointNormalizedModel541.v23 p tau mu), (EndpointNormalizedModel541.v24 p tau mu), (EndpointNormalizedModel541.v25 p tau mu), (EndpointNormalizedModel541.v26 p tau mu), (EndpointNormalizedModel541.v27 p tau mu), (EndpointNormalizedModel541.v28 p tau mu), (EndpointNormalizedModel541.v29 p tau mu), (EndpointNormalizedModel541.v30 p tau mu), (EndpointNormalizedModel541.v31 p tau mu), (EndpointNormalizedModel541.v32 p tau mu), (EndpointNormalizedModel541.v33 p tau mu), (EndpointNormalizedModel541.v34 p tau mu), (EndpointNormalizedModel541.v35 p tau mu), (EndpointNormalizedModel541.v36 p tau mu), (EndpointNormalizedModel541.v37 p tau mu), (EndpointNormalizedModel541.v38 p tau mu), (EndpointNormalizedModel541.v39 p tau mu), (EndpointNormalizedModel541.v40 p tau mu), (EndpointNormalizedModel541.v41 p tau mu), (EndpointNormalizedModel541.v42 p tau mu), (EndpointNormalizedModel541.v43 p tau mu), (EndpointNormalizedModel541.v44 p tau mu), (EndpointNormalizedModel541.v45 p tau mu), (EndpointNormalizedModel541.v46 p tau mu)] := by
  have hs : (skeleton B thetaQ).take 47 = (skeleton B thetaQ).take 46 ++
      [(skeleton B thetaQ).getD 46 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_46 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_48 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 48) = some [(EndpointNormalizedModel541.v0 p tau mu), (EndpointNormalizedModel541.v1 p tau mu), (EndpointNormalizedModel541.v2 p tau mu), (EndpointNormalizedModel541.v3 p tau mu), (EndpointNormalizedModel541.v4 p tau mu), (EndpointNormalizedModel541.v5 p tau mu), (EndpointNormalizedModel541.v6 p tau mu), (EndpointNormalizedModel541.v7 p tau mu), (EndpointNormalizedModel541.v8 p tau mu), (EndpointNormalizedModel541.v9 p tau mu), (EndpointNormalizedModel541.v10 p tau mu), (EndpointNormalizedModel541.v11 p tau mu), (EndpointNormalizedModel541.v12 p tau mu), (EndpointNormalizedModel541.v13 p tau mu), (EndpointNormalizedModel541.v14 p tau mu), (EndpointNormalizedModel541.v15 p tau mu), (EndpointNormalizedModel541.v16 p tau mu), (EndpointNormalizedModel541.v17 p tau mu), (EndpointNormalizedModel541.v18 p tau mu), (EndpointNormalizedModel541.v19 p tau mu), (EndpointNormalizedModel541.v20 p tau mu), (EndpointNormalizedModel541.v21 p tau mu), (EndpointNormalizedModel541.v22 p tau mu), (EndpointNormalizedModel541.v23 p tau mu), (EndpointNormalizedModel541.v24 p tau mu), (EndpointNormalizedModel541.v25 p tau mu), (EndpointNormalizedModel541.v26 p tau mu), (EndpointNormalizedModel541.v27 p tau mu), (EndpointNormalizedModel541.v28 p tau mu), (EndpointNormalizedModel541.v29 p tau mu), (EndpointNormalizedModel541.v30 p tau mu), (EndpointNormalizedModel541.v31 p tau mu), (EndpointNormalizedModel541.v32 p tau mu), (EndpointNormalizedModel541.v33 p tau mu), (EndpointNormalizedModel541.v34 p tau mu), (EndpointNormalizedModel541.v35 p tau mu), (EndpointNormalizedModel541.v36 p tau mu), (EndpointNormalizedModel541.v37 p tau mu), (EndpointNormalizedModel541.v38 p tau mu), (EndpointNormalizedModel541.v39 p tau mu), (EndpointNormalizedModel541.v40 p tau mu), (EndpointNormalizedModel541.v41 p tau mu), (EndpointNormalizedModel541.v42 p tau mu), (EndpointNormalizedModel541.v43 p tau mu), (EndpointNormalizedModel541.v44 p tau mu), (EndpointNormalizedModel541.v45 p tau mu), (EndpointNormalizedModel541.v46 p tau mu), (EndpointNormalizedModel541.v47 p tau mu)] := by
  have hs : (skeleton B thetaQ).take 48 = (skeleton B thetaQ).take 47 ++
      [(skeleton B thetaQ).getD 47 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_47 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_49 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 49) = some [(EndpointNormalizedModel541.v0 p tau mu), (EndpointNormalizedModel541.v1 p tau mu), (EndpointNormalizedModel541.v2 p tau mu), (EndpointNormalizedModel541.v3 p tau mu), (EndpointNormalizedModel541.v4 p tau mu), (EndpointNormalizedModel541.v5 p tau mu), (EndpointNormalizedModel541.v6 p tau mu), (EndpointNormalizedModel541.v7 p tau mu), (EndpointNormalizedModel541.v8 p tau mu), (EndpointNormalizedModel541.v9 p tau mu), (EndpointNormalizedModel541.v10 p tau mu), (EndpointNormalizedModel541.v11 p tau mu), (EndpointNormalizedModel541.v12 p tau mu), (EndpointNormalizedModel541.v13 p tau mu), (EndpointNormalizedModel541.v14 p tau mu), (EndpointNormalizedModel541.v15 p tau mu), (EndpointNormalizedModel541.v16 p tau mu), (EndpointNormalizedModel541.v17 p tau mu), (EndpointNormalizedModel541.v18 p tau mu), (EndpointNormalizedModel541.v19 p tau mu), (EndpointNormalizedModel541.v20 p tau mu), (EndpointNormalizedModel541.v21 p tau mu), (EndpointNormalizedModel541.v22 p tau mu), (EndpointNormalizedModel541.v23 p tau mu), (EndpointNormalizedModel541.v24 p tau mu), (EndpointNormalizedModel541.v25 p tau mu), (EndpointNormalizedModel541.v26 p tau mu), (EndpointNormalizedModel541.v27 p tau mu), (EndpointNormalizedModel541.v28 p tau mu), (EndpointNormalizedModel541.v29 p tau mu), (EndpointNormalizedModel541.v30 p tau mu), (EndpointNormalizedModel541.v31 p tau mu), (EndpointNormalizedModel541.v32 p tau mu), (EndpointNormalizedModel541.v33 p tau mu), (EndpointNormalizedModel541.v34 p tau mu), (EndpointNormalizedModel541.v35 p tau mu), (EndpointNormalizedModel541.v36 p tau mu), (EndpointNormalizedModel541.v37 p tau mu), (EndpointNormalizedModel541.v38 p tau mu), (EndpointNormalizedModel541.v39 p tau mu), (EndpointNormalizedModel541.v40 p tau mu), (EndpointNormalizedModel541.v41 p tau mu), (EndpointNormalizedModel541.v42 p tau mu), (EndpointNormalizedModel541.v43 p tau mu), (EndpointNormalizedModel541.v44 p tau mu), (EndpointNormalizedModel541.v45 p tau mu), (EndpointNormalizedModel541.v46 p tau mu), (EndpointNormalizedModel541.v47 p tau mu), (EndpointNormalizedModel541.v48 p tau mu)] := by
  have hs : (skeleton B thetaQ).take 49 = (skeleton B thetaQ).take 48 ++
      [(skeleton B thetaQ).getD 48 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_48 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_50 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 50) = some [(EndpointNormalizedModel541.v0 p tau mu), (EndpointNormalizedModel541.v1 p tau mu), (EndpointNormalizedModel541.v2 p tau mu), (EndpointNormalizedModel541.v3 p tau mu), (EndpointNormalizedModel541.v4 p tau mu), (EndpointNormalizedModel541.v5 p tau mu), (EndpointNormalizedModel541.v6 p tau mu), (EndpointNormalizedModel541.v7 p tau mu), (EndpointNormalizedModel541.v8 p tau mu), (EndpointNormalizedModel541.v9 p tau mu), (EndpointNormalizedModel541.v10 p tau mu), (EndpointNormalizedModel541.v11 p tau mu), (EndpointNormalizedModel541.v12 p tau mu), (EndpointNormalizedModel541.v13 p tau mu), (EndpointNormalizedModel541.v14 p tau mu), (EndpointNormalizedModel541.v15 p tau mu), (EndpointNormalizedModel541.v16 p tau mu), (EndpointNormalizedModel541.v17 p tau mu), (EndpointNormalizedModel541.v18 p tau mu), (EndpointNormalizedModel541.v19 p tau mu), (EndpointNormalizedModel541.v20 p tau mu), (EndpointNormalizedModel541.v21 p tau mu), (EndpointNormalizedModel541.v22 p tau mu), (EndpointNormalizedModel541.v23 p tau mu), (EndpointNormalizedModel541.v24 p tau mu), (EndpointNormalizedModel541.v25 p tau mu), (EndpointNormalizedModel541.v26 p tau mu), (EndpointNormalizedModel541.v27 p tau mu), (EndpointNormalizedModel541.v28 p tau mu), (EndpointNormalizedModel541.v29 p tau mu), (EndpointNormalizedModel541.v30 p tau mu), (EndpointNormalizedModel541.v31 p tau mu), (EndpointNormalizedModel541.v32 p tau mu), (EndpointNormalizedModel541.v33 p tau mu), (EndpointNormalizedModel541.v34 p tau mu), (EndpointNormalizedModel541.v35 p tau mu), (EndpointNormalizedModel541.v36 p tau mu), (EndpointNormalizedModel541.v37 p tau mu), (EndpointNormalizedModel541.v38 p tau mu), (EndpointNormalizedModel541.v39 p tau mu), (EndpointNormalizedModel541.v40 p tau mu), (EndpointNormalizedModel541.v41 p tau mu), (EndpointNormalizedModel541.v42 p tau mu), (EndpointNormalizedModel541.v43 p tau mu), (EndpointNormalizedModel541.v44 p tau mu), (EndpointNormalizedModel541.v45 p tau mu), (EndpointNormalizedModel541.v46 p tau mu), (EndpointNormalizedModel541.v47 p tau mu), (EndpointNormalizedModel541.v48 p tau mu), (EndpointNormalizedModel541.v49 p tau mu)] := by
  have hs : (skeleton B thetaQ).take 50 = (skeleton B thetaQ).take 49 ++
      [(skeleton B thetaQ).getD 49 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_49 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_51 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 51) = some [(EndpointNormalizedModel541.v0 p tau mu), (EndpointNormalizedModel541.v1 p tau mu), (EndpointNormalizedModel541.v2 p tau mu), (EndpointNormalizedModel541.v3 p tau mu), (EndpointNormalizedModel541.v4 p tau mu), (EndpointNormalizedModel541.v5 p tau mu), (EndpointNormalizedModel541.v6 p tau mu), (EndpointNormalizedModel541.v7 p tau mu), (EndpointNormalizedModel541.v8 p tau mu), (EndpointNormalizedModel541.v9 p tau mu), (EndpointNormalizedModel541.v10 p tau mu), (EndpointNormalizedModel541.v11 p tau mu), (EndpointNormalizedModel541.v12 p tau mu), (EndpointNormalizedModel541.v13 p tau mu), (EndpointNormalizedModel541.v14 p tau mu), (EndpointNormalizedModel541.v15 p tau mu), (EndpointNormalizedModel541.v16 p tau mu), (EndpointNormalizedModel541.v17 p tau mu), (EndpointNormalizedModel541.v18 p tau mu), (EndpointNormalizedModel541.v19 p tau mu), (EndpointNormalizedModel541.v20 p tau mu), (EndpointNormalizedModel541.v21 p tau mu), (EndpointNormalizedModel541.v22 p tau mu), (EndpointNormalizedModel541.v23 p tau mu), (EndpointNormalizedModel541.v24 p tau mu), (EndpointNormalizedModel541.v25 p tau mu), (EndpointNormalizedModel541.v26 p tau mu), (EndpointNormalizedModel541.v27 p tau mu), (EndpointNormalizedModel541.v28 p tau mu), (EndpointNormalizedModel541.v29 p tau mu), (EndpointNormalizedModel541.v30 p tau mu), (EndpointNormalizedModel541.v31 p tau mu), (EndpointNormalizedModel541.v32 p tau mu), (EndpointNormalizedModel541.v33 p tau mu), (EndpointNormalizedModel541.v34 p tau mu), (EndpointNormalizedModel541.v35 p tau mu), (EndpointNormalizedModel541.v36 p tau mu), (EndpointNormalizedModel541.v37 p tau mu), (EndpointNormalizedModel541.v38 p tau mu), (EndpointNormalizedModel541.v39 p tau mu), (EndpointNormalizedModel541.v40 p tau mu), (EndpointNormalizedModel541.v41 p tau mu), (EndpointNormalizedModel541.v42 p tau mu), (EndpointNormalizedModel541.v43 p tau mu), (EndpointNormalizedModel541.v44 p tau mu), (EndpointNormalizedModel541.v45 p tau mu), (EndpointNormalizedModel541.v46 p tau mu), (EndpointNormalizedModel541.v47 p tau mu), (EndpointNormalizedModel541.v48 p tau mu), (EndpointNormalizedModel541.v49 p tau mu), (EndpointNormalizedModel541.v50 p tau mu)] := by
  have hs : (skeleton B thetaQ).take 51 = (skeleton B thetaQ).take 50 ++
      [(skeleton B thetaQ).getD 50 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_50 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_52 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 52) = some [(EndpointNormalizedModel541.v0 p tau mu), (EndpointNormalizedModel541.v1 p tau mu), (EndpointNormalizedModel541.v2 p tau mu), (EndpointNormalizedModel541.v3 p tau mu), (EndpointNormalizedModel541.v4 p tau mu), (EndpointNormalizedModel541.v5 p tau mu), (EndpointNormalizedModel541.v6 p tau mu), (EndpointNormalizedModel541.v7 p tau mu), (EndpointNormalizedModel541.v8 p tau mu), (EndpointNormalizedModel541.v9 p tau mu), (EndpointNormalizedModel541.v10 p tau mu), (EndpointNormalizedModel541.v11 p tau mu), (EndpointNormalizedModel541.v12 p tau mu), (EndpointNormalizedModel541.v13 p tau mu), (EndpointNormalizedModel541.v14 p tau mu), (EndpointNormalizedModel541.v15 p tau mu), (EndpointNormalizedModel541.v16 p tau mu), (EndpointNormalizedModel541.v17 p tau mu), (EndpointNormalizedModel541.v18 p tau mu), (EndpointNormalizedModel541.v19 p tau mu), (EndpointNormalizedModel541.v20 p tau mu), (EndpointNormalizedModel541.v21 p tau mu), (EndpointNormalizedModel541.v22 p tau mu), (EndpointNormalizedModel541.v23 p tau mu), (EndpointNormalizedModel541.v24 p tau mu), (EndpointNormalizedModel541.v25 p tau mu), (EndpointNormalizedModel541.v26 p tau mu), (EndpointNormalizedModel541.v27 p tau mu), (EndpointNormalizedModel541.v28 p tau mu), (EndpointNormalizedModel541.v29 p tau mu), (EndpointNormalizedModel541.v30 p tau mu), (EndpointNormalizedModel541.v31 p tau mu), (EndpointNormalizedModel541.v32 p tau mu), (EndpointNormalizedModel541.v33 p tau mu), (EndpointNormalizedModel541.v34 p tau mu), (EndpointNormalizedModel541.v35 p tau mu), (EndpointNormalizedModel541.v36 p tau mu), (EndpointNormalizedModel541.v37 p tau mu), (EndpointNormalizedModel541.v38 p tau mu), (EndpointNormalizedModel541.v39 p tau mu), (EndpointNormalizedModel541.v40 p tau mu), (EndpointNormalizedModel541.v41 p tau mu), (EndpointNormalizedModel541.v42 p tau mu), (EndpointNormalizedModel541.v43 p tau mu), (EndpointNormalizedModel541.v44 p tau mu), (EndpointNormalizedModel541.v45 p tau mu), (EndpointNormalizedModel541.v46 p tau mu), (EndpointNormalizedModel541.v47 p tau mu), (EndpointNormalizedModel541.v48 p tau mu), (EndpointNormalizedModel541.v49 p tau mu), (EndpointNormalizedModel541.v50 p tau mu), (EndpointNormalizedModel541.v51 p tau mu)] := by
  have hs : (skeleton B thetaQ).take 52 = (skeleton B thetaQ).take 51 ++
      [(skeleton B thetaQ).getD 51 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_51 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_53 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 53) = some [(EndpointNormalizedModel541.v0 p tau mu), (EndpointNormalizedModel541.v1 p tau mu), (EndpointNormalizedModel541.v2 p tau mu), (EndpointNormalizedModel541.v3 p tau mu), (EndpointNormalizedModel541.v4 p tau mu), (EndpointNormalizedModel541.v5 p tau mu), (EndpointNormalizedModel541.v6 p tau mu), (EndpointNormalizedModel541.v7 p tau mu), (EndpointNormalizedModel541.v8 p tau mu), (EndpointNormalizedModel541.v9 p tau mu), (EndpointNormalizedModel541.v10 p tau mu), (EndpointNormalizedModel541.v11 p tau mu), (EndpointNormalizedModel541.v12 p tau mu), (EndpointNormalizedModel541.v13 p tau mu), (EndpointNormalizedModel541.v14 p tau mu), (EndpointNormalizedModel541.v15 p tau mu), (EndpointNormalizedModel541.v16 p tau mu), (EndpointNormalizedModel541.v17 p tau mu), (EndpointNormalizedModel541.v18 p tau mu), (EndpointNormalizedModel541.v19 p tau mu), (EndpointNormalizedModel541.v20 p tau mu), (EndpointNormalizedModel541.v21 p tau mu), (EndpointNormalizedModel541.v22 p tau mu), (EndpointNormalizedModel541.v23 p tau mu), (EndpointNormalizedModel541.v24 p tau mu), (EndpointNormalizedModel541.v25 p tau mu), (EndpointNormalizedModel541.v26 p tau mu), (EndpointNormalizedModel541.v27 p tau mu), (EndpointNormalizedModel541.v28 p tau mu), (EndpointNormalizedModel541.v29 p tau mu), (EndpointNormalizedModel541.v30 p tau mu), (EndpointNormalizedModel541.v31 p tau mu), (EndpointNormalizedModel541.v32 p tau mu), (EndpointNormalizedModel541.v33 p tau mu), (EndpointNormalizedModel541.v34 p tau mu), (EndpointNormalizedModel541.v35 p tau mu), (EndpointNormalizedModel541.v36 p tau mu), (EndpointNormalizedModel541.v37 p tau mu), (EndpointNormalizedModel541.v38 p tau mu), (EndpointNormalizedModel541.v39 p tau mu), (EndpointNormalizedModel541.v40 p tau mu), (EndpointNormalizedModel541.v41 p tau mu), (EndpointNormalizedModel541.v42 p tau mu), (EndpointNormalizedModel541.v43 p tau mu), (EndpointNormalizedModel541.v44 p tau mu), (EndpointNormalizedModel541.v45 p tau mu), (EndpointNormalizedModel541.v46 p tau mu), (EndpointNormalizedModel541.v47 p tau mu), (EndpointNormalizedModel541.v48 p tau mu), (EndpointNormalizedModel541.v49 p tau mu), (EndpointNormalizedModel541.v50 p tau mu), (EndpointNormalizedModel541.v51 p tau mu), (EndpointNormalizedModel541.v52 p tau mu)] := by
  have hs : (skeleton B thetaQ).take 53 = (skeleton B thetaQ).take 52 ++
      [(skeleton B thetaQ).getD 52 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_52 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_54 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 54) = some [(EndpointNormalizedModel541.v0 p tau mu), (EndpointNormalizedModel541.v1 p tau mu), (EndpointNormalizedModel541.v2 p tau mu), (EndpointNormalizedModel541.v3 p tau mu), (EndpointNormalizedModel541.v4 p tau mu), (EndpointNormalizedModel541.v5 p tau mu), (EndpointNormalizedModel541.v6 p tau mu), (EndpointNormalizedModel541.v7 p tau mu), (EndpointNormalizedModel541.v8 p tau mu), (EndpointNormalizedModel541.v9 p tau mu), (EndpointNormalizedModel541.v10 p tau mu), (EndpointNormalizedModel541.v11 p tau mu), (EndpointNormalizedModel541.v12 p tau mu), (EndpointNormalizedModel541.v13 p tau mu), (EndpointNormalizedModel541.v14 p tau mu), (EndpointNormalizedModel541.v15 p tau mu), (EndpointNormalizedModel541.v16 p tau mu), (EndpointNormalizedModel541.v17 p tau mu), (EndpointNormalizedModel541.v18 p tau mu), (EndpointNormalizedModel541.v19 p tau mu), (EndpointNormalizedModel541.v20 p tau mu), (EndpointNormalizedModel541.v21 p tau mu), (EndpointNormalizedModel541.v22 p tau mu), (EndpointNormalizedModel541.v23 p tau mu), (EndpointNormalizedModel541.v24 p tau mu), (EndpointNormalizedModel541.v25 p tau mu), (EndpointNormalizedModel541.v26 p tau mu), (EndpointNormalizedModel541.v27 p tau mu), (EndpointNormalizedModel541.v28 p tau mu), (EndpointNormalizedModel541.v29 p tau mu), (EndpointNormalizedModel541.v30 p tau mu), (EndpointNormalizedModel541.v31 p tau mu), (EndpointNormalizedModel541.v32 p tau mu), (EndpointNormalizedModel541.v33 p tau mu), (EndpointNormalizedModel541.v34 p tau mu), (EndpointNormalizedModel541.v35 p tau mu), (EndpointNormalizedModel541.v36 p tau mu), (EndpointNormalizedModel541.v37 p tau mu), (EndpointNormalizedModel541.v38 p tau mu), (EndpointNormalizedModel541.v39 p tau mu), (EndpointNormalizedModel541.v40 p tau mu), (EndpointNormalizedModel541.v41 p tau mu), (EndpointNormalizedModel541.v42 p tau mu), (EndpointNormalizedModel541.v43 p tau mu), (EndpointNormalizedModel541.v44 p tau mu), (EndpointNormalizedModel541.v45 p tau mu), (EndpointNormalizedModel541.v46 p tau mu), (EndpointNormalizedModel541.v47 p tau mu), (EndpointNormalizedModel541.v48 p tau mu), (EndpointNormalizedModel541.v49 p tau mu), (EndpointNormalizedModel541.v50 p tau mu), (EndpointNormalizedModel541.v51 p tau mu), (EndpointNormalizedModel541.v52 p tau mu), (EndpointNormalizedModel541.v53 p tau mu)] := by
  have hs : (skeleton B thetaQ).take 54 = (skeleton B thetaQ).take 53 ++
      [(skeleton B thetaQ).getD 53 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_53 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_55 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 55) = some [(EndpointNormalizedModel541.v0 p tau mu), (EndpointNormalizedModel541.v1 p tau mu), (EndpointNormalizedModel541.v2 p tau mu), (EndpointNormalizedModel541.v3 p tau mu), (EndpointNormalizedModel541.v4 p tau mu), (EndpointNormalizedModel541.v5 p tau mu), (EndpointNormalizedModel541.v6 p tau mu), (EndpointNormalizedModel541.v7 p tau mu), (EndpointNormalizedModel541.v8 p tau mu), (EndpointNormalizedModel541.v9 p tau mu), (EndpointNormalizedModel541.v10 p tau mu), (EndpointNormalizedModel541.v11 p tau mu), (EndpointNormalizedModel541.v12 p tau mu), (EndpointNormalizedModel541.v13 p tau mu), (EndpointNormalizedModel541.v14 p tau mu), (EndpointNormalizedModel541.v15 p tau mu), (EndpointNormalizedModel541.v16 p tau mu), (EndpointNormalizedModel541.v17 p tau mu), (EndpointNormalizedModel541.v18 p tau mu), (EndpointNormalizedModel541.v19 p tau mu), (EndpointNormalizedModel541.v20 p tau mu), (EndpointNormalizedModel541.v21 p tau mu), (EndpointNormalizedModel541.v22 p tau mu), (EndpointNormalizedModel541.v23 p tau mu), (EndpointNormalizedModel541.v24 p tau mu), (EndpointNormalizedModel541.v25 p tau mu), (EndpointNormalizedModel541.v26 p tau mu), (EndpointNormalizedModel541.v27 p tau mu), (EndpointNormalizedModel541.v28 p tau mu), (EndpointNormalizedModel541.v29 p tau mu), (EndpointNormalizedModel541.v30 p tau mu), (EndpointNormalizedModel541.v31 p tau mu), (EndpointNormalizedModel541.v32 p tau mu), (EndpointNormalizedModel541.v33 p tau mu), (EndpointNormalizedModel541.v34 p tau mu), (EndpointNormalizedModel541.v35 p tau mu), (EndpointNormalizedModel541.v36 p tau mu), (EndpointNormalizedModel541.v37 p tau mu), (EndpointNormalizedModel541.v38 p tau mu), (EndpointNormalizedModel541.v39 p tau mu), (EndpointNormalizedModel541.v40 p tau mu), (EndpointNormalizedModel541.v41 p tau mu), (EndpointNormalizedModel541.v42 p tau mu), (EndpointNormalizedModel541.v43 p tau mu), (EndpointNormalizedModel541.v44 p tau mu), (EndpointNormalizedModel541.v45 p tau mu), (EndpointNormalizedModel541.v46 p tau mu), (EndpointNormalizedModel541.v47 p tau mu), (EndpointNormalizedModel541.v48 p tau mu), (EndpointNormalizedModel541.v49 p tau mu), (EndpointNormalizedModel541.v50 p tau mu), (EndpointNormalizedModel541.v51 p tau mu), (EndpointNormalizedModel541.v52 p tau mu), (EndpointNormalizedModel541.v53 p tau mu), (EndpointNormalizedModel541.v54 p tau mu)] := by
  have hs : (skeleton B thetaQ).take 55 = (skeleton B thetaQ).take 54 ++
      [(skeleton B thetaQ).getD 54 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_54 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_56 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 56) = some [(EndpointNormalizedModel541.v0 p tau mu), (EndpointNormalizedModel541.v1 p tau mu), (EndpointNormalizedModel541.v2 p tau mu), (EndpointNormalizedModel541.v3 p tau mu), (EndpointNormalizedModel541.v4 p tau mu), (EndpointNormalizedModel541.v5 p tau mu), (EndpointNormalizedModel541.v6 p tau mu), (EndpointNormalizedModel541.v7 p tau mu), (EndpointNormalizedModel541.v8 p tau mu), (EndpointNormalizedModel541.v9 p tau mu), (EndpointNormalizedModel541.v10 p tau mu), (EndpointNormalizedModel541.v11 p tau mu), (EndpointNormalizedModel541.v12 p tau mu), (EndpointNormalizedModel541.v13 p tau mu), (EndpointNormalizedModel541.v14 p tau mu), (EndpointNormalizedModel541.v15 p tau mu), (EndpointNormalizedModel541.v16 p tau mu), (EndpointNormalizedModel541.v17 p tau mu), (EndpointNormalizedModel541.v18 p tau mu), (EndpointNormalizedModel541.v19 p tau mu), (EndpointNormalizedModel541.v20 p tau mu), (EndpointNormalizedModel541.v21 p tau mu), (EndpointNormalizedModel541.v22 p tau mu), (EndpointNormalizedModel541.v23 p tau mu), (EndpointNormalizedModel541.v24 p tau mu), (EndpointNormalizedModel541.v25 p tau mu), (EndpointNormalizedModel541.v26 p tau mu), (EndpointNormalizedModel541.v27 p tau mu), (EndpointNormalizedModel541.v28 p tau mu), (EndpointNormalizedModel541.v29 p tau mu), (EndpointNormalizedModel541.v30 p tau mu), (EndpointNormalizedModel541.v31 p tau mu), (EndpointNormalizedModel541.v32 p tau mu), (EndpointNormalizedModel541.v33 p tau mu), (EndpointNormalizedModel541.v34 p tau mu), (EndpointNormalizedModel541.v35 p tau mu), (EndpointNormalizedModel541.v36 p tau mu), (EndpointNormalizedModel541.v37 p tau mu), (EndpointNormalizedModel541.v38 p tau mu), (EndpointNormalizedModel541.v39 p tau mu), (EndpointNormalizedModel541.v40 p tau mu), (EndpointNormalizedModel541.v41 p tau mu), (EndpointNormalizedModel541.v42 p tau mu), (EndpointNormalizedModel541.v43 p tau mu), (EndpointNormalizedModel541.v44 p tau mu), (EndpointNormalizedModel541.v45 p tau mu), (EndpointNormalizedModel541.v46 p tau mu), (EndpointNormalizedModel541.v47 p tau mu), (EndpointNormalizedModel541.v48 p tau mu), (EndpointNormalizedModel541.v49 p tau mu), (EndpointNormalizedModel541.v50 p tau mu), (EndpointNormalizedModel541.v51 p tau mu), (EndpointNormalizedModel541.v52 p tau mu), (EndpointNormalizedModel541.v53 p tau mu), (EndpointNormalizedModel541.v54 p tau mu), (EndpointNormalizedModel541.v55 p tau mu)] := by
  have hs : (skeleton B thetaQ).take 56 = (skeleton B thetaQ).take 55 ++
      [(skeleton B thetaQ).getD 55 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_55 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_57 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 57) = some [(EndpointNormalizedModel541.v0 p tau mu), (EndpointNormalizedModel541.v1 p tau mu), (EndpointNormalizedModel541.v2 p tau mu), (EndpointNormalizedModel541.v3 p tau mu), (EndpointNormalizedModel541.v4 p tau mu), (EndpointNormalizedModel541.v5 p tau mu), (EndpointNormalizedModel541.v6 p tau mu), (EndpointNormalizedModel541.v7 p tau mu), (EndpointNormalizedModel541.v8 p tau mu), (EndpointNormalizedModel541.v9 p tau mu), (EndpointNormalizedModel541.v10 p tau mu), (EndpointNormalizedModel541.v11 p tau mu), (EndpointNormalizedModel541.v12 p tau mu), (EndpointNormalizedModel541.v13 p tau mu), (EndpointNormalizedModel541.v14 p tau mu), (EndpointNormalizedModel541.v15 p tau mu), (EndpointNormalizedModel541.v16 p tau mu), (EndpointNormalizedModel541.v17 p tau mu), (EndpointNormalizedModel541.v18 p tau mu), (EndpointNormalizedModel541.v19 p tau mu), (EndpointNormalizedModel541.v20 p tau mu), (EndpointNormalizedModel541.v21 p tau mu), (EndpointNormalizedModel541.v22 p tau mu), (EndpointNormalizedModel541.v23 p tau mu), (EndpointNormalizedModel541.v24 p tau mu), (EndpointNormalizedModel541.v25 p tau mu), (EndpointNormalizedModel541.v26 p tau mu), (EndpointNormalizedModel541.v27 p tau mu), (EndpointNormalizedModel541.v28 p tau mu), (EndpointNormalizedModel541.v29 p tau mu), (EndpointNormalizedModel541.v30 p tau mu), (EndpointNormalizedModel541.v31 p tau mu), (EndpointNormalizedModel541.v32 p tau mu), (EndpointNormalizedModel541.v33 p tau mu), (EndpointNormalizedModel541.v34 p tau mu), (EndpointNormalizedModel541.v35 p tau mu), (EndpointNormalizedModel541.v36 p tau mu), (EndpointNormalizedModel541.v37 p tau mu), (EndpointNormalizedModel541.v38 p tau mu), (EndpointNormalizedModel541.v39 p tau mu), (EndpointNormalizedModel541.v40 p tau mu), (EndpointNormalizedModel541.v41 p tau mu), (EndpointNormalizedModel541.v42 p tau mu), (EndpointNormalizedModel541.v43 p tau mu), (EndpointNormalizedModel541.v44 p tau mu), (EndpointNormalizedModel541.v45 p tau mu), (EndpointNormalizedModel541.v46 p tau mu), (EndpointNormalizedModel541.v47 p tau mu), (EndpointNormalizedModel541.v48 p tau mu), (EndpointNormalizedModel541.v49 p tau mu), (EndpointNormalizedModel541.v50 p tau mu), (EndpointNormalizedModel541.v51 p tau mu), (EndpointNormalizedModel541.v52 p tau mu), (EndpointNormalizedModel541.v53 p tau mu), (EndpointNormalizedModel541.v54 p tau mu), (EndpointNormalizedModel541.v55 p tau mu), (EndpointNormalizedModel541.v56 p tau mu)] := by
  have hs : (skeleton B thetaQ).take 57 = (skeleton B thetaQ).take 56 ++
      [(skeleton B thetaQ).getD 56 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_56 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_58 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 58) = some [(EndpointNormalizedModel541.v0 p tau mu), (EndpointNormalizedModel541.v1 p tau mu), (EndpointNormalizedModel541.v2 p tau mu), (EndpointNormalizedModel541.v3 p tau mu), (EndpointNormalizedModel541.v4 p tau mu), (EndpointNormalizedModel541.v5 p tau mu), (EndpointNormalizedModel541.v6 p tau mu), (EndpointNormalizedModel541.v7 p tau mu), (EndpointNormalizedModel541.v8 p tau mu), (EndpointNormalizedModel541.v9 p tau mu), (EndpointNormalizedModel541.v10 p tau mu), (EndpointNormalizedModel541.v11 p tau mu), (EndpointNormalizedModel541.v12 p tau mu), (EndpointNormalizedModel541.v13 p tau mu), (EndpointNormalizedModel541.v14 p tau mu), (EndpointNormalizedModel541.v15 p tau mu), (EndpointNormalizedModel541.v16 p tau mu), (EndpointNormalizedModel541.v17 p tau mu), (EndpointNormalizedModel541.v18 p tau mu), (EndpointNormalizedModel541.v19 p tau mu), (EndpointNormalizedModel541.v20 p tau mu), (EndpointNormalizedModel541.v21 p tau mu), (EndpointNormalizedModel541.v22 p tau mu), (EndpointNormalizedModel541.v23 p tau mu), (EndpointNormalizedModel541.v24 p tau mu), (EndpointNormalizedModel541.v25 p tau mu), (EndpointNormalizedModel541.v26 p tau mu), (EndpointNormalizedModel541.v27 p tau mu), (EndpointNormalizedModel541.v28 p tau mu), (EndpointNormalizedModel541.v29 p tau mu), (EndpointNormalizedModel541.v30 p tau mu), (EndpointNormalizedModel541.v31 p tau mu), (EndpointNormalizedModel541.v32 p tau mu), (EndpointNormalizedModel541.v33 p tau mu), (EndpointNormalizedModel541.v34 p tau mu), (EndpointNormalizedModel541.v35 p tau mu), (EndpointNormalizedModel541.v36 p tau mu), (EndpointNormalizedModel541.v37 p tau mu), (EndpointNormalizedModel541.v38 p tau mu), (EndpointNormalizedModel541.v39 p tau mu), (EndpointNormalizedModel541.v40 p tau mu), (EndpointNormalizedModel541.v41 p tau mu), (EndpointNormalizedModel541.v42 p tau mu), (EndpointNormalizedModel541.v43 p tau mu), (EndpointNormalizedModel541.v44 p tau mu), (EndpointNormalizedModel541.v45 p tau mu), (EndpointNormalizedModel541.v46 p tau mu), (EndpointNormalizedModel541.v47 p tau mu), (EndpointNormalizedModel541.v48 p tau mu), (EndpointNormalizedModel541.v49 p tau mu), (EndpointNormalizedModel541.v50 p tau mu), (EndpointNormalizedModel541.v51 p tau mu), (EndpointNormalizedModel541.v52 p tau mu), (EndpointNormalizedModel541.v53 p tau mu), (EndpointNormalizedModel541.v54 p tau mu), (EndpointNormalizedModel541.v55 p tau mu), (EndpointNormalizedModel541.v56 p tau mu), (EndpointNormalizedModel541.v57 p tau mu)] := by
  have hs : (skeleton B thetaQ).take 58 = (skeleton B thetaQ).take 57 ++
      [(skeleton B thetaQ).getD 57 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_57 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_59 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 59) = some [(EndpointNormalizedModel541.v0 p tau mu), (EndpointNormalizedModel541.v1 p tau mu), (EndpointNormalizedModel541.v2 p tau mu), (EndpointNormalizedModel541.v3 p tau mu), (EndpointNormalizedModel541.v4 p tau mu), (EndpointNormalizedModel541.v5 p tau mu), (EndpointNormalizedModel541.v6 p tau mu), (EndpointNormalizedModel541.v7 p tau mu), (EndpointNormalizedModel541.v8 p tau mu), (EndpointNormalizedModel541.v9 p tau mu), (EndpointNormalizedModel541.v10 p tau mu), (EndpointNormalizedModel541.v11 p tau mu), (EndpointNormalizedModel541.v12 p tau mu), (EndpointNormalizedModel541.v13 p tau mu), (EndpointNormalizedModel541.v14 p tau mu), (EndpointNormalizedModel541.v15 p tau mu), (EndpointNormalizedModel541.v16 p tau mu), (EndpointNormalizedModel541.v17 p tau mu), (EndpointNormalizedModel541.v18 p tau mu), (EndpointNormalizedModel541.v19 p tau mu), (EndpointNormalizedModel541.v20 p tau mu), (EndpointNormalizedModel541.v21 p tau mu), (EndpointNormalizedModel541.v22 p tau mu), (EndpointNormalizedModel541.v23 p tau mu), (EndpointNormalizedModel541.v24 p tau mu), (EndpointNormalizedModel541.v25 p tau mu), (EndpointNormalizedModel541.v26 p tau mu), (EndpointNormalizedModel541.v27 p tau mu), (EndpointNormalizedModel541.v28 p tau mu), (EndpointNormalizedModel541.v29 p tau mu), (EndpointNormalizedModel541.v30 p tau mu), (EndpointNormalizedModel541.v31 p tau mu), (EndpointNormalizedModel541.v32 p tau mu), (EndpointNormalizedModel541.v33 p tau mu), (EndpointNormalizedModel541.v34 p tau mu), (EndpointNormalizedModel541.v35 p tau mu), (EndpointNormalizedModel541.v36 p tau mu), (EndpointNormalizedModel541.v37 p tau mu), (EndpointNormalizedModel541.v38 p tau mu), (EndpointNormalizedModel541.v39 p tau mu), (EndpointNormalizedModel541.v40 p tau mu), (EndpointNormalizedModel541.v41 p tau mu), (EndpointNormalizedModel541.v42 p tau mu), (EndpointNormalizedModel541.v43 p tau mu), (EndpointNormalizedModel541.v44 p tau mu), (EndpointNormalizedModel541.v45 p tau mu), (EndpointNormalizedModel541.v46 p tau mu), (EndpointNormalizedModel541.v47 p tau mu), (EndpointNormalizedModel541.v48 p tau mu), (EndpointNormalizedModel541.v49 p tau mu), (EndpointNormalizedModel541.v50 p tau mu), (EndpointNormalizedModel541.v51 p tau mu), (EndpointNormalizedModel541.v52 p tau mu), (EndpointNormalizedModel541.v53 p tau mu), (EndpointNormalizedModel541.v54 p tau mu), (EndpointNormalizedModel541.v55 p tau mu), (EndpointNormalizedModel541.v56 p tau mu), (EndpointNormalizedModel541.v57 p tau mu), (EndpointNormalizedModel541.v58 p tau mu)] := by
  have hs : (skeleton B thetaQ).take 59 = (skeleton B thetaQ).take 58 ++
      [(skeleton B thetaQ).getD 58 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_58 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem _root_.solution (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 60) = some [(EndpointNormalizedModel541.v0 p tau mu), (EndpointNormalizedModel541.v1 p tau mu), (EndpointNormalizedModel541.v2 p tau mu), (EndpointNormalizedModel541.v3 p tau mu), (EndpointNormalizedModel541.v4 p tau mu), (EndpointNormalizedModel541.v5 p tau mu), (EndpointNormalizedModel541.v6 p tau mu), (EndpointNormalizedModel541.v7 p tau mu), (EndpointNormalizedModel541.v8 p tau mu), (EndpointNormalizedModel541.v9 p tau mu), (EndpointNormalizedModel541.v10 p tau mu), (EndpointNormalizedModel541.v11 p tau mu), (EndpointNormalizedModel541.v12 p tau mu), (EndpointNormalizedModel541.v13 p tau mu), (EndpointNormalizedModel541.v14 p tau mu), (EndpointNormalizedModel541.v15 p tau mu), (EndpointNormalizedModel541.v16 p tau mu), (EndpointNormalizedModel541.v17 p tau mu), (EndpointNormalizedModel541.v18 p tau mu), (EndpointNormalizedModel541.v19 p tau mu), (EndpointNormalizedModel541.v20 p tau mu), (EndpointNormalizedModel541.v21 p tau mu), (EndpointNormalizedModel541.v22 p tau mu), (EndpointNormalizedModel541.v23 p tau mu), (EndpointNormalizedModel541.v24 p tau mu), (EndpointNormalizedModel541.v25 p tau mu), (EndpointNormalizedModel541.v26 p tau mu), (EndpointNormalizedModel541.v27 p tau mu), (EndpointNormalizedModel541.v28 p tau mu), (EndpointNormalizedModel541.v29 p tau mu), (EndpointNormalizedModel541.v30 p tau mu), (EndpointNormalizedModel541.v31 p tau mu), (EndpointNormalizedModel541.v32 p tau mu), (EndpointNormalizedModel541.v33 p tau mu), (EndpointNormalizedModel541.v34 p tau mu), (EndpointNormalizedModel541.v35 p tau mu), (EndpointNormalizedModel541.v36 p tau mu), (EndpointNormalizedModel541.v37 p tau mu), (EndpointNormalizedModel541.v38 p tau mu), (EndpointNormalizedModel541.v39 p tau mu), (EndpointNormalizedModel541.v40 p tau mu), (EndpointNormalizedModel541.v41 p tau mu), (EndpointNormalizedModel541.v42 p tau mu), (EndpointNormalizedModel541.v43 p tau mu), (EndpointNormalizedModel541.v44 p tau mu), (EndpointNormalizedModel541.v45 p tau mu), (EndpointNormalizedModel541.v46 p tau mu), (EndpointNormalizedModel541.v47 p tau mu), (EndpointNormalizedModel541.v48 p tau mu), (EndpointNormalizedModel541.v49 p tau mu), (EndpointNormalizedModel541.v50 p tau mu), (EndpointNormalizedModel541.v51 p tau mu), (EndpointNormalizedModel541.v52 p tau mu), (EndpointNormalizedModel541.v53 p tau mu), (EndpointNormalizedModel541.v54 p tau mu), (EndpointNormalizedModel541.v55 p tau mu), (EndpointNormalizedModel541.v56 p tau mu), (EndpointNormalizedModel541.v57 p tau mu), (EndpointNormalizedModel541.v58 p tau mu), (EndpointNormalizedModel541.v59 p tau mu)] := by
  have hs : (skeleton B thetaQ).take 60 = (skeleton B thetaQ).take 59 ++
      [(skeleton B thetaQ).getD 59 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_59 B thetaQ p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
