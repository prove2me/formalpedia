-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.NormalizedModelFrame.normalized_model_enclosed
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-15T14:42:59.56287+00:00
-- url     : https://prove2.me/submissions/713d874e-1c57-45ac-bd40-2e8d0796a0f1

import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_9f.hex_bb.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ArithmeticGraph
import Definitions.hex_05.hex_ed.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_EndpointFinal_EndpointCell541V2
import Definitions.hex_d0.hex_83.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_EndpointNormalizedValues541
import Definitions.hex_84.hex_63.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_GraphPrefixSemanticsV2
import Definitions.hex_b3.hex_b3.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_NormalizedModelFrameV2
import Definitions.hex_a6.hex_67.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_NormalizedModelFrameV2_BoundsAt
import Definitions.hex_41.hex_ce.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_SourceEncodingEquality
import Definitions.hex_a3.hex_a7.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_SourceTemplateDefinitions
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
import Theorems.hex_f9.hex_07.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ArithmeticGraph_graphCheck_sound
import Theorems.hex_77.hex_c3.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_EndpointNormalizedModel541_normalized_model
import Theorems.hex_5d.hex_e0.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_EndpointNormalizedModel541_prefix_99
import Theorems.hex_23.hex_ad.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_GraphPrefixSemantics_prefix_containment
import Theorems.hex_98.hex_77.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_NormalizedModelFrame_contains_at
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
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell541V2
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell541V2
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.GraphPrefixSemantics
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.GraphPrefixSemantics
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.NormalizedModelFrame
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.NormalizedModelFrame
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SourceTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SourceTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.VaryingPowerTrace
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.VaryingPowerTrace
namespace HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
end HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
open HlawkaSchatten.AboveExponent.Checks
open ArithmeticGraph SourceTemplate
private noncomputable def realValues (p tau mu : ℝ) : List ℝ := [
  v0 p tau mu,
  v1 p tau mu,
  v2 p tau mu,
  v3 p tau mu,
  v4 p tau mu,
  v5 p tau mu,
  v6 p tau mu,
  v7 p tau mu,
  v8 p tau mu,
  v9 p tau mu,
  v10 p tau mu,
  v11 p tau mu,
  v12 p tau mu,
  v13 p tau mu,
  v14 p tau mu,
  v15 p tau mu,
  v16 p tau mu,
  v17 p tau mu,
  v18 p tau mu,
  v19 p tau mu,
  v20 p tau mu,
  v21 p tau mu,
  v22 p tau mu,
  v23 p tau mu,
  v24 p tau mu,
  v25 p tau mu,
  v26 p tau mu,
  v27 p tau mu,
  v28 p tau mu,
  v29 p tau mu,
  v30 p tau mu,
  v31 p tau mu,
  v32 p tau mu,
  v33 p tau mu,
  v34 p tau mu,
  v35 p tau mu,
  v36 p tau mu,
  v37 p tau mu,
  v38 p tau mu,
  v39 p tau mu,
  v40 p tau mu,
  v41 p tau mu,
  v42 p tau mu,
  v43 p tau mu,
  v44 p tau mu,
  v45 p tau mu,
  v46 p tau mu,
  v47 p tau mu,
  v48 p tau mu,
  v49 p tau mu,
  v50 p tau mu,
  v51 p tau mu,
  v52 p tau mu,
  v53 p tau mu,
  v54 p tau mu,
  v55 p tau mu,
  v56 p tau mu,
  v57 p tau mu,
  v58 p tau mu,
  v59 p tau mu,
  v60 p tau mu,
  v61 p tau mu,
  v62 p tau mu,
  v63 p tau mu,
  v64 p tau mu,
  v65 p tau mu,
  v66 p tau mu,
  v67 p tau mu,
  v68 p tau mu,
  v69 p tau mu,
  v70 p tau mu,
  v71 p tau mu,
  v72 p tau mu,
  v73 p tau mu,
  v74 p tau mu,
  v75 p tau mu,
  v76 p tau mu,
  v77 p tau mu,
  v78 p tau mu,
  v79 p tau mu,
  v80 p tau mu,
  v81 p tau mu,
  v82 p tau mu,
  v83 p tau mu,
  v84 p tau mu,
  v85 p tau mu,
  v86 p tau mu,
  v87 p tau mu,
  v88 p tau mu,
  v89 p tau mu,
  v90 p tau mu,
  v91 p tau mu,
  v92 p tau mu,
  v93 p tau mu,
  v94 p tau mu,
  v95 p tau mu,
  v96 p tau mu,
  v97 p tau mu,
  v98 p tau mu,
  v99 p tau mu,
  v100 p tau mu,
  v101 p tau mu,
  v102 p tau mu]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
open HlawkaSchatten.AboveExponent.Checks
open ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_100 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 100) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu, v4 p tau mu, v5 p tau mu, v6 p tau mu, v7 p tau mu, v8 p tau mu, v9 p tau mu, v10 p tau mu, v11 p tau mu, v12 p tau mu, v13 p tau mu, v14 p tau mu, v15 p tau mu, v16 p tau mu, v17 p tau mu, v18 p tau mu, v19 p tau mu, v20 p tau mu, v21 p tau mu, v22 p tau mu, v23 p tau mu, v24 p tau mu, v25 p tau mu, v26 p tau mu, v27 p tau mu, v28 p tau mu, v29 p tau mu, v30 p tau mu, v31 p tau mu, v32 p tau mu, v33 p tau mu, v34 p tau mu, v35 p tau mu, v36 p tau mu, v37 p tau mu, v38 p tau mu, v39 p tau mu, v40 p tau mu, v41 p tau mu, v42 p tau mu, v43 p tau mu, v44 p tau mu, v45 p tau mu, v46 p tau mu, v47 p tau mu, v48 p tau mu, v49 p tau mu, v50 p tau mu, v51 p tau mu, v52 p tau mu, v53 p tau mu, v54 p tau mu, v55 p tau mu, v56 p tau mu, v57 p tau mu, v58 p tau mu, v59 p tau mu, v60 p tau mu, v61 p tau mu, v62 p tau mu, v63 p tau mu, v64 p tau mu, v65 p tau mu, v66 p tau mu, v67 p tau mu, v68 p tau mu, v69 p tau mu, v70 p tau mu, v71 p tau mu, v72 p tau mu, v73 p tau mu, v74 p tau mu, v75 p tau mu, v76 p tau mu, v77 p tau mu, v78 p tau mu, v79 p tau mu, v80 p tau mu, v81 p tau mu, v82 p tau mu, v83 p tau mu, v84 p tau mu, v85 p tau mu, v86 p tau mu, v87 p tau mu, v88 p tau mu, v89 p tau mu, v90 p tau mu, v91 p tau mu, v92 p tau mu, v93 p tau mu, v94 p tau mu, v95 p tau mu, v96 p tau mu, v97 p tau mu, v98 p tau mu, v99 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 100 =
      EndpointFinal.Cell541V2.nodes.take 99 ++
        [EndpointFinal.Cell541V2.nodes.getD 99 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_99 p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
open HlawkaSchatten.AboveExponent.Checks
open ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_101 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 101) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu, v4 p tau mu, v5 p tau mu, v6 p tau mu, v7 p tau mu, v8 p tau mu, v9 p tau mu, v10 p tau mu, v11 p tau mu, v12 p tau mu, v13 p tau mu, v14 p tau mu, v15 p tau mu, v16 p tau mu, v17 p tau mu, v18 p tau mu, v19 p tau mu, v20 p tau mu, v21 p tau mu, v22 p tau mu, v23 p tau mu, v24 p tau mu, v25 p tau mu, v26 p tau mu, v27 p tau mu, v28 p tau mu, v29 p tau mu, v30 p tau mu, v31 p tau mu, v32 p tau mu, v33 p tau mu, v34 p tau mu, v35 p tau mu, v36 p tau mu, v37 p tau mu, v38 p tau mu, v39 p tau mu, v40 p tau mu, v41 p tau mu, v42 p tau mu, v43 p tau mu, v44 p tau mu, v45 p tau mu, v46 p tau mu, v47 p tau mu, v48 p tau mu, v49 p tau mu, v50 p tau mu, v51 p tau mu, v52 p tau mu, v53 p tau mu, v54 p tau mu, v55 p tau mu, v56 p tau mu, v57 p tau mu, v58 p tau mu, v59 p tau mu, v60 p tau mu, v61 p tau mu, v62 p tau mu, v63 p tau mu, v64 p tau mu, v65 p tau mu, v66 p tau mu, v67 p tau mu, v68 p tau mu, v69 p tau mu, v70 p tau mu, v71 p tau mu, v72 p tau mu, v73 p tau mu, v74 p tau mu, v75 p tau mu, v76 p tau mu, v77 p tau mu, v78 p tau mu, v79 p tau mu, v80 p tau mu, v81 p tau mu, v82 p tau mu, v83 p tau mu, v84 p tau mu, v85 p tau mu, v86 p tau mu, v87 p tau mu, v88 p tau mu, v89 p tau mu, v90 p tau mu, v91 p tau mu, v92 p tau mu, v93 p tau mu, v94 p tau mu, v95 p tau mu, v96 p tau mu, v97 p tau mu, v98 p tau mu, v99 p tau mu, v100 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 101 =
      EndpointFinal.Cell541V2.nodes.take 100 ++
        [EndpointFinal.Cell541V2.nodes.getD 100 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_100 p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
open HlawkaSchatten.AboveExponent.Checks
open ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_102 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 102) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu, v4 p tau mu, v5 p tau mu, v6 p tau mu, v7 p tau mu, v8 p tau mu, v9 p tau mu, v10 p tau mu, v11 p tau mu, v12 p tau mu, v13 p tau mu, v14 p tau mu, v15 p tau mu, v16 p tau mu, v17 p tau mu, v18 p tau mu, v19 p tau mu, v20 p tau mu, v21 p tau mu, v22 p tau mu, v23 p tau mu, v24 p tau mu, v25 p tau mu, v26 p tau mu, v27 p tau mu, v28 p tau mu, v29 p tau mu, v30 p tau mu, v31 p tau mu, v32 p tau mu, v33 p tau mu, v34 p tau mu, v35 p tau mu, v36 p tau mu, v37 p tau mu, v38 p tau mu, v39 p tau mu, v40 p tau mu, v41 p tau mu, v42 p tau mu, v43 p tau mu, v44 p tau mu, v45 p tau mu, v46 p tau mu, v47 p tau mu, v48 p tau mu, v49 p tau mu, v50 p tau mu, v51 p tau mu, v52 p tau mu, v53 p tau mu, v54 p tau mu, v55 p tau mu, v56 p tau mu, v57 p tau mu, v58 p tau mu, v59 p tau mu, v60 p tau mu, v61 p tau mu, v62 p tau mu, v63 p tau mu, v64 p tau mu, v65 p tau mu, v66 p tau mu, v67 p tau mu, v68 p tau mu, v69 p tau mu, v70 p tau mu, v71 p tau mu, v72 p tau mu, v73 p tau mu, v74 p tau mu, v75 p tau mu, v76 p tau mu, v77 p tau mu, v78 p tau mu, v79 p tau mu, v80 p tau mu, v81 p tau mu, v82 p tau mu, v83 p tau mu, v84 p tau mu, v85 p tau mu, v86 p tau mu, v87 p tau mu, v88 p tau mu, v89 p tau mu, v90 p tau mu, v91 p tau mu, v92 p tau mu, v93 p tau mu, v94 p tau mu, v95 p tau mu, v96 p tau mu, v97 p tau mu, v98 p tau mu, v99 p tau mu, v100 p tau mu, v101 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 102 =
      EndpointFinal.Cell541V2.nodes.take 101 ++
        [EndpointFinal.Cell541V2.nodes.getD 101 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_101 p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
open HlawkaSchatten.AboveExponent.Checks
open ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_103 (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 103) = some [v0 p tau mu, v1 p tau mu, v2 p tau mu, v3 p tau mu, v4 p tau mu, v5 p tau mu, v6 p tau mu, v7 p tau mu, v8 p tau mu, v9 p tau mu, v10 p tau mu, v11 p tau mu, v12 p tau mu, v13 p tau mu, v14 p tau mu, v15 p tau mu, v16 p tau mu, v17 p tau mu, v18 p tau mu, v19 p tau mu, v20 p tau mu, v21 p tau mu, v22 p tau mu, v23 p tau mu, v24 p tau mu, v25 p tau mu, v26 p tau mu, v27 p tau mu, v28 p tau mu, v29 p tau mu, v30 p tau mu, v31 p tau mu, v32 p tau mu, v33 p tau mu, v34 p tau mu, v35 p tau mu, v36 p tau mu, v37 p tau mu, v38 p tau mu, v39 p tau mu, v40 p tau mu, v41 p tau mu, v42 p tau mu, v43 p tau mu, v44 p tau mu, v45 p tau mu, v46 p tau mu, v47 p tau mu, v48 p tau mu, v49 p tau mu, v50 p tau mu, v51 p tau mu, v52 p tau mu, v53 p tau mu, v54 p tau mu, v55 p tau mu, v56 p tau mu, v57 p tau mu, v58 p tau mu, v59 p tau mu, v60 p tau mu, v61 p tau mu, v62 p tau mu, v63 p tau mu, v64 p tau mu, v65 p tau mu, v66 p tau mu, v67 p tau mu, v68 p tau mu, v69 p tau mu, v70 p tau mu, v71 p tau mu, v72 p tau mu, v73 p tau mu, v74 p tau mu, v75 p tau mu, v76 p tau mu, v77 p tau mu, v78 p tau mu, v79 p tau mu, v80 p tau mu, v81 p tau mu, v82 p tau mu, v83 p tau mu, v84 p tau mu, v85 p tau mu, v86 p tau mu, v87 p tau mu, v88 p tau mu, v89 p tau mu, v90 p tau mu, v91 p tau mu, v92 p tau mu, v93 p tau mu, v94 p tau mu, v95 p tau mu, v96 p tau mu, v97 p tau mu, v98 p tau mu, v99 p tau mu, v100 p tau mu, v101 p tau mu, v102 p tau mu] := by
  have hs : EndpointFinal.Cell541V2.nodes.take 103 =
      EndpointFinal.Cell541V2.nodes.take 102 ++
        [EndpointFinal.Cell541V2.nodes.getD 102 ⟨.input 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_102 p tau mu]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
open HlawkaSchatten.AboveExponent.Checks
open ArithmeticGraph SourceTemplate
private theorem eval_normalized_prefix (p tau mu : ℝ) :
    evalGraph [p,tau,mu] (EndpointFinal.Cell541V2.nodes.take 103) = some (realValues p tau mu) := by
  exact prefix_103 p tau mu
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.GraphPrefixSemantics
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval VaryingPowerTrace ArithmeticGraph SourceTemplate
private theorem evalNode_erase (inputs : List ℝ) (bounds bounds' : List RatBounds)
    (values : List ℝ) (operation : Operation) (hfree : endpointFree operation = true) :
    evalNode inputs bounds values operation =
      evalNode inputs bounds' values (erasePowerWitnesses operation) := by
  cases operation <;> try rfl
  simp [endpointFree] at hfree
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.GraphPrefixSemantics

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.GraphPrefixSemantics
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval VaryingPowerTrace ArithmeticGraph SourceTemplate
private theorem evalFrom_erase (inputs : List ℝ) (nodes : List Node) :
    ∀ (bounds bounds' : List RatBounds) (values : List ℝ),
      nodes.all (fun node => endpointFree node.operation) = true →
      evalFrom inputs bounds values nodes = evalFrom inputs bounds' values (nodes.map eraseNode) := by
  induction nodes with
  | nil => intro bounds bounds' values _; rfl
  | cons node rest ih =>
      intro bounds bounds' values hfree
      obtain ⟨hf,hr⟩ := Bool.and_eq_true_iff.mp hfree
      simp only [List.map_cons, evalFrom, eraseNode]
      rw [evalNode_erase inputs bounds bounds' values node.operation hf]
      cases hv : evalNode inputs bounds' values (erasePowerWitnesses node.operation) with
      | none => rfl
      | some value =>
          exact ih (bounds ++ [node.bounds]) (bounds' ++ [⟨0,0⟩]) (values ++ [value]) hr
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.GraphPrefixSemantics

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.GraphPrefixSemantics
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval VaryingPowerTrace ArithmeticGraph SourceTemplate
private theorem evalGraph_erase (inputs : List ℝ) (nodes : List Node)
    (hfree : nodes.all (fun node => endpointFree node.operation) = true) :
    evalGraph inputs nodes = evalGraph inputs (nodes.map eraseNode) :=
  evalFrom_erase inputs nodes [] [] [] hfree
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.GraphPrefixSemantics

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.GraphPrefixSemantics
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval VaryingPowerTrace ArithmeticGraph SourceTemplate
private theorem shapeCheck_sound {nodes reference : List Node} (h : shapeCheck nodes reference = true)
    (inputs : List ℝ) : evalGraph inputs nodes = evalGraph inputs reference := by
  obtain ⟨hn,hr⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hr,he⟩ := Bool.and_eq_true_iff.mp hr
  have he' : nodes.map eraseNode = reference.map eraseNode := by
    simpa only [decide_eq_true_eq] using he
  exact (evalGraph_erase inputs nodes hn).trans
    ((congrArg (evalGraph inputs) he').trans (evalGraph_erase inputs reference hr).symm)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.GraphPrefixSemantics

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.NormalizedModelFrame
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph SourceTemplate GraphPrefixSemantics EndpointNormalizedModel541
private theorem normalized_values_enclosed {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : normalizedShapeCheck nodes = true) :
    List.Forall₂ (fun node value => Contains node.bounds value) (nodes.take 103) (realValues p tau mu) := by
  obtain ⟨ys,heval,hrel,_⟩ := graphCheck_sound hinputs hcheck
  have hprefix : evalGraph [p,tau,mu] (nodes.take 103) = some (realValues p tau mu) :=
    (shapeCheck_sound hshape [p,tau,mu]).trans (eval_normalized_prefix p tau mu)
  exact prefix_containment 103 (by rfl) hprefix heval hrel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.NormalizedModelFrame


namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.NormalizedModelFrame
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph SourceTemplate GraphPrefixSemantics EndpointNormalizedModel541
theorem _root_.solution {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : normalizedShapeCheck nodes = true) :
    NormalizedModelEnclosed nodes p tau mu := by
  have hrel := normalized_values_enclosed p tau mu hinputs hcheck hshape
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have hb := contains_at hrel 11 (by simp [realValues])
    have he : (realValues p tau mu).getD 11 0 = (normalizedModel p tau mu).a := by
      simpa [realValues, interpretedModel, List.getD] using
        congrArg RealNormalizedRoots.a (normalized_model p tau mu)
    rw [he] at hb
    exact hb
  · have hb := contains_at hrel 22 (by simp [realValues])
    have he : (realValues p tau mu).getD 22 0 = (normalizedModel p tau mu).u := by
      simpa [realValues, interpretedModel, List.getD] using
        congrArg RealNormalizedRoots.u (normalized_model p tau mu)
    rw [he] at hb
    exact hb
  · have hb := contains_at hrel 32 (by simp [realValues])
    have he : (realValues p tau mu).getD 32 0 = (normalizedModel p tau mu).r := by
      simpa [realValues, interpretedModel, List.getD] using
        congrArg RealNormalizedRoots.r (normalized_model p tau mu)
    rw [he] at hb
    exact hb
  · have hb := contains_at hrel 46 (by simp [realValues])
    have he : (realValues p tau mu).getD 46 0 = (normalizedModel p tau mu).C := by
      simpa [realValues, interpretedModel, List.getD] using
        congrArg RealNormalizedRoots.C (normalized_model p tau mu)
    rw [he] at hb
    exact hb
  · have hb := contains_at hrel 47 (by simp [realValues])
    have he : (realValues p tau mu).getD 47 0 = (normalizedModel p tau mu).d := by
      simpa [realValues, interpretedModel, List.getD] using
        congrArg RealNormalizedRoots.d (normalized_model p tau mu)
    rw [he] at hb
    exact hb
  · have hb := contains_at hrel 56 (by simp [realValues])
    have he : (realValues p tau mu).getD 56 0 = (normalizedModel p tau mu).nStar := by
      simpa [realValues, interpretedModel, List.getD] using
        congrArg RealNormalizedRoots.nStar (normalized_model p tau mu)
    rw [he] at hb
    exact hb
  · have hb := contains_at hrel 68 (by simp [realValues])
    have he : (realValues p tau mu).getD 68 0 = (normalizedModel p tau mu).PStar := by
      simpa [realValues, interpretedModel, List.getD] using
        congrArg RealNormalizedRoots.PStar (normalized_model p tau mu)
    rw [he] at hb
    exact hb
  · have hb := contains_at hrel 74 (by simp [realValues])
    have he : (realValues p tau mu).getD 74 0 = (normalizedModel p tau mu).h := by
      simpa [realValues, interpretedModel, List.getD] using
        congrArg RealNormalizedRoots.h (normalized_model p tau mu)
    rw [he] at hb
    exact hb
  · have hb := contains_at hrel 1 (by simp [realValues])
    have he : (realValues p tau mu).getD 1 0 = (normalizedModel p tau mu).tau := by
      simpa [realValues, interpretedModel, List.getD] using
        congrArg RealNormalizedRoots.tau (normalized_model p tau mu)
    rw [he] at hb
    exact hb
  · have hb := contains_at hrel 2 (by simp [realValues])
    have he : (realValues p tau mu).getD 2 0 = (normalizedModel p tau mu).lam := by
      simpa [realValues, interpretedModel, List.getD] using
        congrArg RealNormalizedRoots.lam (normalized_model p tau mu)
    rw [he] at hb
    exact hb
  · have hb := contains_at hrel 102 (by simp [realValues])
    have he : (realValues p tau mu).getD 102 0 = (normalizedModel p tau mu).A := by
      simpa [realValues, interpretedModel, List.getD] using
        congrArg RealNormalizedRoots.A (normalized_model p tau mu)
    rw [he] at hb
    exact hb
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.NormalizedModelFrame
