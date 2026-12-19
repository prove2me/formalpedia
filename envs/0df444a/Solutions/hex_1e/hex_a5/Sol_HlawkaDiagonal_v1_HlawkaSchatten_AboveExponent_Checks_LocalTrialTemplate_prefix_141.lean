-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate.prefix_141
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-15T12:21:38.201127+00:00
-- url     : https://prove2.me/submissions/9fb34985-3c41-4d3c-920d-4d4d66a4f062

import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_9f.hex_bb.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ArithmeticGraph
import Definitions.hex_6f.hex_e7.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_LocalTrialTemplate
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
import Theorems.hex_ba.hex_cf.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_LocalTrialTemplate_prefix_121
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
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SourceTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SourceTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
end HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_122 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 122) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P), (v62 B P), (v63 B P), (v64 B P), (v65 B P), (v66 B P), (v67 B P), (v68 B P), (v69 B P), (v70 B P), (v71 B P), (v72 B P), (v73 B P), (v74 B P), (v75 B P), (v76 B P), (v77 B P), (v78 B P), (v79 B P), (v80 B P), (v81 B P), (v82 B P), (v83 B P), (v84 B P), (v85 B P), (v86 B P), (v87 B P), (v88 B P), (v89 B P), (v90 B P), (v91 B P), (v92 B P), (v93 B P), (v94 B P), (v95 B P), (v96 B P), (v97 B P), (v98 B P), (v99 B P), (v100 B P), (v101 B P), (v102 B P), (v103 B P), (v104 B P), (v105 B P), (v106 B P), (v107 B P), (v108 B P), (v109 B P), (v110 B P), (v111 B P), (v112 B P), (v113 B P), (v114 B P), (v115 B P), (v116 B P), (v117 B P), (v118 B P), (v119 B P), (v120 B P), (v121 B P)] := by
  have hs : (skeleton B P).take 122 = (skeleton B P).take 121 ++
      [(skeleton B P).getD 121 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_121 B P]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_123 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 123) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P), (v62 B P), (v63 B P), (v64 B P), (v65 B P), (v66 B P), (v67 B P), (v68 B P), (v69 B P), (v70 B P), (v71 B P), (v72 B P), (v73 B P), (v74 B P), (v75 B P), (v76 B P), (v77 B P), (v78 B P), (v79 B P), (v80 B P), (v81 B P), (v82 B P), (v83 B P), (v84 B P), (v85 B P), (v86 B P), (v87 B P), (v88 B P), (v89 B P), (v90 B P), (v91 B P), (v92 B P), (v93 B P), (v94 B P), (v95 B P), (v96 B P), (v97 B P), (v98 B P), (v99 B P), (v100 B P), (v101 B P), (v102 B P), (v103 B P), (v104 B P), (v105 B P), (v106 B P), (v107 B P), (v108 B P), (v109 B P), (v110 B P), (v111 B P), (v112 B P), (v113 B P), (v114 B P), (v115 B P), (v116 B P), (v117 B P), (v118 B P), (v119 B P), (v120 B P), (v121 B P), (v122 B P)] := by
  have hs : (skeleton B P).take 123 = (skeleton B P).take 122 ++
      [(skeleton B P).getD 122 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_122 B P]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_124 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 124) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P), (v62 B P), (v63 B P), (v64 B P), (v65 B P), (v66 B P), (v67 B P), (v68 B P), (v69 B P), (v70 B P), (v71 B P), (v72 B P), (v73 B P), (v74 B P), (v75 B P), (v76 B P), (v77 B P), (v78 B P), (v79 B P), (v80 B P), (v81 B P), (v82 B P), (v83 B P), (v84 B P), (v85 B P), (v86 B P), (v87 B P), (v88 B P), (v89 B P), (v90 B P), (v91 B P), (v92 B P), (v93 B P), (v94 B P), (v95 B P), (v96 B P), (v97 B P), (v98 B P), (v99 B P), (v100 B P), (v101 B P), (v102 B P), (v103 B P), (v104 B P), (v105 B P), (v106 B P), (v107 B P), (v108 B P), (v109 B P), (v110 B P), (v111 B P), (v112 B P), (v113 B P), (v114 B P), (v115 B P), (v116 B P), (v117 B P), (v118 B P), (v119 B P), (v120 B P), (v121 B P), (v122 B P), (v123 B P)] := by
  have hs : (skeleton B P).take 124 = (skeleton B P).take 123 ++
      [(skeleton B P).getD 123 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_123 B P]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_125 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 125) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P), (v62 B P), (v63 B P), (v64 B P), (v65 B P), (v66 B P), (v67 B P), (v68 B P), (v69 B P), (v70 B P), (v71 B P), (v72 B P), (v73 B P), (v74 B P), (v75 B P), (v76 B P), (v77 B P), (v78 B P), (v79 B P), (v80 B P), (v81 B P), (v82 B P), (v83 B P), (v84 B P), (v85 B P), (v86 B P), (v87 B P), (v88 B P), (v89 B P), (v90 B P), (v91 B P), (v92 B P), (v93 B P), (v94 B P), (v95 B P), (v96 B P), (v97 B P), (v98 B P), (v99 B P), (v100 B P), (v101 B P), (v102 B P), (v103 B P), (v104 B P), (v105 B P), (v106 B P), (v107 B P), (v108 B P), (v109 B P), (v110 B P), (v111 B P), (v112 B P), (v113 B P), (v114 B P), (v115 B P), (v116 B P), (v117 B P), (v118 B P), (v119 B P), (v120 B P), (v121 B P), (v122 B P), (v123 B P), (v124 B P)] := by
  have hs : (skeleton B P).take 125 = (skeleton B P).take 124 ++
      [(skeleton B P).getD 124 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_124 B P]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_126 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 126) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P), (v62 B P), (v63 B P), (v64 B P), (v65 B P), (v66 B P), (v67 B P), (v68 B P), (v69 B P), (v70 B P), (v71 B P), (v72 B P), (v73 B P), (v74 B P), (v75 B P), (v76 B P), (v77 B P), (v78 B P), (v79 B P), (v80 B P), (v81 B P), (v82 B P), (v83 B P), (v84 B P), (v85 B P), (v86 B P), (v87 B P), (v88 B P), (v89 B P), (v90 B P), (v91 B P), (v92 B P), (v93 B P), (v94 B P), (v95 B P), (v96 B P), (v97 B P), (v98 B P), (v99 B P), (v100 B P), (v101 B P), (v102 B P), (v103 B P), (v104 B P), (v105 B P), (v106 B P), (v107 B P), (v108 B P), (v109 B P), (v110 B P), (v111 B P), (v112 B P), (v113 B P), (v114 B P), (v115 B P), (v116 B P), (v117 B P), (v118 B P), (v119 B P), (v120 B P), (v121 B P), (v122 B P), (v123 B P), (v124 B P), (v125 B P)] := by
  have hs : (skeleton B P).take 126 = (skeleton B P).take 125 ++
      [(skeleton B P).getD 125 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_125 B P]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_127 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 127) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P), (v62 B P), (v63 B P), (v64 B P), (v65 B P), (v66 B P), (v67 B P), (v68 B P), (v69 B P), (v70 B P), (v71 B P), (v72 B P), (v73 B P), (v74 B P), (v75 B P), (v76 B P), (v77 B P), (v78 B P), (v79 B P), (v80 B P), (v81 B P), (v82 B P), (v83 B P), (v84 B P), (v85 B P), (v86 B P), (v87 B P), (v88 B P), (v89 B P), (v90 B P), (v91 B P), (v92 B P), (v93 B P), (v94 B P), (v95 B P), (v96 B P), (v97 B P), (v98 B P), (v99 B P), (v100 B P), (v101 B P), (v102 B P), (v103 B P), (v104 B P), (v105 B P), (v106 B P), (v107 B P), (v108 B P), (v109 B P), (v110 B P), (v111 B P), (v112 B P), (v113 B P), (v114 B P), (v115 B P), (v116 B P), (v117 B P), (v118 B P), (v119 B P), (v120 B P), (v121 B P), (v122 B P), (v123 B P), (v124 B P), (v125 B P), (v126 B P)] := by
  have hs : (skeleton B P).take 127 = (skeleton B P).take 126 ++
      [(skeleton B P).getD 126 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_126 B P]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_128 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 128) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P), (v62 B P), (v63 B P), (v64 B P), (v65 B P), (v66 B P), (v67 B P), (v68 B P), (v69 B P), (v70 B P), (v71 B P), (v72 B P), (v73 B P), (v74 B P), (v75 B P), (v76 B P), (v77 B P), (v78 B P), (v79 B P), (v80 B P), (v81 B P), (v82 B P), (v83 B P), (v84 B P), (v85 B P), (v86 B P), (v87 B P), (v88 B P), (v89 B P), (v90 B P), (v91 B P), (v92 B P), (v93 B P), (v94 B P), (v95 B P), (v96 B P), (v97 B P), (v98 B P), (v99 B P), (v100 B P), (v101 B P), (v102 B P), (v103 B P), (v104 B P), (v105 B P), (v106 B P), (v107 B P), (v108 B P), (v109 B P), (v110 B P), (v111 B P), (v112 B P), (v113 B P), (v114 B P), (v115 B P), (v116 B P), (v117 B P), (v118 B P), (v119 B P), (v120 B P), (v121 B P), (v122 B P), (v123 B P), (v124 B P), (v125 B P), (v126 B P), (v127 B P)] := by
  have hs : (skeleton B P).take 128 = (skeleton B P).take 127 ++
      [(skeleton B P).getD 127 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_127 B P]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_129 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 129) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P), (v62 B P), (v63 B P), (v64 B P), (v65 B P), (v66 B P), (v67 B P), (v68 B P), (v69 B P), (v70 B P), (v71 B P), (v72 B P), (v73 B P), (v74 B P), (v75 B P), (v76 B P), (v77 B P), (v78 B P), (v79 B P), (v80 B P), (v81 B P), (v82 B P), (v83 B P), (v84 B P), (v85 B P), (v86 B P), (v87 B P), (v88 B P), (v89 B P), (v90 B P), (v91 B P), (v92 B P), (v93 B P), (v94 B P), (v95 B P), (v96 B P), (v97 B P), (v98 B P), (v99 B P), (v100 B P), (v101 B P), (v102 B P), (v103 B P), (v104 B P), (v105 B P), (v106 B P), (v107 B P), (v108 B P), (v109 B P), (v110 B P), (v111 B P), (v112 B P), (v113 B P), (v114 B P), (v115 B P), (v116 B P), (v117 B P), (v118 B P), (v119 B P), (v120 B P), (v121 B P), (v122 B P), (v123 B P), (v124 B P), (v125 B P), (v126 B P), (v127 B P), (v128 B P)] := by
  have hs : (skeleton B P).take 129 = (skeleton B P).take 128 ++
      [(skeleton B P).getD 128 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_128 B P]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_130 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 130) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P), (v62 B P), (v63 B P), (v64 B P), (v65 B P), (v66 B P), (v67 B P), (v68 B P), (v69 B P), (v70 B P), (v71 B P), (v72 B P), (v73 B P), (v74 B P), (v75 B P), (v76 B P), (v77 B P), (v78 B P), (v79 B P), (v80 B P), (v81 B P), (v82 B P), (v83 B P), (v84 B P), (v85 B P), (v86 B P), (v87 B P), (v88 B P), (v89 B P), (v90 B P), (v91 B P), (v92 B P), (v93 B P), (v94 B P), (v95 B P), (v96 B P), (v97 B P), (v98 B P), (v99 B P), (v100 B P), (v101 B P), (v102 B P), (v103 B P), (v104 B P), (v105 B P), (v106 B P), (v107 B P), (v108 B P), (v109 B P), (v110 B P), (v111 B P), (v112 B P), (v113 B P), (v114 B P), (v115 B P), (v116 B P), (v117 B P), (v118 B P), (v119 B P), (v120 B P), (v121 B P), (v122 B P), (v123 B P), (v124 B P), (v125 B P), (v126 B P), (v127 B P), (v128 B P), (v129 B P)] := by
  have hs : (skeleton B P).take 130 = (skeleton B P).take 129 ++
      [(skeleton B P).getD 129 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_129 B P]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_131 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 131) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P), (v62 B P), (v63 B P), (v64 B P), (v65 B P), (v66 B P), (v67 B P), (v68 B P), (v69 B P), (v70 B P), (v71 B P), (v72 B P), (v73 B P), (v74 B P), (v75 B P), (v76 B P), (v77 B P), (v78 B P), (v79 B P), (v80 B P), (v81 B P), (v82 B P), (v83 B P), (v84 B P), (v85 B P), (v86 B P), (v87 B P), (v88 B P), (v89 B P), (v90 B P), (v91 B P), (v92 B P), (v93 B P), (v94 B P), (v95 B P), (v96 B P), (v97 B P), (v98 B P), (v99 B P), (v100 B P), (v101 B P), (v102 B P), (v103 B P), (v104 B P), (v105 B P), (v106 B P), (v107 B P), (v108 B P), (v109 B P), (v110 B P), (v111 B P), (v112 B P), (v113 B P), (v114 B P), (v115 B P), (v116 B P), (v117 B P), (v118 B P), (v119 B P), (v120 B P), (v121 B P), (v122 B P), (v123 B P), (v124 B P), (v125 B P), (v126 B P), (v127 B P), (v128 B P), (v129 B P), (v130 B P)] := by
  have hs : (skeleton B P).take 131 = (skeleton B P).take 130 ++
      [(skeleton B P).getD 130 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_130 B P]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_132 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 132) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P), (v62 B P), (v63 B P), (v64 B P), (v65 B P), (v66 B P), (v67 B P), (v68 B P), (v69 B P), (v70 B P), (v71 B P), (v72 B P), (v73 B P), (v74 B P), (v75 B P), (v76 B P), (v77 B P), (v78 B P), (v79 B P), (v80 B P), (v81 B P), (v82 B P), (v83 B P), (v84 B P), (v85 B P), (v86 B P), (v87 B P), (v88 B P), (v89 B P), (v90 B P), (v91 B P), (v92 B P), (v93 B P), (v94 B P), (v95 B P), (v96 B P), (v97 B P), (v98 B P), (v99 B P), (v100 B P), (v101 B P), (v102 B P), (v103 B P), (v104 B P), (v105 B P), (v106 B P), (v107 B P), (v108 B P), (v109 B P), (v110 B P), (v111 B P), (v112 B P), (v113 B P), (v114 B P), (v115 B P), (v116 B P), (v117 B P), (v118 B P), (v119 B P), (v120 B P), (v121 B P), (v122 B P), (v123 B P), (v124 B P), (v125 B P), (v126 B P), (v127 B P), (v128 B P), (v129 B P), (v130 B P), (v131 B P)] := by
  have hs : (skeleton B P).take 132 = (skeleton B P).take 131 ++
      [(skeleton B P).getD 131 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_131 B P]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_133 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 133) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P), (v62 B P), (v63 B P), (v64 B P), (v65 B P), (v66 B P), (v67 B P), (v68 B P), (v69 B P), (v70 B P), (v71 B P), (v72 B P), (v73 B P), (v74 B P), (v75 B P), (v76 B P), (v77 B P), (v78 B P), (v79 B P), (v80 B P), (v81 B P), (v82 B P), (v83 B P), (v84 B P), (v85 B P), (v86 B P), (v87 B P), (v88 B P), (v89 B P), (v90 B P), (v91 B P), (v92 B P), (v93 B P), (v94 B P), (v95 B P), (v96 B P), (v97 B P), (v98 B P), (v99 B P), (v100 B P), (v101 B P), (v102 B P), (v103 B P), (v104 B P), (v105 B P), (v106 B P), (v107 B P), (v108 B P), (v109 B P), (v110 B P), (v111 B P), (v112 B P), (v113 B P), (v114 B P), (v115 B P), (v116 B P), (v117 B P), (v118 B P), (v119 B P), (v120 B P), (v121 B P), (v122 B P), (v123 B P), (v124 B P), (v125 B P), (v126 B P), (v127 B P), (v128 B P), (v129 B P), (v130 B P), (v131 B P), (v132 B P)] := by
  have hs : (skeleton B P).take 133 = (skeleton B P).take 132 ++
      [(skeleton B P).getD 132 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_132 B P]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_134 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 134) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P), (v62 B P), (v63 B P), (v64 B P), (v65 B P), (v66 B P), (v67 B P), (v68 B P), (v69 B P), (v70 B P), (v71 B P), (v72 B P), (v73 B P), (v74 B P), (v75 B P), (v76 B P), (v77 B P), (v78 B P), (v79 B P), (v80 B P), (v81 B P), (v82 B P), (v83 B P), (v84 B P), (v85 B P), (v86 B P), (v87 B P), (v88 B P), (v89 B P), (v90 B P), (v91 B P), (v92 B P), (v93 B P), (v94 B P), (v95 B P), (v96 B P), (v97 B P), (v98 B P), (v99 B P), (v100 B P), (v101 B P), (v102 B P), (v103 B P), (v104 B P), (v105 B P), (v106 B P), (v107 B P), (v108 B P), (v109 B P), (v110 B P), (v111 B P), (v112 B P), (v113 B P), (v114 B P), (v115 B P), (v116 B P), (v117 B P), (v118 B P), (v119 B P), (v120 B P), (v121 B P), (v122 B P), (v123 B P), (v124 B P), (v125 B P), (v126 B P), (v127 B P), (v128 B P), (v129 B P), (v130 B P), (v131 B P), (v132 B P), (v133 B P)] := by
  have hs : (skeleton B P).take 134 = (skeleton B P).take 133 ++
      [(skeleton B P).getD 133 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_133 B P]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_135 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 135) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P), (v62 B P), (v63 B P), (v64 B P), (v65 B P), (v66 B P), (v67 B P), (v68 B P), (v69 B P), (v70 B P), (v71 B P), (v72 B P), (v73 B P), (v74 B P), (v75 B P), (v76 B P), (v77 B P), (v78 B P), (v79 B P), (v80 B P), (v81 B P), (v82 B P), (v83 B P), (v84 B P), (v85 B P), (v86 B P), (v87 B P), (v88 B P), (v89 B P), (v90 B P), (v91 B P), (v92 B P), (v93 B P), (v94 B P), (v95 B P), (v96 B P), (v97 B P), (v98 B P), (v99 B P), (v100 B P), (v101 B P), (v102 B P), (v103 B P), (v104 B P), (v105 B P), (v106 B P), (v107 B P), (v108 B P), (v109 B P), (v110 B P), (v111 B P), (v112 B P), (v113 B P), (v114 B P), (v115 B P), (v116 B P), (v117 B P), (v118 B P), (v119 B P), (v120 B P), (v121 B P), (v122 B P), (v123 B P), (v124 B P), (v125 B P), (v126 B P), (v127 B P), (v128 B P), (v129 B P), (v130 B P), (v131 B P), (v132 B P), (v133 B P), (v134 B P)] := by
  have hs : (skeleton B P).take 135 = (skeleton B P).take 134 ++
      [(skeleton B P).getD 134 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_134 B P]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_136 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 136) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P), (v62 B P), (v63 B P), (v64 B P), (v65 B P), (v66 B P), (v67 B P), (v68 B P), (v69 B P), (v70 B P), (v71 B P), (v72 B P), (v73 B P), (v74 B P), (v75 B P), (v76 B P), (v77 B P), (v78 B P), (v79 B P), (v80 B P), (v81 B P), (v82 B P), (v83 B P), (v84 B P), (v85 B P), (v86 B P), (v87 B P), (v88 B P), (v89 B P), (v90 B P), (v91 B P), (v92 B P), (v93 B P), (v94 B P), (v95 B P), (v96 B P), (v97 B P), (v98 B P), (v99 B P), (v100 B P), (v101 B P), (v102 B P), (v103 B P), (v104 B P), (v105 B P), (v106 B P), (v107 B P), (v108 B P), (v109 B P), (v110 B P), (v111 B P), (v112 B P), (v113 B P), (v114 B P), (v115 B P), (v116 B P), (v117 B P), (v118 B P), (v119 B P), (v120 B P), (v121 B P), (v122 B P), (v123 B P), (v124 B P), (v125 B P), (v126 B P), (v127 B P), (v128 B P), (v129 B P), (v130 B P), (v131 B P), (v132 B P), (v133 B P), (v134 B P), (v135 B P)] := by
  have hs : (skeleton B P).take 136 = (skeleton B P).take 135 ++
      [(skeleton B P).getD 135 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_135 B P]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_137 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 137) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P), (v62 B P), (v63 B P), (v64 B P), (v65 B P), (v66 B P), (v67 B P), (v68 B P), (v69 B P), (v70 B P), (v71 B P), (v72 B P), (v73 B P), (v74 B P), (v75 B P), (v76 B P), (v77 B P), (v78 B P), (v79 B P), (v80 B P), (v81 B P), (v82 B P), (v83 B P), (v84 B P), (v85 B P), (v86 B P), (v87 B P), (v88 B P), (v89 B P), (v90 B P), (v91 B P), (v92 B P), (v93 B P), (v94 B P), (v95 B P), (v96 B P), (v97 B P), (v98 B P), (v99 B P), (v100 B P), (v101 B P), (v102 B P), (v103 B P), (v104 B P), (v105 B P), (v106 B P), (v107 B P), (v108 B P), (v109 B P), (v110 B P), (v111 B P), (v112 B P), (v113 B P), (v114 B P), (v115 B P), (v116 B P), (v117 B P), (v118 B P), (v119 B P), (v120 B P), (v121 B P), (v122 B P), (v123 B P), (v124 B P), (v125 B P), (v126 B P), (v127 B P), (v128 B P), (v129 B P), (v130 B P), (v131 B P), (v132 B P), (v133 B P), (v134 B P), (v135 B P), (v136 B P)] := by
  have hs : (skeleton B P).take 137 = (skeleton B P).take 136 ++
      [(skeleton B P).getD 136 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_136 B P]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_138 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 138) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P), (v62 B P), (v63 B P), (v64 B P), (v65 B P), (v66 B P), (v67 B P), (v68 B P), (v69 B P), (v70 B P), (v71 B P), (v72 B P), (v73 B P), (v74 B P), (v75 B P), (v76 B P), (v77 B P), (v78 B P), (v79 B P), (v80 B P), (v81 B P), (v82 B P), (v83 B P), (v84 B P), (v85 B P), (v86 B P), (v87 B P), (v88 B P), (v89 B P), (v90 B P), (v91 B P), (v92 B P), (v93 B P), (v94 B P), (v95 B P), (v96 B P), (v97 B P), (v98 B P), (v99 B P), (v100 B P), (v101 B P), (v102 B P), (v103 B P), (v104 B P), (v105 B P), (v106 B P), (v107 B P), (v108 B P), (v109 B P), (v110 B P), (v111 B P), (v112 B P), (v113 B P), (v114 B P), (v115 B P), (v116 B P), (v117 B P), (v118 B P), (v119 B P), (v120 B P), (v121 B P), (v122 B P), (v123 B P), (v124 B P), (v125 B P), (v126 B P), (v127 B P), (v128 B P), (v129 B P), (v130 B P), (v131 B P), (v132 B P), (v133 B P), (v134 B P), (v135 B P), (v136 B P), (v137 B P)] := by
  have hs : (skeleton B P).take 138 = (skeleton B P).take 137 ++
      [(skeleton B P).getD 137 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_137 B P]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_139 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 139) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P), (v62 B P), (v63 B P), (v64 B P), (v65 B P), (v66 B P), (v67 B P), (v68 B P), (v69 B P), (v70 B P), (v71 B P), (v72 B P), (v73 B P), (v74 B P), (v75 B P), (v76 B P), (v77 B P), (v78 B P), (v79 B P), (v80 B P), (v81 B P), (v82 B P), (v83 B P), (v84 B P), (v85 B P), (v86 B P), (v87 B P), (v88 B P), (v89 B P), (v90 B P), (v91 B P), (v92 B P), (v93 B P), (v94 B P), (v95 B P), (v96 B P), (v97 B P), (v98 B P), (v99 B P), (v100 B P), (v101 B P), (v102 B P), (v103 B P), (v104 B P), (v105 B P), (v106 B P), (v107 B P), (v108 B P), (v109 B P), (v110 B P), (v111 B P), (v112 B P), (v113 B P), (v114 B P), (v115 B P), (v116 B P), (v117 B P), (v118 B P), (v119 B P), (v120 B P), (v121 B P), (v122 B P), (v123 B P), (v124 B P), (v125 B P), (v126 B P), (v127 B P), (v128 B P), (v129 B P), (v130 B P), (v131 B P), (v132 B P), (v133 B P), (v134 B P), (v135 B P), (v136 B P), (v137 B P), (v138 B P)] := by
  have hs : (skeleton B P).take 139 = (skeleton B P).take 138 ++
      [(skeleton B P).getD 138 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_138 B P]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix_140 (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 140) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P), (v62 B P), (v63 B P), (v64 B P), (v65 B P), (v66 B P), (v67 B P), (v68 B P), (v69 B P), (v70 B P), (v71 B P), (v72 B P), (v73 B P), (v74 B P), (v75 B P), (v76 B P), (v77 B P), (v78 B P), (v79 B P), (v80 B P), (v81 B P), (v82 B P), (v83 B P), (v84 B P), (v85 B P), (v86 B P), (v87 B P), (v88 B P), (v89 B P), (v90 B P), (v91 B P), (v92 B P), (v93 B P), (v94 B P), (v95 B P), (v96 B P), (v97 B P), (v98 B P), (v99 B P), (v100 B P), (v101 B P), (v102 B P), (v103 B P), (v104 B P), (v105 B P), (v106 B P), (v107 B P), (v108 B P), (v109 B P), (v110 B P), (v111 B P), (v112 B P), (v113 B P), (v114 B P), (v115 B P), (v116 B P), (v117 B P), (v118 B P), (v119 B P), (v120 B P), (v121 B P), (v122 B P), (v123 B P), (v124 B P), (v125 B P), (v126 B P), (v127 B P), (v128 B P), (v129 B P), (v130 B P), (v131 B P), (v132 B P), (v133 B P), (v134 B P), (v135 B P), (v136 B P), (v137 B P), (v138 B P), (v139 B P)] := by
  have hs : (skeleton B P).take 140 = (skeleton B P).take 139 ++
      [(skeleton B P).getD 139 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_139 B P]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate


namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem _root_.solution (B : Fin 257 → RatBounds) (P : Parameters) :
    evalGraph [] ((skeleton B P).take 141) = some [(v0 B P), (v1 B P), (v2 B P), (v3 B P), (v4 B P), (v5 B P), (v6 B P), (v7 B P), (v8 B P), (v9 B P), (v10 B P), (v11 B P), (v12 B P), (v13 B P), (v14 B P), (v15 B P), (v16 B P), (v17 B P), (v18 B P), (v19 B P), (v20 B P), (v21 B P), (v22 B P), (v23 B P), (v24 B P), (v25 B P), (v26 B P), (v27 B P), (v28 B P), (v29 B P), (v30 B P), (v31 B P), (v32 B P), (v33 B P), (v34 B P), (v35 B P), (v36 B P), (v37 B P), (v38 B P), (v39 B P), (v40 B P), (v41 B P), (v42 B P), (v43 B P), (v44 B P), (v45 B P), (v46 B P), (v47 B P), (v48 B P), (v49 B P), (v50 B P), (v51 B P), (v52 B P), (v53 B P), (v54 B P), (v55 B P), (v56 B P), (v57 B P), (v58 B P), (v59 B P), (v60 B P), (v61 B P), (v62 B P), (v63 B P), (v64 B P), (v65 B P), (v66 B P), (v67 B P), (v68 B P), (v69 B P), (v70 B P), (v71 B P), (v72 B P), (v73 B P), (v74 B P), (v75 B P), (v76 B P), (v77 B P), (v78 B P), (v79 B P), (v80 B P), (v81 B P), (v82 B P), (v83 B P), (v84 B P), (v85 B P), (v86 B P), (v87 B P), (v88 B P), (v89 B P), (v90 B P), (v91 B P), (v92 B P), (v93 B P), (v94 B P), (v95 B P), (v96 B P), (v97 B P), (v98 B P), (v99 B P), (v100 B P), (v101 B P), (v102 B P), (v103 B P), (v104 B P), (v105 B P), (v106 B P), (v107 B P), (v108 B P), (v109 B P), (v110 B P), (v111 B P), (v112 B P), (v113 B P), (v114 B P), (v115 B P), (v116 B P), (v117 B P), (v118 B P), (v119 B P), (v120 B P), (v121 B P), (v122 B P), (v123 B P), (v124 B P), (v125 B P), (v126 B P), (v127 B P), (v128 B P), (v129 B P), (v130 B P), (v131 B P), (v132 B P), (v133 B P), (v134 B P), (v135 B P), (v136 B P), (v137 B P), (v138 B P), (v139 B P), (v140 B P)] := by
  have hs : (skeleton B P).take 141 = (skeleton B P).take 140 ++
      [(skeleton B P).getD 140 ⟨.rational 0, ⟨0,0⟩⟩] := by rfl
  rw [hs, source_evalGraph_append, prefix_140 B P]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
