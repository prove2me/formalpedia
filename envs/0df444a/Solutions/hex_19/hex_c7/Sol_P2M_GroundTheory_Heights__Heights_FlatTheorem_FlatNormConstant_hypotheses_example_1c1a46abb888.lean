-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlatTheorem_FlatNormConstant_hypotheses_example_1c1a46abb888
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T09:58:57.913899+00:00
-- url     : https://prove2.me/submissions/d09c37d9-b6c0-4828-926c-2236ca5e6551

import Mathlib
import Definitions.hex_34.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_FlatDegree_Statements
import Theorems.hex_73.hex_12.Thm_P2M_GroundTheory_Heights__Heights_FlatTheorem_exH_isHermitian_20909c37a714

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlatTheorem
open Matrix NumberField
namespace GroundTheory.Heights₂.Heights.FlatTheorem
namespace FlatNormConstant
theorem _root_.solution :
    exH.IsHermitian ∧ ∀ k, (![exW] : Fin 1 → Fin (1 + 1) → ℂ) k ∈ exPoint.minus := by
  refine ⟨exH_isHermitian, fun k ↦ ?_⟩
  fin_cases k
  exact Submodule.mem_span_singleton_self exW
end FlatNormConstant
end GroundTheory.Heights₂.Heights.FlatTheorem
