-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.OffContLoc_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:01:01.067364+00:00
-- url     : https://prove2.me/submissions/f6856100-8146-4043-af36-42b0311d624f

import Definitions.hex_fa.hex_7d.Def_Development_EtaleCohomology_CohomologicalPurity_EtalePurityContinuityOffClosedOfLocalAndChase
import Definitions.hex_c8.hex_b3.Def_Development_EtaleCohomology_CohomologicalPurity_OffContLocKnxPf
import Theorems.hex_1d.hex_34.Thm_LateralTheory_CohomologicalPurity_span_range_mul_span_singleton

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity
namespace LateralTheory.CohomologicalPurity
theorem _root_.solution : OffContLoc := by
  intro _ r hN q A B _ _ φ x f hq J _ _ D s t hc he n i
  rw [span_range_mul_span_singleton]
  exact hN q φ (fun k => x k * f) hq J D s t hc he n i
end LateralTheory.CohomologicalPurity
