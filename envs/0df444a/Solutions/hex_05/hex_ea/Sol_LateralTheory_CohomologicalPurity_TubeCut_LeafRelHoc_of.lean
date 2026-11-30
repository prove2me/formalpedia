-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.TubeCut.LeafRelHoc_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:51:52.504253+00:00
-- url     : https://prove2.me/submissions/1b90e347-5e76-4e1c-b775-07f781c87b48

import Definitions.hex_a9.hex_41.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut
import Definitions.hex_84.hex_8f.Def_Development_EtaleCohomology_CohomologicalPurity_LeafRelHocPfX
import Theorems.hex_45.hex_f2.Thm_LateralTheory_CohomologicalPurity_TubeCut_eqv_of_arrowIso
import Theorems.hex_b8.hex_cb.Thm_LateralTheory_CohomologicalPurity_TubeCut_eqv_sum_RRelH

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut
namespace LateralTheory.CohomologicalPurity.TubeCut
theorem _root_.solution (hL : LeafLevel) (hS : LeafSum) (hB : LeafRelLev) : LeafRelHoc := by
  intro hA3 R _ F J _ D' D α Y G g c' c hc' hc h h' hE
  apply hA3
  intro n
  obtain ⟨A, ι, E', E, k', k, f, φ, h1, h2, h3, h4, ⟨e⟩⟩ := hB hL J D' D α Y G g c' c hc' hc h h' n
  refine eqv_of_arrowIso R F e ?_
  exact eqv_sum_RRelH hS R F k' k h1 h2 f φ h3 fun a => eqv_of_arrowIso R F (h4 a).some (hE (ι a))
end LateralTheory.CohomologicalPurity.TubeCut
