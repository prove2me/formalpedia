-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Cl.LeafDesc_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:02:12.910084+00:00
-- url     : https://prove2.me/submissions/48ceb0fb-68c4-47c6-b8e0-1eb3a02417cd

import Definitions.hex_a6.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_LeafClCut
import Definitions.hex_93.hex_88.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDescPf
import Theorems.hex_83.hex_4a.Thm_LateralTheory_CohomologicalPurity_Cl_LeafPcVan_pf
import Theorems.hex_d0.hex_6b.Thm_LateralTheory_CohomologicalPurity_Cl_LeafPcSep_pf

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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Cl
namespace LateralTheory.CohomologicalPurity.Cl
theorem _root_.solution (hD : LeafDict) (hF : LeafFlq) (hS : LeafDescOSep) (hG : LeafDescOGlue) (hPG : LeafPcGlue) :
    LeafDesc := by
  intro q X U m i hL
  have hO := LeafPcVan_pf q U m i hL
  exact ⟨LeafPcSep_pf q U m i (hS hD hF q U m i hO), hPG q U m i (hG hD hF q U m i hO)⟩
end LateralTheory.CohomologicalPurity.Cl
