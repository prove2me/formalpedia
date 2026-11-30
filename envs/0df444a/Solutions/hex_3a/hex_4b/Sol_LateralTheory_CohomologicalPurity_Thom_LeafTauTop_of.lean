-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Thom.LeafTauTop_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:55:34.755195+00:00
-- url     : https://prove2.me/submissions/d3da4c33-6d60-4547-a6a5-9f9b8f83bc64

import Definitions.hex_c7.hex_d5.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTauPf
import Definitions.hex_eb.hex_74.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTauTopPf
import Theorems.hex_f3.hex_58.Thm_LateralTheory_CohomologicalPurity_Thom_tauTop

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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom
namespace LateralTheory.CohomologicalPurity.Thom
theorem _root_.solution : LeafTauTop := tauTop
end LateralTheory.CohomologicalPurity.Thom
