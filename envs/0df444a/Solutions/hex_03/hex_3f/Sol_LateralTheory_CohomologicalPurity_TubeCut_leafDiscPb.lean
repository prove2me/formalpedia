-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.TubeCut.leafDiscPb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:39:26.924841+00:00
-- url     : https://prove2.me/submissions/b287ebed-32c9-4d7d-976c-4a70a7fa3972

import Definitions.hex_a9.hex_41.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut
import Definitions.hex_d4.hex_84.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFstHocPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut
namespace LateralTheory.CohomologicalPurity.TubeCut
theorem _root_.solution : LeafDiscPb := fun f g => ⟨PreservesPullback.iso disc f g, PreservesPullback.iso_hom_fst _ _ _⟩
end LateralTheory.CohomologicalPurity.TubeCut
