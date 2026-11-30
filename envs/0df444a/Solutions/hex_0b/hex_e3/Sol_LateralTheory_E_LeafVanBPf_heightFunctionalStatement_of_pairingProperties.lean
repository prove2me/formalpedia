-- Prove2me | solution 1 for LateralTheory.E.LeafVanBPf.heightFunctionalStatement_of_pairingProperties
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:53:15.856971+00:00
-- url     : https://prove2.me/submissions/a93fdbc3-abf8-4a8c-9d3b-e99697b94df8

import Definitions.hex_6b.hex_42.Def_Development_EtaleCohomology_EtaleSheaves_LeafDegCut
import Definitions.hex_29.hex_17.Def_Development_EtaleCohomology_EtaleSheaves_LeafVanBPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafVanBPf
open LateralTheory.E.E4 LateralTheory.E.LeafGhostCut LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafDegCut
namespace LateralTheory.E.LeafVanBPf
theorem _root_.solution (hy : Hyps) : B2 := hy.2.2.2.2.2.2.2.2.2.2.2.1
end LateralTheory.E.LeafVanBPf
