-- Prove2me | solution 1 for LateralTheory.E.LeafInj0WPf.leafRelNat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:02:37.853054+00:00
-- url     : https://prove2.me/submissions/55fbabc4-c913-4908-a12c-59b49236e389

import Definitions.hex_7c.hex_81.Def_Development_EtaleCohomology_EtaleSheaves_LeafInj0Of
import Definitions.hex_9a.hex_50.Def_Development_EtaleCohomology_EtaleSheaves_EtaleStandingHypothesesImplyRestrictionAxiom
import Theorems.hex_c3.hex_41.Thm_LateralTheory_E_LeafInj0WPf_fgtNat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.LeafInj0WPf
open LateralTheory.E.E4 LateralTheory.E.LeafGhostCut LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafDegCut LateralTheory.E.LeafInj0Pf
namespace LateralTheory.E.LeafInj0WPf
theorem _root_.solution : LeafRelNat := fgtNat
end LateralTheory.E.LeafInj0WPf
