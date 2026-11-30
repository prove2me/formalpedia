-- Prove2me | solution 1 for LateralTheory.E.LeafConsPfC.LeafCons_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T21:57:16.920455+00:00
-- url     : https://prove2.me/submissions/c1afab1e-d4df-4da4-b51e-2945a703d19d

import Definitions.hex_57.hex_29.Def_Development_EtaleCohomology_EtaleSheaves_LeafConsPfB
import Definitions.hex_28.hex_2b.Def_Development_EtaleCohomology_EtaleSheaves_LeafConsPfC
import Theorems.hex_5d.hex_58.Thm_LateralTheory_E_LeafConsPfB_LeafGlob_pf
import Theorems.hex_28.hex_d7.Thm_LateralTheory_E_LeafConsPf_LeafCons_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.E LateralTheory.E.LeafConsPfC
namespace LateralTheory.E.LeafConsPfC
theorem _root_.solution (hL : LateralTheory.E.LeafConsPf.LeafLoc) : LateralTheory.E.EtaleTopologySheaves.LeafCons :=
  LateralTheory.E.LeafConsPf.LeafCons_of hL LateralTheory.E.LeafConsPfB.LeafGlob_pf
end LateralTheory.E.LeafConsPfC
