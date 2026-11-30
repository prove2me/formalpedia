-- Prove2me | solution 1 for LateralTheory.E.LeafSqPf.square_of_pushout_and_free_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:47:02.473707+00:00
-- url     : https://prove2.me/submissions/7fdb11eb-cbd1-4739-b2e9-c7a196b61262

import Definitions.hex_0a.hex_a6.Def_Development_EtaleCohomology_EtaleSheaves_ConeExcision
import Definitions.hex_60.hex_31.Def_Development_EtaleCohomology_EtaleSheaves_LeafSqPf
import Theorems.hex_63.hex_94.Thm_LateralTheory_E_LeafSqPf_LeafSq_of
import Theorems.hex_04.hex_c3.Thm_LateralTheory_E_LeafSqPf_LeafSqFree_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC LateralTheory.E.t_E6Cut LateralTheory.E.LeafExcPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafSqPf
namespace LateralTheory.E.LeafSqPf
theorem _root_.solution (hSP : LeafSheafPush) (hFL : LeafFreeLoc) : LeafSq := LeafSq_of (LeafSqFree_of hSP hFL)
end LateralTheory.E.LeafSqPf
