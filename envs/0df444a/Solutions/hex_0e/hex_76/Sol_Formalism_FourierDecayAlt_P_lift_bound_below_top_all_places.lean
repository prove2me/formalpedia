-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.lift_bound_below_top_all_places
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:27:01.386675+00:00
-- url     : https://prove2.me/submissions/3a9b9959-491d-4aa4-88a1-b88fac2ec14a

import Definitions.hex_39.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleWordMemBoundedLetterLists
import Definitions.hex_cd.hex_8b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBBLiftV
import Theorems.hex_7b.hex_0d.Thm_Formalism_FourierDecayAlt_P_PBB_liftV_core

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.KB.LiftV :=
  fun _ _ _ _ _ _ _ _ _ _ S Λ hpos hL ε hε i s hs1 hsi hir w _ hcnt =>
    PBB.liftV_core S Λ hpos hL ε hε i s hs1 hsi hir w hcnt
end Formalism.FourierDecayAlt.P
