-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.splitting_of_exactness_and_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:53:31.041281+00:00
-- url     : https://prove2.me/submissions/1b4d173b-157e-4a14-b1f0-5fa8b8e13158

import Definitions.hex_10.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpsLetOfWin
import Definitions.hex_7a.hex_6f.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachFrobeniusLatticeUnramifiedFunctor
import Definitions.hex_a9.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_FiltrationSaturationKiller
import Definitions.hex_d5.hex_1c.Def_Formalism_SharpRestriction_LevelLetterCocycles_SplittingOfExactnessAndData
import Theorems.hex_0e.hex_0c.Thm_Formalism_MainNotions_UnusedSlot80_splitting_of_lift_and_shape
import Theorems.hex_72.hex_bf.Thm_Formalism_MainNotions_UnusedSlot80_Split_splitLift_of
import Theorems.hex_ad.hex_57.Thm_Formalism_MainNotions_UnusedSlot80_neZero_finrank_max_unramified


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80
open Formalism.BasicNotions Formalism.BasicNotions.Loc
namespace Formalism.MainNotions.UnusedSlot80
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)
    (Cm : CmpOf D.loc D.locA HW F) (hX : Split.DDExactL D HW) (hC : Split.CutDataL D HW)
    (hS : Split.SplitShapeL D HW) : SplittingTheoremArcLifting D HW F Cm := by
  intro hAdm
  refine splitting_of_lift_and_shape D HW F Cm (fun l _ K LL hG hA h5 => ?_) hS hAdm
  have := neZero_finrank_max_unramified K
  exact Split.splitLift_of _ (hAdm.2.1 l K 1 LL hG) (hAdm.2.2.2.2.2.1 l K LL hG hA h5)
    (hX l K LL hG hA h5) (hC l K LL hG hA h5)
end Formalism.MainNotions.UnusedSlot80
