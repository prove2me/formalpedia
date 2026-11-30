-- Prove2me | solution 1 for ReciprocityTheory.MultiplicativeHeights.selfDualIndex_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-25T16:23:51.086004+00:00
-- url     : https://prove2.me/submissions/0ad2d3cd-1414-49ff-a6c9-37fd9d60a3e5

import Definitions.hex_cb.hex_a3.Def_ReciprocityTheory_SemistableReduction_SemiDegSt
import Definitions.hex_51.hex_55.Def_ReciprocityTheory_SemistableReduction_SemiDegCE
import Definitions.hex_47.hex_d3.Def_ReciprocityTheory_SemistableReduction_SemiDegC
import Theorems.hex_17.hex_b4.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_coordLat_fg
import Theorems.hex_be.hex_9b.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_intVec_le_coordLat
import Theorems.hex_3a.hex_89.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_spanIdx_eq_vecIdx
import Theorems.hex_73.hex_f6.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_coordLat_selfDual
import Theorems.hex_6b.hex_36.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_vec_selfDual_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.MultiplicativeHeights
open SemiDegIdx
namespace ReciprocityTheory.MultiplicativeHeights
theorem _root_.solution : SelfDualIndexStatement := by
  intro K _ _ r S L b hL hsd hb
  have key : |Algebra.norm ℚ (hGram S b).det| ≤ ((vecIdx (coordLat L b) : ℕ) : ℚ) ^ 2 :=
    vec_selfDual_bound (coordForm S b) _ (coordLat_fg hL.1 hb) (intVec_le_coordLat hb)
      (coordLat_selfDual hb hsd)
  rw [spanIdx_eq_vecIdx hb]
  exact_mod_cast key
end ReciprocityTheory.MultiplicativeHeights
