-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.exists_prim_of_good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:23:36.267781+00:00
-- url     : https://prove2.me/submissions/0d577702-7c3c-4c07-ab68-5f353bc6cde9

import Definitions.hex_91.hex_3c.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelOneUniformizerCoeffVanish
import Definitions.hex_59.hex_f1.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfLevelZeroParts
import Definitions.hex_b7.hex_7d.Def_Formalism_SharpRestriction_LevelLetterCocycles_StrictSesLetter
import Definitions.hex_9e.hex_b5.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalizationQuotientSeparatedDvd
import Definitions.hex_7a.hex_6f.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachFrobeniusLatticeUnramifiedFunctor
import Definitions.hex_f9.hex_9f.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelZeroMembershipOfHorizontal
import Definitions.hex_43.hex_b6.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsPrimOfGood
import Theorems.hex_d9.hex_3a.Thm_Formalism_MainNotions_UnusedSlot80_LevR_root_of_unity_primitive


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br
namespace Formalism.MainNotions.UnusedSlot80
theorem _root_.solution (D : D7) {l : ℕ} [Fact l.Prime] {K LL : FinExt l} (hG : Good K 1 LL) :
    ∃ ζ : ↥LL.1, IsPrimitiveRoot ζ l := by
  have hmem : (D.loc l).ζQ 1 ∈ Ks K 1 := by
    apply (le_sup_right : IntermediateField.adjoin ℚ_[l] {x : Om l | x ^ (l ^ 1) = 1} ≤ Ks K 1)
    apply IntermediateField.subset_adjoin
    show (D.loc l).ζQ 1 ^ (l ^ 1) = 1
    rw [pow_one, (D.loc l).ζQ_succ 0, (D.loc l).ζQ_zero]
  have hLL : (D.loc l).ζQ 1 ∈ LL.1 := hG.2.2.2 (Ks K 1).val ⟨_, hmem⟩
  refine ⟨⟨_, hLL⟩, ?_⟩
  exact IsPrimitiveRoot.of_map_of_injective (f := LL.1.val) (hf := Subtype.val_injective)
    (LevR.root_of_unity_primitive D l)
end Formalism.MainNotions.UnusedSlot80
