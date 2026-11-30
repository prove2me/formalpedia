-- Prove2me | solution 1 for GlobalTheory.NL.LetterFree.letters_free
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:44:33.173138+00:00
-- url     : https://prove2.me/submissions/525fdf3d-b494-44d9-afa9-53e9bea8307c

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_74.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLetterBasis
import Definitions.hex_81.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LettersFree
import Theorems.hex_63.hex_7a.Thm_GlobalTheory_NL_LetterFree_letters_loc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.LetterFree
namespace GlobalTheory.NL.LetterFree
theorem _root_.solution : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW), WachLatticeFreeGlobal D HW F := by
  intro D HW F l _ K s LL h T hT
  obtain ⟨hd, -, hb⟩ := letters_loc (HW l) K s LL h T hT
  refine ⟨hd.2.symm, fun i => ?_⟩
  obtain ⟨b, hb1, hb2⟩ := hb i
  exact ⟨_, b, hb1, hb2⟩
end GlobalTheory.NL.LetterFree
