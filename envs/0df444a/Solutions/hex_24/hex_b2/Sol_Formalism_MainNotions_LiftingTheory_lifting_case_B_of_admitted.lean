-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.lifting_case_B_of_admitted
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T14:04:20.971518+00:00
-- url     : https://prove2.me/submissions/8322f601-abca-4a0b-b036-d3df5f1155e4

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Theorems.hex_a4.hex_8b.Thm_Formalism_MainNotions_LiftingTheory_lifting_case_B_of_hypotheses
import Theorems.hex_84.hex_7f.Thm_Formalism_MainNotions_LiftingTheory_wach_statement_case_B


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F) (h : admitted D HW F Cm) : LiftTheoremCaseB D HW F := by
  obtain ⟨a1, a2, -, -, a5, a6, -, -, -, -, a11, -, a13, a14, a15, a16, a17, -, -, -, a21, a22,
    a23⟩ := h
  exact lifting_case_B_of_hypotheses D HW F a1 a2 a5 a6 a11 a13 a14 a15 a17 a21 a22 a23 (wach_statement_case_B D HW F a2 a16)
end Formalism.MainNotions.LiftingTheory
