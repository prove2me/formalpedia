-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.local_theory_of_admitted
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T14:06:11.933509+00:00
-- url     : https://prove2.me/submissions/44ed3cde-2397-4c98-b930-d4213227ecbc

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Theorems.hex_8d.hex_1d.Thm_Formalism_MainNotions_LiftingTheory_lifting_all_parts_of_admitted
import Theorems.hex_60.hex_07.Thm_Formalism_MainNotions_LiftingTheory_local_parts_of_admitted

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
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F) (h : admitted D HW F Cm) : aux₃ D HW F 10 23 32 32 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -, -⟩ := local_parts_of_admitted D HW F Cm h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, lifting_all_parts_of_admitted D HW F Cm h⟩
end Formalism.MainNotions.LiftingTheory
