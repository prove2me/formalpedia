-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.local_theory_closed_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T14:11:24.060986+00:00
-- url     : https://prove2.me/submissions/9197af0a-93c6-42b4-9364-3e2ca82e8f4c

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Theorems.hex_c5.hex_e5.Thm_Formalism_MainNotions_LiftingTheory_frobenius_lifting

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
theorem _root_.solution : RealisationStatementAll := ⟨10, 23, 32, 32, fun D HW F Cm => frobenius_lifting D HW F Cm⟩
end Formalism.MainNotions.LiftingTheory
