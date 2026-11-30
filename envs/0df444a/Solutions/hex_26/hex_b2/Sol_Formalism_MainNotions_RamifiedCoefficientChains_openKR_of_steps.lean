-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.openKR_of_steps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:19:55.715976+00:00
-- url     : https://prove2.me/submissions/02a10578-adcf-4f34-b557-8dce8506d8e9

import Mathlib
import Definitions.hex_49.hex_28.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsPosConstLagrangeCondition
import Definitions.hex_61.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalTheoryWindows
import Definitions.hex_86.hex_76.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeFiniteCohomologyGeneratorBound
import Theorems.hex_8b.hex_24.Thm_Formalism_MainNotions_RamifiedCoefficientChains_generator_lemma_of_count
import Theorems.hex_0f.hex_c7.Thm_Formalism_MainNotions_RamifiedCoefficientChains_openC_of_steps

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
namespace Formalism.MainNotions.RamifiedCoefficientChains
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)
    (hG : Formalism.MainNotions.LocalTheoryWindows.H1fGeneratorBoundAll D.loc) (hS : localLiftingConditionsGlobal D HW F) : openKR D HW F (fun _ => True) 25 := by
  intro l _ K LL hg _
  exact openC_of_steps _ (generator_lemma_of_count _ (hG l K LL)) (hS l K LL hg)
end Formalism.MainNotions.RamifiedCoefficientChains
