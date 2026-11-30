-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.cohomology_class_unramified_statement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:18:34.449132+00:00
-- url     : https://prove2.me/submissions/fdfa39cf-9fa9-4554-aa5c-d6bafe6cc177

import Mathlib
import Definitions.hex_a9.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_FiltrationSaturationKiller
import Definitions.hex_c8.hex_3e.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusIterateUniformizerUnitProducts
import Theorems.hex_a3.hex_ce.Thm_Formalism_MainNotions_UnusedSlot80_wach_cohomology_class_unramified_case

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
namespace Formalism.MainNotions.UnusedSlot80
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) : FamilyMassExplicitOfVolumeAgreement D HW F :=
  fun h => wach_cohomology_class_unramified_case D HW F h.1
end Formalism.MainNotions.UnusedSlot80
