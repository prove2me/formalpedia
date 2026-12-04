-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.arc_coordinates_of_levels
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T04:00:01.924149+00:00
-- url     : https://prove2.me/submissions/6f6b1c83-06aa-4ef9-87b5-eb3da04eac4b

import Definitions.hex_59.hex_f1.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfLevelZeroParts
import Definitions.hex_f4.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesAdmittedOfLevels
import Theorems.hex_e4.hex_4a.Thm_Formalism_MainNotions_UnusedSlot80_arc_coordinates_of_level_zero
import Theorems.hex_f2.hex_09.Thm_Formalism_MainNotions_UnusedSlot80_secCrit0L_of_pieces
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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup
theorem solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)
    (Cm : CmpOf D.loc D.locA HW F) (h1 : LevelZeroModPLocal D HW) (h2 : LevelZeroModPRefinedLocal D HW) : ArcCoordinatesTheorem D HW F Cm := by
  exact Formalism.MainNotions.UnusedSlot80.arc_coordinates_of_level_zero (D) (HW) (F) (Cm) (Formalism.MainNotions.UnusedSlot80.secCrit0L_of_pieces (D) (HW) (h1) (h2))
