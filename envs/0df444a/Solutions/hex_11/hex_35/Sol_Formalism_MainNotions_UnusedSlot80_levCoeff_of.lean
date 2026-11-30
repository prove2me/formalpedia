-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.levCoeff_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:00:23.2686+00:00
-- url     : https://prove2.me/submissions/4fbc5c07-d246-42d0-b64a-3da4140c739b

import Mathlib
import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_5f.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorGeneralOfRingCondition
import Definitions.hex_a3.hex_dc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmasUnramifiedOfRingCondition
import Definitions.hex_9e.hex_b5.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalizationQuotientSeparatedDvd
import Theorems.hex_c7.hex_ee.Thm_Formalism_MainNotions_UnusedSlot80_levCoeff_of_pt
import Theorems.hex_47.hex_36.Thm_Formalism_MainNotions_UnusedSlot80_points_exist_of_ring_condition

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
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)
    (Cm : CmpOf D.loc D.locA HW F) (h : AdmTools D HW F Cm) : LevCoeff D HW F :=
  levCoeff_of_pt D HW F Cm h.2.1 (points_exist_of_ring_condition D HW F h.2.2)
end Formalism.MainNotions.UnusedSlot80
