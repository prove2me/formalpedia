-- Prove2me | solution 2 for Formalism.MainNotions.UnusedSlot80.universal_general_statement_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:54:57.680611+00:00
-- url     : https://prove2.me/submissions/43444dc0-fc84-4936-9a64-2e1c79eba81a

import Definitions.hex_4c.hex_34.Def_Formalism_SharpRestriction_LevelLetterCocycles_ReductionZeroOfPrincipalUnit
import Definitions.hex_e1.hex_a5.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsDvdPowOfNotIsUnitDvr
import Definitions.hex_c1.hex_c7.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniversalGeneralOfLevelInverse
import Definitions.hex_17.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_KillWinLOf
import Definitions.hex_5e.hex_27.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniversalGeneralStatementHolds
import Theorems.hex_89.hex_51.Thm_Formalism_MainNotions_UnusedSlot80_invLevCore_fin
import Theorems.hex_cb.hex_fb.Thm_Formalism_MainNotions_UnusedSlot80_universal_general_of_level_inverse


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
namespace Formalism.MainNotions.UnusedSlot80
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F)
    (hAdm : AdmUnivA D HW F Cm) (h9 : Formalism.MainNotions.DeltaInvariantLattices.P9 D HW F) (hH : Formalism.MainNotions.LiftingTheory.ConclusionH D HW F)
    (h15 : Formalism.MainNotions.TruncatedSeriesCountingBounds.adm15 D) : UniversalComponentCaseA D HW F Cm :=
  universal_general_of_level_inverse D HW F Cm hAdm h9 hH h15 (invLevCore_fin D HW F h9)
end Formalism.MainNotions.UnusedSlot80
