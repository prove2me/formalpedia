-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.universal_general_statement_holds
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T02:35:15.462101+00:00
-- url     : https://prove2.me/submissions/a08658c5-5296-41e0-8a20-7268a8e63626

import Definitions.hex_4c.hex_34.Def_Formalism_SharpRestriction_LevelLetterCocycles_ReductionZeroOfPrincipalUnit
import Definitions.hex_e1.hex_a5.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsDvdPowOfNotIsUnitDvr
import Definitions.hex_c1.hex_c7.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniversalGeneralOfLevelInverse
import Definitions.hex_17.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_KillWinLOf
import Definitions.hex_5e.hex_27.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniversalGeneralStatementHolds
import Theorems.hex_37.hex_23.Thm_Formalism_MainNotions_UnusedSlot80_universal_general_of_sections
import Theorems.hex_b5.hex_19.Thm_Formalism_MainNotions_UnusedSlot80_univSecL_of
import Theorems.hex_42.hex_07.Thm_Formalism_MainNotions_UnusedSlot80_secRestL_of
import Theorems.hex_48.hex_c7.Thm_Formalism_MainNotions_UnusedSlot80_killWinL_of
import Theorems.hex_89.hex_51.Thm_Formalism_MainNotions_UnusedSlot80_invLevCore_fin
import Theorems.hex_f6.hex_cb.Thm_Formalism_MainNotions_UnusedSlot80_univGenL_of
import Theorems.hex_89.hex_51.Thm_Formalism_MainNotions_UnusedSlot80_invLevCore_fin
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
theorem solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F)
    (hAdm : AdmUnivA D HW F Cm) (h9 : Formalism.MainNotions.DeltaInvariantLattices.P9 D HW F) (hH : Formalism.MainNotions.LiftingTheory.ConclusionH D HW F)
    (h15 : Formalism.MainNotions.TruncatedSeriesCountingBounds.adm15 D) : UniversalComponentCaseA D HW F Cm := by
  exact Formalism.MainNotions.UnusedSlot80.universal_general_of_sections (D) (HW) (F) (Cm) (hAdm) (h9) (hH) (h15) (Formalism.MainNotions.UnusedSlot80.univSecL_of (D) (HW) (F) (Cm) (hAdm) (h9) (hH) (Formalism.MainNotions.UnusedSlot80.secRestL_of (D) (HW) (F) (Cm) (hAdm) (h9) (hH) (Formalism.MainNotions.UnusedSlot80.killWinL_of (D) (HW) (F) (Cm) (hAdm) (h9) (Formalism.MainNotions.UnusedSlot80.invLevCore_fin (D) (HW) (F) (h9))))) (Formalism.MainNotions.UnusedSlot80.univGenL_of (D) (HW) (F) (Cm) (hAdm) (h9) (Formalism.MainNotions.UnusedSlot80.invLevCore_fin (D) (HW) (F) (h9)))
