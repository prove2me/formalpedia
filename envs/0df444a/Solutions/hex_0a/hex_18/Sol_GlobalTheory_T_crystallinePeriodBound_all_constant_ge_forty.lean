-- Prove2me | solution 1 for GlobalTheory.T.crystallinePeriodBound_all_constant_ge_forty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T19:21:30.785165+00:00
-- url     : https://prove2.me/submissions/77d94dae-8e4a-4e96-83fd-a3cbb855b58a

import Mathlib
import Definitions.hex_0c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallinePeriodBoundAllConstantGeForty
import Definitions.hex_02.hex_95.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_ArchimedeanSignatureMatchingOfLiftingTheory
import Definitions.hex_2c.hex_c9.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedConclusionOfUsedInputs
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_ea.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallinePeriodBoundAllConstantGeFortyStatement
import Theorems.hex_ac.hex_fe.Thm_GlobalTheory_InertiaEigenvalues_theoremT_all_records


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Published.BhattScholzeIntegral → GlobalTheory.Published.FontaineBcris → GlobalTheory.Published.BlochKatoLocal → Formalism.GaloisCohomology.LocalTateDualityK → Formalism.GaloisCohomology.LocalEulerCharK → ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F), ∀ C : ℕ, 40 ≤ C → ElementDenominator.Conclusion2 D C := by
  first | exact @GlobalTheory.InertiaEigenvalues.theoremT_all_records | exact GlobalTheory.InertiaEigenvalues.theoremT_all_records | (intros; apply GlobalTheory.InertiaEigenvalues.theoremT_all_records <;> assumption)
end _root_.GlobalTheory.T
