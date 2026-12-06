-- Prove2me | solution 1 for GlobalTheory.T.exists_primePow_dvd_mod_eisenstein_of_theta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:47:11.853656+00:00
-- url     : https://prove2.me/submissions/5cedfb8a-5f23-43e4-9cf8-8c1db211807f

import Mathlib
import Definitions.hex_58.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPrimePowDvdModEisensteinOfTheta
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_78.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPrimePowMulEqThetaWitt
import Definitions.hex_c3.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPrimePowDvdModEisensteinOfThetaStatement
import Theorems.hex_17.hex_64.Thm_GlobalTheory_LiftDiv_dvd_mod_E


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc GlobalTheory.Pst GlobalTheory.BKLim GlobalTheory.Cong Matrix
open scoped Formalism.Per NNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (s : bk.S) (n : ℕ) (y : OC l), Per.θ l (bk.ev s) = (l : OC l) ^ n * y → ∃ s' t : bk.S, s = (l : bk.S) ^ n * s' + bk.E * t := by
  first | exact @GlobalTheory.LiftDiv.dvd_mod_E | exact GlobalTheory.LiftDiv.dvd_mod_E | (intros; apply GlobalTheory.LiftDiv.dvd_mod_E; all_goals assumption)
end _root_.GlobalTheory.T
