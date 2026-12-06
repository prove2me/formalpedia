-- Prove2me | solution 1 for GlobalTheory.T.isDeRham_of_breuilKisinFrame_isDeRham
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:25:52.09067+00:00
-- url     : https://prove2.me/submissions/121cab43-479b-4e2c-8fd8-5edbb403d019

import Mathlib
import Definitions.hex_e2.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDeRhamOfBreuilKisinFrameIsDeRham
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_be.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDeRhamOfBreuilKisinFrameIsDeRhamStatement
import Theorems.hex_e2.hex_d2.Thm_GlobalTheory_BKLim_isDR_of_frame_isDR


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
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (τ : Ainf l), bk.IsPer τ → ∀ (P : LocPrime l) (AI : LocAinf l P) (T : LocTied l P AI) (N : ℕ) (d : ℕ) (ρ : ↥(GK K) →* GL (Fin d) ℤ_[l]) (F : Frame bk N d fun g => (ρ g).val), F.IsDR → Formalism.MainNotions.N.IsDR (P.PD K) (qRep ρ) := by
  first | exact @GlobalTheory.BKLim.isDR_of_frame_isDR | exact GlobalTheory.BKLim.isDR_of_frame_isDR | (intros; apply GlobalTheory.BKLim.isDR_of_frame_isDR <;> assumption)
end _root_.GlobalTheory.T
