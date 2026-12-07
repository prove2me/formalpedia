-- Prove2me | solution 1 for GlobalTheory.T.semistablePeriod_frame_frobenius_isUnit_disc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T09:48:58.30399+00:00
-- url     : https://prove2.me/submissions/f137fc19-ffc9-4f4f-a7f2-fcb10d945bfa

import Mathlib
import Definitions.hex_6c.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemistablePeriodFrameFrobeniusIsUnitDisc
import Mathlib
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_19.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDiscMaps
import Definitions.hex_c7.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineLatticeFrobeniusRationalColumns
import Definitions.hex_d7.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemistablePeriodFrameFrobeniusIsUnitDiscStatement
import Theorems.hex_b8.hex_90.Thm_GlobalTheory_BKLim_wseed_F_frob_XZ_isUnit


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
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (τ : Ainf l) (d : ℕ) (ρ : ↥(GK K) → Matrix (Fin d) (Fin d) ℤ_[l]) (s : WSeed bk d ρ τ) (Ψ : bk.DS bk.ρ₀ →+* bk.DS bk.ρ₀) (Z : Matrix (Fin d) (Fin d) (bk.DS bk.ρ₀)), IsDiscMap (frobS l bk.a) Ψ → IsUnit Z → IsUnit (s.F.map ((toDisc l (X : bk.S) bk.ρ₀).comp C) * (s.X.map (toDisc l (X : bk.S) bk.ρ₀) * Z).map Ψ) := by
  first | (exact @GlobalTheory.BKLim.wseed_F_frob_XZ_isUnit) | (exact GlobalTheory.BKLim.wseed_F_frob_XZ_isUnit) | (intros; apply GlobalTheory.BKLim.wseed_F_frob_XZ_isUnit  <;> assumption)
end _root_.GlobalTheory.T
