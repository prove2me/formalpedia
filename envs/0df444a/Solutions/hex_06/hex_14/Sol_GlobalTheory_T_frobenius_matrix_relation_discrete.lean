-- Prove2me | solution 1 for GlobalTheory.T.frobenius_matrix_relation_discrete
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:13:52.032859+00:00
-- url     : https://prove2.me/submissions/7db433d1-5034-4ee4-9412-63296d627ee3

import Mathlib
import Definitions.hex_95.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusMatrixRelationDiscrete
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_cb.hex_82.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusMatrixRelationDiscreteStatement
import Theorems.hex_26.hex_67.Thm_GlobalTheory_BKLim_WSeed_crystallineDiscPeriods_frobenius_eq_mul
import Theorems.hex_66.hex_76.Thm_GlobalTheory_BSP_Seed_crystallineDiscPeriods_frobenius_eq_mul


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
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (τ : Ainf l) (hτ : bk.IsPer τ) (d : ℕ) (ρ : ↥(GK K) → Matrix (Fin d) (Fin d) ℤ_[l]) (hρ : ∀ g, IsUnit (ρ g)) (s : WSeed bk d ρ τ), ∀ Φ : bk.DA bk.ρ₀ →+* bk.DA bk.ρ₀, IsDiscMap WittVector.frobenius Φ → ((l : bk.DA bk.ρ₀) ^ (s.c₁ + s.c₂) * bk.iS (frobS l bk.a bk.E) ^ s.N) • s.W.map Φ = s.W * (s.X' * s.F.map (C : Wq l bk.a →+* bk.S) * s.X.map (frobS l bk.a)).map bk.iS := by
  first | exact @GlobalTheory.BKLim.WSeed.crystallineDiscPeriods_frobenius_eq_mul | exact GlobalTheory.BKLim.WSeed.crystallineDiscPeriods_frobenius_eq_mul | (intros; apply GlobalTheory.BKLim.WSeed.crystallineDiscPeriods_frobenius_eq_mul <;> assumption)
end _root_.GlobalTheory.T
