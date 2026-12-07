-- Prove2me | solution 1 for GlobalTheory.T.isPrismCover_breuilKisinCoproduct_inl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:00:34.516417+00:00
-- url     : https://prove2.me/submissions/dbd39794-58ff-4079-ac4b-1204d1239b68

import Mathlib
import Definitions.hex_12.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPrismCoverBreuilKisinCoproductInl
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdIPowLe
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_72.hex_80.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPrismCoverBreuilKisinCoproductInlStatement
import Theorems.hex_ba.hex_bb.Thm_GlobalTheory_BSP_env_inl_cover


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (B : Obj l ↥(OL K)) (t p : B.A), IsFrame bk B t p → ∀ En : Env bk B t p, Cover En.inl := by
  first | exact @GlobalTheory.BSP.env_inl_cover | exact GlobalTheory.BSP.env_inl_cover | (intros; apply GlobalTheory.BSP.env_inl_cover <;> assumption)
end _root_.GlobalTheory.T
