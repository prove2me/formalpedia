-- Prove2me | solution 1 for GlobalTheory.T.acris_log_teichmuller_associated_sub_one_on_disc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:00:51.811067+00:00
-- url     : https://prove2.me/submissions/64ba2547-3689-4eca-83cd-85472d22f7a9

import Mathlib
import Definitions.hex_cc.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AcrisLogTeichmullerAssociatedSubOneOnDisc
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_18.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AcrisLogTeichmullerAssociatedSubOneOnDiscStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_21.hex_1c.Thm_GlobalTheory_BSP_SeedT_t_assoc_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc
open scoped Formalism.Per NNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (C : Core l) (γ : Per.Acris l →+* bk.DA bk.ρ₀), (∀ a : Ainf l, γ (algebraMap (Ainf l) (Per.Acris l) a) = bk.iA a) → (∀ x, ‖γ x‖ ≤ 1) → Associated (γ C.t) (bk.iA (mu C.ε)) := by
  first | exact @GlobalTheory.BSP.SeedT.t_assoc_mu | exact GlobalTheory.BSP.SeedT.t_assoc_mu | (intros; apply GlobalTheory.BSP.SeedT.t_assoc_mu <;> assumption)
end _root_.GlobalTheory.T
