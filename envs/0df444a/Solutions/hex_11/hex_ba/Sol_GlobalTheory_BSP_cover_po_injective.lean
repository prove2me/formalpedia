-- Prove2me | solution 1 for GlobalTheory.BSP.cover_po_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:11:59.946726+00:00
-- url     : https://prove2.me/submissions/c7a85f2e-08c4-4aed-a17e-35bfc176ea8a

import Mathlib
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdIPowLe
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_bd.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StableAndCoverPrismHomOfPushoutStatement
import Definitions.hex_be.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrismCoverInjectiveAndDescentStatement
import Definitions.hex_8a.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInjectivePushoutOfPrismCover
import Theorems.hex_2f.hex_2b.Thm_GlobalTheory_T_prism_cover_injective_and_descent
import Theorems.hex_f3.hex_f9.Thm_GlobalTheory_T_stable_and_cover_prismHom_of_pushout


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
namespace GlobalTheory.BSP
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (d : ℕ) (S : Strat bk d)
    (B C : Obj l ↥(OL K)) (h : Hom B C), Cover h → ∀ (Q : Obj l ↥(OL K)) (a : Hom B Q),
    ∃ (Q' : Obj l ↥(OL K)) (h' : Hom Q Q') (a' : Hom C Q'), a'.comp h = h'.comp a ∧ Function.Injective h'.f := by
  intro l _ K bk d S B C h hc Q a
  obtain ⟨Q', a', h', hpo⟩ := hc.stable.po Q a
  have hc' : Cover h' := (GlobalTheory.T.stable_and_cover_prismHom_of_pushout l _ B C Q Q' h a a' h' hpo).2 hc
  exact ⟨Q', h', a', hpo.comm, (GlobalTheory.T.prism_cover_injective_and_descent l _ Q Q' h' hc').1⟩
end GlobalTheory.BSP
