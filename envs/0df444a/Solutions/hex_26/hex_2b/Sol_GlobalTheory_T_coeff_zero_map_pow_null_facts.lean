-- Prove2me | solution 1 for GlobalTheory.T.coeff_zero_map_pow_null_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T18:46:50.023463+00:00
-- url     : https://prove2.me/submissions/d0dc04c8-ee9b-4987-8f83-dbef19ae6efc

import Mathlib
import Definitions.hex_dc.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffZeroMapPowNullFacts
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_cc.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffZeroMapPowNullFactsStatement
import Theorems.hex_7c.hex_8c.Thm_GlobalTheory_BSP_TopBasis_coeff_facts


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
theorem _root_.solution : ∀ (S A ι : Type) [CommRing S] [CommRing A] (s : S →+* A) (I : Ideal S) (tb : TopBasis s I ι), (∀ x, (∀ i, tb.c i x = 0) → x = 0) ∧ (∀ (n : ℕ) x, x ∈ (I ^ n).map s ↔ ∀ i, tb.c i x ∈ I ^ n) ∧ (IsHausdorff I S → ∀ a : ι → S, (∀ n : ℕ, {i | a i ∉ I ^ n}.Finite) → ∃ x, ∀ i, tb.c i x = a i) := by
  first | exact @GlobalTheory.BSP.TopBasis.coeff_facts | exact GlobalTheory.BSP.TopBasis.coeff_facts | (intros; apply GlobalTheory.BSP.TopBasis.coeff_facts <;> assumption)
end _root_.GlobalTheory.T
