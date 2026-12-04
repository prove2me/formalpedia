-- Prove2me | solution 1 for GlobalTheory.BSP.TopBasisCons.Approx.approx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:15:15.300638+00:00
-- url     : https://prove2.me/submissions/86a4d3cd-365c-4002-8ec3-f2e4616d2435

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_3c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAdicTopologicalBasisOfSpanOfStrict
import Theorems.hex_e4.hex_5b.Thm_GlobalTheory_BSP_TopBasisCons_sum_sub_sum_mem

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
noncomputable section
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.TopBasisCons
variable {S A : Type} [CommRing S] [CommRing A] {s : S →+* A} {I : Ideal S} {ι : Type} {b : ι → A}
namespace GlobalTheory.BSP.TopBasisCons
namespace Approx
theorem _root_.solution {x : A} {f : ι → S} (h : Approx s I b x f) (n : ℕ) (F : Finset ι)
    (hF : ∀ i, i ∉ F → f i ∈ I ^ n) : x - ∑ i ∈ F, s (f i) * b i ∈ (I ^ n).map s := by
  obtain ⟨G, hG, hx⟩ := h n
  have := sub_mem hx (sum_sub_sum_mem (s := s) (b := b) hF hG)
  rwa [sub_sub_sub_cancel_right] at this
end Approx
end GlobalTheory.BSP.TopBasisCons
