-- Prove2me | solution 1 for GlobalTheory.T.trdeg_le_generators
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:21:06.016886+00:00
-- url     : https://prove2.me/submissions/6df10d02-454c-421a-8ee2-a60522f25547

import Mathlib
import Definitions.hex_77.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrdegLeGenerators
import Mathlib
import Definitions.hex_47.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrdegLeGeneratorsStatement
import Theorems.hex_be.hex_16.Thm_GlobalTheory_trdeg_le_of_map_mem_closure_algebraic_union


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {k K K' A : Type} [Field k] [Field K] [Field K'] [CommRing A] (ρ : k →+* K) (σ : K →+* K') (φ : A →+* K),
    Subfield.closure (Set.range φ) = ⊤ → ∀ (L₀ : Subfield K'),
    (∀ z ∈ L₀, @IsAlgebraic k K' _ _ (σ.comp ρ).toAlgebra z) → ∀ {d : ℕ} (cf : Fin d → K'),
    (∀ r, σ (φ r) ∈ Subfield.closure ((L₀ : Set K') ∪ Set.range cf)) →
    @Algebra.trdeg k K _ _ ρ.toAlgebra ≤ (d : Cardinal) := by
  first | exact @GlobalTheory.trdeg_le_of_map_mem_closure_algebraic_union | exact GlobalTheory.trdeg_le_of_map_mem_closure_algebraic_union | (intros; apply GlobalTheory.trdeg_le_of_map_mem_closure_algebraic_union <;> assumption)
end _root_.GlobalTheory.T
