-- Prove2me | solution 1 for GlobalTheory.SpanGenLocus.notMem_support_quotient_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:19:00.590465+00:00
-- url     : https://prove2.me/submissions/3faaefa1-d898-4da8-ae63-2d5946569882

import Mathlib
import Definitions.hex_ab.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SupportOfQuotientFlatModule

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open PrimeSpectrum
open GlobalTheory.SpanGenLocus
namespace GlobalTheory.SpanGenLocus
theorem _root_.solution {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (q : PrimeSpectrum R) (N : Submodule R M) :
    q ∉ Module.support R (M ⧸ N) ↔ ∀ x : M, ∃ t ∉ q.asIdeal, t • x ∈ N := by
  rw [Module.notMem_support_iff']
  constructor
  · intro h x
    obtain ⟨t, ht, e⟩ := h (Submodule.Quotient.mk x)
    exact ⟨t, ht, (Submodule.Quotient.mk_eq_zero N).1 (by rw [Submodule.Quotient.mk_smul]; exact e)⟩
  · intro h y
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N y
    obtain ⟨t, ht, e⟩ := h x
    exact ⟨t, ht, by rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]; exact e⟩
end GlobalTheory.SpanGenLocus
