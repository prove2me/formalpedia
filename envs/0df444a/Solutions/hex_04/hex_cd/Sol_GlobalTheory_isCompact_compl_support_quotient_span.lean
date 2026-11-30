-- Prove2me | solution 1 for GlobalTheory.isCompact_compl_support_quotient_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:16:58.518225+00:00
-- url     : https://prove2.me/submissions/79713689-5d6e-4171-ab3a-49daeb04831e

import Mathlib
import Definitions.hex_ab.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SupportOfQuotientFlatModule
import Theorems.hex_6f.hex_f7.Thm_GlobalTheory_SpanGenLocus_exists_local_det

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
open SpanGenLocus
namespace GlobalTheory
theorem _root_.solution :
    ∀ (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
      [Module.Flat R M] (r : ℕ), (∀ p : PrimeSpectrum R, Module.rankAtStalk M p = r) →
      ∀ s : Fin r → M, IsCompact (Module.support R (M ⧸ Submodule.span R (Set.range s)))ᶜ := by
  intro R M _ _ _ _ _ r hr s
  choose f g hf hfg using fun p => exists_local_det hr s p
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun p => (basicOpen (f p) : Set (PrimeSpectrum R))) (fun p => (basicOpen (f p)).isOpen)
    (fun p _ => Set.mem_iUnion.2 ⟨p, hf p⟩)
  have heq : (Module.support R (M ⧸ Submodule.span R (Set.range s)))ᶜ =
      ⋃ p ∈ t, (basicOpen (f p * g p) : Set (PrimeSpectrum R)) := by
    ext q
    simp only [Set.mem_compl_iff, Set.mem_iUnion, SetLike.mem_coe, mem_basicOpen, exists_prop]
    constructor
    · intro hq
      obtain ⟨p, hp, hqp⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ q))
      have hqp' : f p ∉ q.asIdeal := hqp
      exact ⟨p, hp, q.asIdeal.primeCompl.mul_mem hqp' ((hfg p q hqp').1 hq)⟩
    · rintro ⟨p, -, hpq⟩
      have h1 : f p ∉ q.asIdeal := fun h => hpq (q.asIdeal.mul_mem_right _ h)
      have h2 : g p ∉ q.asIdeal := fun h => hpq (q.asIdeal.mul_mem_left _ h)
      exact (hfg p q h1).2 h2
  rw [heq]
  exact t.isCompact_biUnion fun p _ => isCompact_basicOpen _
end GlobalTheory
