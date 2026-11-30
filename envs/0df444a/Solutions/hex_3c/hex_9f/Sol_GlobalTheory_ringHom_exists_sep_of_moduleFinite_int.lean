-- Prove2me | solution 1 for GlobalTheory.ringHom_exists_sep_of_moduleFinite_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T17:13:43.252229+00:00
-- url     : https://prove2.me/submissions/fc7a6290-e2f1-4fea-94ee-559460f15ff7

import Mathlib
import Definitions.hex_9e.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSeparatingElementRingHomModuleFiniteInt
import Theorems.hex_5f.hex_86.Thm_GlobalTheory_ringHom_sep_charZero
import Theorems.hex_fd.hex_7f.Thm_GlobalTheory_ringHom_sep_of_finite_range
import Theorems.hex_99.hex_9a.Thm_GlobalTheory_ringHom_finite_range_of_charP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (k : Type) [Field k] (C : Type) [CommRing C]
    [Module.Finite ℤ C] (S : Finset (C →+* k)) (χ₀ : C →+* k),
    ∃ c : C, ∀ χ ∈ S, χ ≠ χ₀ → χ c ≠ χ₀ c := by
  intro k _ C _ _ S χ₀
  obtain ⟨p, hp⟩ := CharP.exists k
  rcases CharP.char_is_prime_or_zero k p with hpp | rfl
  · exact ringHom_sep_of_finite_range k C
      (fun ψ => ringHom_finite_range_of_charP p hpp.ne_zero ψ) S χ₀
  · haveI := CharP.charP_to_charZero k
    exact ringHom_sep_charZero k C S χ₀
end GlobalTheory
