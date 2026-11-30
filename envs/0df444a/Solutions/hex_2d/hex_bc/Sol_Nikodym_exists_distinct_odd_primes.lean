-- Prove2me | solution 1 for Nikodym.exists_distinct_odd_primes
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:02:41.206553+00:00
-- url     : https://prove2.me/submissions/dd715ed0-4bc4-4e9a-a20a-26cc2a2a5472

import Mathlib
import Definitions.hex_ed.hex_ab.Def_Nikodym_Construction_Arith
import Theorems.hex_07.hex_e1.Thm_Nikodym_odd_nth_prime

set_option autoImplicit true
open Nikodym
open Real
namespace Nikodym
theorem _root_.solution (m : ℕ) :
    ∃ ℓ ℓ' : Fin m → ℕ,
      (∀ j, (ℓ j).Prime ∧ Odd (ℓ j)) ∧ (∀ j, (ℓ' j).Prime ∧ Odd (ℓ' j)) ∧
        (∀ j, ℓ j ≠ ℓ' j) ∧
          (∀ j k, j ≠ k → ℓ j ≠ ℓ k ∧ ℓ j ≠ ℓ' k ∧ ℓ' j ≠ ℓ' k) := by
  let ℓ : Fin m → ℕ := fun j ↦ Nat.nth Nat.Prime (2 * (j : ℕ) + 1)
  let ℓ' : Fin m → ℕ := fun j ↦ Nat.nth Nat.Prime (2 * (j : ℕ) + 2)
  refine ⟨ℓ, ℓ', ?_, ?_, ?_, ?_⟩
  · intro j
    exact ⟨Nat.prime_nth_prime _, odd_nth_prime (Nat.succ_pos _)⟩
  · intro j
    exact ⟨Nat.prime_nth_prime _, odd_nth_prime (by omega)⟩
  · intro j
    exact (Nat.nth_injective Nat.infinite_setOf_prime).ne (by omega)
  · intro j k hjk
    have hjk' : (j : ℕ) ≠ k := fun h ↦ hjk (Fin.ext h)
    exact ⟨(Nat.nth_injective Nat.infinite_setOf_prime).ne (by omega),
      (Nat.nth_injective Nat.infinite_setOf_prime).ne (by omega),
      (Nat.nth_injective Nat.infinite_setOf_prime).ne (by omega)⟩
end Nikodym
