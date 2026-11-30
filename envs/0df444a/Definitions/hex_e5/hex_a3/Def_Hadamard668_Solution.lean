-- Prove2me | Definitions.hex_e5.hex_a3.Def_Hadamard668_Solution
-- name    : Hadamard668_Solution
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T09:57:21.151624+00:00
-- url     : https://prove2.me/theorems/e5a3c3ee-a6d4-4366-bcf8-3357905ff8bc
-- title:
--   Solution
-- statement:
--   Definitions and structural lemmas for Solution, from Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz (Arthur742Ramos/hadamard-668-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Certified Hadamard matrix of order 668 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Arthur742Ramos/hadamard-668-lean/blob/78fbae8d69b6fdb66705b662469692d60e346ef0/Solution.lean

import Definitions.hex_5b.hex_5e.Def_Hadamard668_MatrixProof
set_option autoImplicit true
open scoped BigOperators
namespace Hadamard668
def IsHadamard {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∀ i j, H i j = -1 ∨ H i j = 1) ∧
  (∀ i, ∑ j, H i j * H i j = n) ∧
  (∀ i k, i ≠ k → ∑ j, H i j * H k j = 0)
end Hadamard668


