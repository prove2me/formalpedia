-- Prove2me | Definitions.hex_1f.hex_e9.Def_Prove2MeRossiPermutohedron
-- name    : Prove2MeRossiPermutohedron
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T07:38:07.175944+00:00
-- url     : https://prove2.me/theorems/1fe9d1eb-b3ad-51bd-bde4-b8eea4573731
-- title:
--   The full real root distribution of the permutohedron characteristic polynomial — definitions
-- statement:
--   Use one monomial contribution for each permutation, with the number of adjacent descents as the exponent of X−1 and the complementary exponent on X. This is Rossi’s Eulerian formula after clearing the substitution denominator.
-- source:
--   Giovanni Rossi, Beyond geometric lattices, Theorem 6.11 and Conjecture 6.16, https://arxiv.org/html/2611.25741v1#S6.SS5

import Mathlib

namespace Prove2MeRossiPermutohedron

open Polynomial
open scoped BigOperators

def descents {n : ℕ} (p : Equiv.Perm (Fin n)) : ℕ :=
  ((Finset.univ : Finset (Fin (n-1))).filter (fun i =>
    p ⟨i.val+1, by have hi := i.isLt; omega⟩ <
      p ⟨i.val, by have hi := i.isLt; omega⟩)).card

noncomputable def characteristic (n : ℕ) : Polynomial ℝ :=
  X^n - ∑ p : Equiv.Perm (Fin n), (X-1)^(descents p)*X^(n-1-descents p)

end Prove2MeRossiPermutohedron


