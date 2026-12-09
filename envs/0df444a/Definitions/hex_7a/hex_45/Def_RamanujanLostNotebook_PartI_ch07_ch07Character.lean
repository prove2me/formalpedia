-- Prove2me | Definitions.hex_7a.hex_45.Def_RamanujanLostNotebook_PartI_ch07_ch07Character
-- name    : RamanujanLostNotebook_PartI_ch07_ch07Character
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T04:53:35.033878+00:00
-- url     : https://prove2.me/theorems/7a45b75a-4eef-4924-a951-3bf2dc837481
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 7: ch07Character
-- statement:
--   A real Dirichlet character modulo k, given elementarily as a periodic multiplicative map on natural numbers, normalized at 1 and zero exactly off the units. A real character takes the values -1, 0, 1. This is a character definition, not an assumption of any source identity.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 7.

import Mathlib

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- A real Dirichlet character modulo k, given elementarily as a periodic multiplicative map on natural numbers, normalized at 1 and zero exactly off the units. A real character takes the values -1, 0, 1. This is a character definition, not an assumption of any source identity. -/
def ch07Character (k : ℕ) (χ : ℕ → ℝ) : Prop :=
  0 < k ∧ χ 1 = 1 ∧
  (∀ n, χ (n + k) = χ n) ∧
  (∀ m n, χ (m * n) = χ m * χ n) ∧
  (∀ n, χ n = 0 ↔ Nat.gcd n k ≠ 1) ∧
  (∀ n, χ n = -1 ∨ χ n = 0 ∨ χ n = 1)

end RamanujanLostNotebook.PartI

end


