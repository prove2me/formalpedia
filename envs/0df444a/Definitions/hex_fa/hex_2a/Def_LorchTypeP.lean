-- Prove2me | Definitions.hex_fa.hex_2a.Def_LorchTypeP
-- name    : LorchTypeP
-- status  : Definition
-- author  : @Yuxuan Xu
-- created : 2026-12-13T13:38:05.277959+00:00
-- url     : https://prove2.me/theorems/fa2a4fba-9937-56e1-91b5-e8e73a154fcb
-- title:
--   Type-$p$ most-perfect squares (Lorch)
-- statement:
--   Cyclic indices, zero-based natural squares, and Lorch's complementary, $p\times p$, and type-$p$ most-perfect predicates. The complementary and block constants remain distinct and their identities are doubled to avoid truncated division.
-- source:
--   John Lorch, *Linear Type-p Most-Perfect Squares*, arXiv:1712.09600v1 (2017), §1, pp. 1--2, https://arxiv.org/abs/1712.09600v1

import Mathlib
import Definitions.hex_be.hex_2f.Def_MagicSquares

set_option autoImplicit false

/-!
# Lorch's type-`p` most-perfect squares

John Lorch, *Linear Type-p Most-Perfect Squares*, arXiv:1712.09600v1, §1.
This uses the source's zero-based convention: every natural square contains
`0, …, n² - 1` once. It is not the 1-based `MagicSquares.IsNormal` convention.
-/

namespace MagicSquares
namespace TypeP

open Finset

variable {n p : ℕ}

section Dev

variable [NeZero n]

/-- Read a natural number as an index modulo `n`. -/
def cyc (i : ℕ) : Fin n := ⟨i % n, Nat.mod_lt _ (Nat.pos_of_neZero n)⟩

@[simp] lemma cyc_val (i : ℕ) : (cyc (n := n) i).val = i % n := rfl

lemma cyc_eq_self {i : ℕ} (h : i < n) : cyc (n := n) i = ⟨i, h⟩ := by
  ext; simp [cyc, Nat.mod_eq_of_lt h]

end Dev

section Predicates

variable [NeZero n]

/-- Lorch's natural-square convention: every entry in `0, …, n² - 1` occurs once. -/
def IsNaturalSq (M : Square n ℕ) : Prop :=
  (∀ q : Fin n × Fin n, M q.1 q.2 < n ^ 2) ∧
    Function.Injective (fun q : Fin n × Fin n => M q.1 q.2)

/-- Complementary property, §1(i): the `p` entries on each broken main diagonal,
separated by `n / p` steps, sum to `p (n² - 1) / 2`. Doubling avoids truncated division. -/
def HasComplementaryProperty (p : ℕ) (M : Square n ℕ) : Prop :=
  ∀ i j : ℕ,
    2 * (∑ k ∈ range p, M (cyc (i + k * (n / p))) (cyc (j + k * (n / p)))) =
      p * (n ^ 2 - 1)

/-- The `p × p` property, §1(ii): each cyclic block of `p` consecutive rows and
columns has sum `p² (n² - 1) / 2`. -/
def HasPBlockProperty (p : ℕ) (M : Square n ℕ) : Prop :=
  ∀ i j : ℕ,
    2 * (∑ a ∈ range p, ∑ b ∈ range p, M (cyc (i + a)) (cyc (j + b))) =
      p ^ 2 * (n ^ 2 - 1)

/-- A type-`p` most-perfect square: natural, pandiagonal magic, complementary,
and satisfying the `p × p` block condition. -/
def IsTypePMostPerfect (p : ℕ) (M : Square n ℕ) : Prop :=
  IsPanMagic M (n * (n ^ 2 - 1) / 2) ∧ IsNaturalSq M ∧
    HasComplementaryProperty p M ∧ HasPBlockProperty p M

end Predicates

end TypeP
end MagicSquares


