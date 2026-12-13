-- Prove2me | solution 1 for MagicSquares.TypeP.hasPBlockProperty_two_iff
-- status  : ACCEPTED   (prove)
-- author  : @Yuxuan Xu
-- created : 2026-12-13T14:04:34.210392+00:00
-- url     : https://prove2.me/submissions/b65beab1-215b-42c4-8977-0941dbe83dd3

/-
Milestone 1 of the Lorch type-`p` most-perfect mission.

Target: `MagicSquares.TypeP.hasPBlockProperty_two_iff`
(theorem id `2d25c3df-f122-53b2-aa5f-ca6636370236`, from `Theorems/Block_two_iff.lean`).

At `p = 2` the `p × p` block predicate is exactly the condition that every
cyclic `2 × 2` block of `M` sums to `2 * (n ^ 2 - 1)`.

`HasPBlockProperty` doubles its block sum to keep the statement free of
truncated division, so the two nested sums over `range 2` have to be evaluated
and the resulting arithmetic fact `2 * X = 4 * Y ↔ X = 2 * Y` (in `ℕ`) applied.
-/
import Definitions.hex_fa.hex_2a.Def_LorchTypeP

open MagicSquares
open MagicSquares.TypeP
open Finset

set_option autoImplicit false

/-- The arithmetic core: for naturals, `2 * X = 4 * Y` and `X = 2 * Y` agree.
No subtraction or division is involved, so there is no truncation issue. -/
private lemma two_mul_eq_four_mul (X Y : ℕ) : 2 * X = 4 * Y ↔ X = 2 * Y := by
  omega

/-- Evaluate the `2 × 2` cyclic block sum appearing in `HasPBlockProperty 2 M`:
the two nested sums over `range 2` are the four corner entries in row-major
order.  The shifts collapse as `cyc (i + 0) = cyc i` and `cyc (j + 0) = cyc j`. -/
private lemma block_two_sum {n : ℕ} [NeZero n] (M : Square n ℕ) (i j : ℕ) :
    (∑ a ∈ range 2, ∑ b ∈ range 2, M (cyc (n := n) (i + a)) (cyc (n := n) (j + b)))
      = M (cyc i) (cyc j) + M (cyc i) (cyc (j + 1)) + M (cyc (i + 1)) (cyc j) +
        M (cyc (i + 1)) (cyc (j + 1)) := by
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.add_zero]
  omega

theorem solution {n : ℕ} [NeZero n] (M : Square n ℕ) :
    HasPBlockProperty (n := n) 2 M ↔
      ∀ i j : ℕ, M (cyc i) (cyc j) + M (cyc i) (cyc (j + 1)) + M (cyc (i + 1)) (cyc j) +
        M (cyc (i + 1)) (cyc (j + 1)) = 2 * (n ^ 2 - 1) := by
  have hpow : (2 : ℕ) ^ 2 = 4 := by norm_num
  unfold HasPBlockProperty
  constructor
  · intro h i j
    have h' := h i j
    rw [block_two_sum, hpow] at h'
    exact (two_mul_eq_four_mul _ _).1 h'
  · intro h i j
    rw [block_two_sum, hpow]
    exact (two_mul_eq_four_mul _ _).2 (h i j)
