-- Prove2me | Definitions.hex_40.hex_64.Def_BBMS2026_Defs
-- name    : BBMS2026_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T18:19:02.96495+00:00
-- url     : https://prove2.me/theorems/4064026d-4224-5423-8879-97aef3234561
-- title:
--   Chebyshev distance, permutation arrays, P(n,d), the paths P_S and the permutations sigma_S
-- statement:
--   chebDist s t = max_i |s(i) - t(i)| for permutations of Fin n; IsChebArray d A: distinct rows of A are at Chebyshev distance at least d; P n d = the largest size of such an array; stepPath S = the unit-step path P_S (up at x in S, down otherwise); upRank and downRank = the ranks of a step among the up-steps ordered by (P_S(x), -x) and the down-steps ordered by (P_S(x), x); sigmaS d S x = d + rank on up-steps, rank on down-steps; upCount and downCount = the counts U and D of Lemma 1.
-- source:
--   J. Baker, S. Bereg, Z. Miller and I. H. Sudborough, On Formulas and Bounds for Chebyshev Permutation Arrays, arXiv:2612.20285 (2026), Sections 1 and 2

import Mathlib

/-!
# Definitions for Baker, Bereg, Miller and Sudborough (2026),
# "On Formulas and Bounds for Chebyshev Permutation Arrays" (arXiv:2612.20285)

Permutations of `[n]` are `Equiv.Perm (Fin n)`; the paper's symbols `1, …, n` are the values
`0, …, n-1` here, which does not change any distance.

* `chebDist σ τ = max_i |σ(i) - τ(i)|` (Chebyshev distance).
* `IsChebArray d A`: distinct members of `A` are at Chebyshev distance at least `d`.
* `P n d`: the largest size of such an array (the paper's `P(n,d)`; the paper writes the
  condition as `d(A) = d`, read in the standard coding sense "minimum distance at least `d`",
  which is the reading under which `P(d,d) = 1` and the table hold).
* `stepPath`, `upRank`, `downRank`, `sigmaS`: the paper's construction for `n = 2d`
  (proof of Theorem 5), on positions `0, …, 2d-1` with values `1, …, 2d`.
-/

open Finset

namespace BBMS2026

/-- Chebyshev distance `max_i |σ(i) - τ(i)|` between two permutations of `Fin n`. -/
def chebDist {n : ℕ} (σ τ : Equiv.Perm (Fin n)) : ℕ :=
  Finset.univ.sup fun i => Nat.dist (σ i : ℕ) (τ i : ℕ)

/-- `A` is a permutation array with pairwise Chebyshev distance at least `d`. -/
def IsChebArray {n : ℕ} (d : ℕ) (A : Finset (Equiv.Perm (Fin n))) : Prop :=
  ∀ σ ∈ A, ∀ τ ∈ A, σ ≠ τ → d ≤ chebDist σ τ

/-- `P(n,d)`: the maximum number of rows of a permutation array on `n` symbols with pairwise
Chebyshev distance at least `d`. -/
noncomputable def P (n d : ℕ) : ℕ :=
  sSup {k | ∃ A : Finset (Equiv.Perm (Fin n)), IsChebArray d A ∧ A.card = k}

/-- The unit-step path `P_S`: `P_S(0) = 0`, step `+1` at `x ∈ S`, `-1` at `x ∉ S`. -/
def stepPath (S : Finset ℕ) (x : ℕ) : ℤ :=
  ∑ y ∈ range x, if y ∈ S then 1 else -1

/-- Rank (from 1) of the up-step `x ∈ S` among the up-steps of `P_S` on `[0, 2d)`, ordered
lexicographically by `(P_S(x), -x)`. -/
def upRank (d : ℕ) (S : Finset ℕ) (x : ℕ) : ℕ :=
  ((range (2 * d)).filter fun y => y ∈ S ∧
    (stepPath S y < stepPath S x ∨ (stepPath S y = stepPath S x ∧ x < y))).card + 1

/-- Rank (from 1) of the down-step `x ∉ S` among the down-steps of `P_S` on `[0, 2d)`, ordered
lexicographically by `(P_S(x), x)`. -/
def downRank (d : ℕ) (S : Finset ℕ) (x : ℕ) : ℕ :=
  ((range (2 * d)).filter fun y => y ∉ S ∧
    (stepPath S y < stepPath S x ∨ (stepPath S y = stepPath S x ∧ y < x))).card + 1

/-- The paper's permutation `σ_S` (equation (1)): `d + r_S(x)` on up-steps, `r_S(x)` on
down-steps; values in `1, …, 2d`. -/
def sigmaS (d : ℕ) (S : Finset ℕ) (x : ℕ) : ℕ :=
  if x ∈ S then d + upRank d S x else downRank d S x

/-- Number of up-steps of the path `A` on `[0, L)` whose level `A(i)` is at least `h`. -/
def upCount (A : ℕ → ℤ) (L : ℕ) (h : ℤ) : ℕ :=
  ((range L).filter fun i => A (i + 1) = A i + 1 ∧ h ≤ A i).card

/-- Number of down-steps of the path `B` on `[0, L)` whose level `B(i)` is at least `h + 1`. -/
def downCount (B : ℕ → ℤ) (L : ℕ) (h : ℤ) : ℕ :=
  ((range L).filter fun i => B (i + 1) = B i - 1 ∧ h + 1 ≤ B i).card

end BBMS2026


