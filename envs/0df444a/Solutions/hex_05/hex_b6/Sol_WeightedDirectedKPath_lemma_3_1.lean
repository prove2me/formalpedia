-- Prove2me | solution 1 for WeightedDirectedKPath.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-01T16:01:15.981141+00:00
-- url     : https://prove2.me/submissions/81173010-820b-4045-aabf-6d9b1df2a252

import Definitions.hex_be.hex_31.Def_WeightedDirectedKPath_Interfaces

namespace WeightedDirectedKPath

/-- The extension matrix has at most one nonzero entry in each row. -/
private theorem extend_mul_apply {S : Type*} [Semiring S] {n : ℕ} (e : Fin n)
    (D : Matrix (Subsets n) (Subsets n) S) (A B : Subsets n) :
    (extend S e * D) A B = if e ∈ A then 0 else D (insert e A) B := by
  classical
  by_cases he : e ∈ A
  · simp [Matrix.mul_apply, extend, he]
  · rw [Matrix.mul_apply, if_neg he, Finset.sum_eq_single (insert e A)]
    · simp [extend, he]
    · intro X _ hX
      simp [extend, hX.symm]
    · simp

private theorem mul_extend_transpose_apply {S : Type*} [Semiring S] {n : ℕ} (e : Fin n)
    (D : Matrix (Subsets n) (Subsets n) S) (A B : Subsets n) :
    (D * (extend S e).transpose) A B = if e ∈ B then 0 else D A (insert e B) := by
  classical
  by_cases he : e ∈ B
  · simp [Matrix.mul_apply, Matrix.transpose_apply, extend, he]
  · rw [Matrix.mul_apply, if_neg he, Finset.sum_eq_single (insert e B)]
    · simp [Matrix.transpose_apply, extend, he]
    · intro X _ hX
      simp [Matrix.transpose_apply, extend, hX.symm]
    · simp

/-- Nederlof, Lemma 3.1. Both sides test disjointness after inserting the same vertex. -/
theorem _root_.solution :
    ∀ (S : Type*) [Semiring S], (∀ x : S, x + x = x) →
      ∀ (n k : ℕ), k ≤ n → ∀ e : Fin n,
        extend S e * disjointMatrix S n k =
          disjointMatrix S n k * (extend S e).transpose := by
  intro S _ _ n k _ e
  ext A B
  rw [extend_mul_apply, mul_extend_transpose_apply]
  by_cases hA : e ∈ A <;> by_cases hB : e ∈ B <;>
    simp [hA, hB, disjointMatrix, Finset.disjoint_insert_left, Finset.disjoint_insert_right,
      Finset.insert_union, Finset.union_insert]


end WeightedDirectedKPath
