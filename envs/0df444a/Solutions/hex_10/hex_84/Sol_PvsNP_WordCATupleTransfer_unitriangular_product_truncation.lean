-- Prove2me | solution 1 for PvsNP.WordCATupleTransfer.unitriangular_product_truncation
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-06T09:41:50.463621+00:00
-- url     : https://prove2.me/submissions/2fdcb9ae-0ef7-4c01-9bcc-db2f38df4ee0

import Mathlib

set_option autoImplicit false

namespace UnitriangularProductProof

section Products

variable {R : Type} [Semiring R]

/-- Expansion chooses subsequences of positions and keeps their original order.
Equal values at distinct positions contribute with their multiplicity. -/
theorem ordered_product_expansion (xs : List R) :
    (xs.map (1 + ·)).prod = (xs.sublists'.map List.prod).sum := by
  induction xs with
  | nil => simp
  | cons a xs previous =>
    simp only [List.map_cons, List.prod_cons, List.sublists'_cons, List.map_append,
      List.sum_append, List.map_map, Function.comp_def, previous, List.sum_map_mul_left]
    rw [add_mul, one_mul]

/-- A uniform bound on nonzero subsequence products suffices to remove all
long terms, even for noncommutative multiplication. -/
theorem ordered_product_truncation (xs : List R) (bound : ℕ)
    (vanish : ∀ ys ∈ xs.sublists', bound ≤ ys.length → ys.prod = 0) :
    (xs.map (1 + ·)).prod = ((xs.sublists'.filter fun ys => ys.length < bound).map List.prod).sum := by
  rw [ordered_product_expansion]
  generalize h : xs.sublists' = rows at vanish ⊢
  clear h
  induction rows with
  | nil => rfl
  | cons row rows previous =>
    have forTail : ∀ ys ∈ rows, bound ≤ ys.length → ys.prod = 0 := fun ys mem size =>
      vanish ys (List.mem_cons_of_mem _ mem) size
    by_cases fits : row.length < bound
    · simp [fits, previous forTail]
    · have zero := vanish row (List.mem_cons_self) (Nat.le_of_not_gt fits)
      simp [fits, zero, previous forTail]

end Products

section UpperTriangular

variable {n : ℕ} {R : Type} [Semiring R]

def raises (distance : ℕ) (M : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j, j.val < i.val + distance → M i j = 0

theorem mul_raises {a b : ℕ} {M N : Matrix (Fin n) (Fin n) R}
    (left : raises a M) (right : raises b N) : raises (a+b) (M*N) := by
  intro i j small
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases close : k.val < i.val + a
  · rw [left i k close, zero_mul]
  · rw [right k j (by omega : j.val < k.val + b), mul_zero]

theorem upper_chain_raises (xs : List (Matrix (Fin n) (Fin n) R))
    (upper : ∀ M ∈ xs, raises 1 M) : raises xs.length xs.prod := by
  induction xs with
  | nil =>
    intro i j ordered
    have different : i ≠ j := by intro same; subst j; simp at ordered
    simp [different]
  | cons M xs previous =>
    have first := upper M (List.mem_cons_self)
    have rest := previous (fun N h => upper N (List.mem_cons_of_mem _ h))
    simpa only [List.prod_cons, List.length_cons, Nat.add_comm] using mul_raises first rest

theorem long_upper_chain_zero (xs : List (Matrix (Fin n) (Fin n) R))
    (upper : ∀ M ∈ xs, raises 1 M) (long : n ≤ xs.length) : xs.prod = 0 := by
  ext i j
  exact upper_chain_raises xs upper i j (by have := j.isLt; omega)

theorem unitriangular_product_truncation (xs : List (Matrix (Fin n) (Fin n) R))
    (upper : ∀ M ∈ xs, raises 1 M) :
    (xs.map (1 + ·)).prod = ((xs.sublists'.filter fun ys => ys.length < n).map List.prod).sum := by
  apply ordered_product_truncation
  intro ys listed long
  exact long_upper_chain_zero ys (fun M inYs => upper M ((List.mem_sublists'.mp listed).subset inYs)) long

end UpperTriangular

end UnitriangularProductProof

theorem solution
    {n : ℕ} {R : Type} [Semiring R]
    (xs : List (Matrix (Fin n) (Fin n) R))
    (strict : ∀ M ∈ xs, ∀ (i j : Fin n), j.val ≤ i.val → M i j = 0) :
    (xs.map (1 + ·)).prod = ((xs.sublists'.filter fun ys => ys.length < n).map List.prod).sum := by
  apply UnitriangularProductProof.unitriangular_product_truncation
  intro M listed i j below
  exact strict M listed i j (by omega)
