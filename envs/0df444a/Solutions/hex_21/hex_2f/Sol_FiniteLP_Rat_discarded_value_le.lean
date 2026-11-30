-- Prove2me | solution 1 for FiniteLP.Rat.discarded_value_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:53:55.859031+00:00
-- url     : https://prove2.me/submissions/bed4ba56-6ba9-4b32-89b0-c5cd9ba25a1b

module
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Set
public import Definitions.hex_26.hex_4c.Def_ErdosPaperI_RationalLP

set_option autoImplicit true
@[expose] public section
public section
open Finset
open FiniteLP FiniteLP.Rat
variable {I E : Type*} [Fintype I] [Fintype E]
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {A : I → E → K} {g : I → K}
namespace FiniteLP.Rat
theorem _root_.solution (p : PrimalFeasible A) (D : Finset I) (B : Finset E) (M : K)
    (hA : ∀ i e, 0 ≤ A i e) (hM : 0 ≤ M)
    (hg : ∀ i ∈ D, g i ≤ M)
    (hcover : ∀ i ∈ D, 1 ≤ ∑ e ∈ B, A i e) :
    (∑ i ∈ D, g i * p.weight i) ≤ M * (B.card : K) := by
  classical
  have hload : ∀ e, (∑ i ∈ D, A i e * p.weight i) ≤ 1 := by
    intro e
    apply le_trans _ (p.capacity e)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ D)
      (fun i _ _ => mul_nonneg (hA i e) (p.weight_nonneg i))
  have hswap : (∑ i ∈ D, (∑ e ∈ B, A i e) * p.weight i) =
      ∑ e ∈ B, ∑ i ∈ D, A i e * p.weight i := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
  calc
    (∑ i ∈ D, g i * p.weight i) ≤ ∑ i ∈ D, M * p.weight i := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_right (hg i hi) (p.weight_nonneg i)
    _ = M * ∑ i ∈ D, p.weight i := by rw [Finset.mul_sum]
    _ ≤ M * ∑ i ∈ D, (∑ e ∈ B, A i e) * p.weight i := by
      apply mul_le_mul_of_nonneg_left _ hM
      apply Finset.sum_le_sum
      intro i hi
      simpa using mul_le_mul_of_nonneg_right (hcover i hi) (p.weight_nonneg i)
    _ = M * ∑ e ∈ B, ∑ i ∈ D, A i e * p.weight i := by rw [hswap]
    _ ≤ M * ∑ e ∈ B, (1 : K) := by
      apply mul_le_mul_of_nonneg_left _ hM
      exact Finset.sum_le_sum (fun e _ => hload e)
    _ = M * (B.card : K) := by simp
end FiniteLP.Rat
