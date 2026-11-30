-- Prove2me | solution 1 for FiniteLP.Rat.complementarity_of_equal_value
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:00:47.902633+00:00
-- url     : https://prove2.me/submissions/34321c7d-1eeb-4476-a73c-4f8479eb5704

module
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Set
public import Definitions.hex_26.hex_4c.Def_ErdosPaperI_RationalLP
public import Theorems.hex_50.hex_86.Thm_FiniteLP_Rat_gap_identity
public import Theorems.hex_a7.hex_c1.Thm_FiniteLP_Rat_slack_cap_nonneg
public import Theorems.hex_ce.hex_c6.Thm_FiniteLP_Rat_slack_dem_nonneg

set_option autoImplicit true
@[expose] public section
public section
open Finset
open FiniteLP FiniteLP.Rat
variable {I E : Type*} [Fintype I] [Fintype E]
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {A : I → E → K} {g : I → K}
namespace FiniteLP.Rat
theorem _root_.solution (p : PrimalFeasible A) (d : DualFeasible A g)
    (heq : primalValue g p = dualValue d) :
    (∀ e, d.price e * (1 - ∑ i, A i e * p.weight i) = 0) ∧
    (∀ i, p.weight i * ((∑ e, A i e * d.price e) - g i) = 0) := by
  have h := gap_identity p d
  rw [heq, sub_self] at h
  have hcs := Finset.sum_nonneg (fun e (_ : e ∈ Finset.univ) => slack_cap_nonneg p d e)
  have hds := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => slack_dem_nonneg p d i)
  have hz1 : (∑ e, d.price e * (1 - ∑ i, A i e * p.weight i)) = 0 := by linarith
  have hz2 : (∑ i, p.weight i * ((∑ e, A i e * d.price e) - g i)) = 0 := by linarith
  constructor
  · intro e
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun e _ => slack_cap_nonneg p d e)).mp hz1 e
      (Finset.mem_univ e)
  · intro i
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => slack_dem_nonneg p d i)).mp hz2 i
      (Finset.mem_univ i)
end FiniteLP.Rat
