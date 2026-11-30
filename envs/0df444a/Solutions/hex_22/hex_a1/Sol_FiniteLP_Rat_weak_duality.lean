-- Prove2me | solution 1 for FiniteLP.Rat.weak_duality
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:49:58.280185+00:00
-- url     : https://prove2.me/submissions/bb7227be-5938-4b69-b8ed-9d2393706619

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
theorem _root_.solution (p : PrimalFeasible A) (d : DualFeasible A g) :
    primalValue g p ≤ dualValue d := by
  have h := gap_identity p d
  have h1 := Finset.sum_nonneg (fun e (_ : e ∈ Finset.univ) => slack_cap_nonneg p d e)
  have h2 := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => slack_dem_nonneg p d i)
  linarith
end FiniteLP.Rat
