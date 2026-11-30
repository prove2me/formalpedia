-- Prove2me | solution 1 for FiniteLP.Rat.equal_value_of_complementarity
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:42:46.103998+00:00
-- url     : https://prove2.me/submissions/1e7156e9-6431-4360-9ba9-9659b237bf9b

module
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Set
public import Definitions.hex_26.hex_4c.Def_ErdosPaperI_RationalLP
public import Theorems.hex_50.hex_86.Thm_FiniteLP_Rat_gap_identity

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
    (hcap : ∀ e, d.price e * (1 - ∑ i, A i e * p.weight i) = 0)
    (hdem : ∀ i, p.weight i * ((∑ e, A i e * d.price e) - g i) = 0) :
    primalValue g p = dualValue d := by
  have h := gap_identity p d
  simp only [hcap, hdem, Finset.sum_const_zero, add_zero] at h
  linarith
end FiniteLP.Rat
