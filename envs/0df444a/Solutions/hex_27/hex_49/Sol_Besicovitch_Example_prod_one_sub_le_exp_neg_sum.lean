-- Prove2me | solution 1 for Besicovitch.Example.prod_one_sub_le_exp_neg_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:14:57.556757+00:00
-- url     : https://prove2.me/submissions/93bf2055-f4c7-4d44-8cda-01cf3ed23b80

module
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SumOverResidueClass
public import Definitions.hex_eb.hex_07.Def_Besicovitch_Example_Recursion

set_option autoImplicit false
@[expose] public section
public section
open Filter Finset Topology
open Besicovitch Besicovitch.Example
variable {u a e : ℕ → ℝ}
namespace Besicovitch.Example
theorem _root_.solution (ha1 : ∀ n, a n ≤ 1) (s : Finset ℕ) :
    ∏ k ∈ s, (1 - a k) ≤ Real.exp (-∑ k ∈ s, a k) := by
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  refine prod_le_prod (fun k _ ↦ by linarith [ha1 k]) fun k _ ↦ ?_
  have := Real.add_one_le_exp (-a k)
  linarith
end Besicovitch.Example
