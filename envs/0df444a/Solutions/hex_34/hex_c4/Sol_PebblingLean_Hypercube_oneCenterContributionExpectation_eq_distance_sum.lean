-- Prove2me | solution 1 for PebblingLean.Hypercube.oneCenterContributionExpectation_eq_distance_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T06:06:02.657809+00:00
-- url     : https://prove2.me/submissions/ce1870e3-d232-4b5d-9708-72e7d78e161b

module
public import Definitions.hex_77.hex_2b.Def_LeanPool_PebblingLean_Concentration
public import Definitions.hex_c7.hex_2e.Def_LeanPool_PebblingLean_UpperBoundDelivery
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Tactic.Positivity.Finset
public import Definitions.hex_de.hex_b6.Def_LeanPool_PebblingLean_UpperBoundProbability
public import Theorems.hex_9e.hex_2a.Thm_PebblingLean_Hypercube_oneCenterContributionExpectation_eq_sum
public import Theorems.hex_be.hex_fc.Thm_PebblingLean_Hypercube_sum_annulusContribution_eq_sum_range
public import Theorems.hex_76.hex_c9.Thm_PebblingLean_Graph_Walk_length_append
public import Theorems.hex_d3.hex_e7.Thm_PebblingLean_Graph_Walk_length_reverse
public import Theorems.hex_b5.hex_29.Thm_PebblingLean_Hypercube_fromDiffSet_empty
public import Theorems.hex_bf.hex_59.Thm_PebblingLean_Hypercube_mem_annulus
public import Theorems.hex_82.hex_e4.Thm_PebblingLean_Pebbling_moveDistribution_apply_from
public import Theorems.hex_1b.hex_dc.Thm_PebblingLean_Pebbling_moveDistribution_apply_of_ne
public import Theorems.hex_86.hex_74.Thm_PebblingLean_Pebbling_moveDistribution_apply_to
public import Theorems.hex_77.hex_4c.Thm_PebblingLean_Pebbling_single_apply_ne
public import Theorems.hex_d2.hex_bb.Thm_PebblingLean_Pebbling_single_apply_self
public import Theorems.hex_5a.hex_28.Thm_PebblingLean_Pebbling_size_single
public import Theorems.hex_a6.hex_3a.Thm_PebblingLean_Pebbling_size_zero
public import Theorems.hex_0f.hex_d3.Thm_PebblingLean_Pebbling_twoPoint_apply_left
public import Theorems.hex_4a.hex_84.Thm_PebblingLean_Pebbling_twoPoint_apply_ne
public import Theorems.hex_a2.hex_b5.Thm_PebblingLean_Pebbling_twoPoint_apply_right
attribute [local simp] PebblingLean.Graph.Walk.length_append
attribute [local simp] PebblingLean.Graph.Walk.length_reverse
attribute [local simp] PebblingLean.Hypercube.fromDiffSet_empty
attribute [local simp] PebblingLean.Hypercube.mem_annulus
attribute [local simp] PebblingLean.Pebbling.moveDistribution_apply_from
attribute [local simp] PebblingLean.Pebbling.moveDistribution_apply_of_ne
attribute [local simp] PebblingLean.Pebbling.moveDistribution_apply_to
attribute [local simp] PebblingLean.Pebbling.single_apply_ne
attribute [local simp] PebblingLean.Pebbling.single_apply_self
attribute [local simp] PebblingLean.Pebbling.size_single
attribute [local simp] PebblingLean.Pebbling.size_zero
attribute [local simp] PebblingLean.Pebbling.twoPoint_apply_left
attribute [local simp] PebblingLean.Pebbling.twoPoint_apply_ne
attribute [local simp] PebblingLean.Pebbling.twoPoint_apply_right



set_option autoImplicit true
@[expose] public section
public section
open PebblingLean
open PebblingLean.Hypercube
open Pebbling
open FiniteProbability
namespace PebblingLean.Hypercube
theorem _root_.solution {n rIn rOut : ℕ}
    (target : HypercubeVertex n) :
    oneCenterContributionExpectation rIn rOut target =
      ((∑ i ∈ Finset.range (n + 1),
          (Nat.choose n i *
            if rIn ≤ i ∧ i ≤ rOut then 2 ^ (rOut - i) else 0 : ℕ)) : ℚ) /
        (2 ^ n : ℚ) := by
  rw [oneCenterContributionExpectation_eq_sum]
  have hsum :=
    congrArg (fun x : ℕ => (x : ℚ))
      (sum_annulusContribution_eq_sum_range
        (n := n) (rIn := rIn) (rOut := rOut) target)
  simpa [Nat.cast_sum] using congrArg (fun q : ℚ => q / (2 ^ n : ℚ)) hsum
end PebblingLean.Hypercube
