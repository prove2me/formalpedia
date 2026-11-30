-- Prove2me | solution 1 for PebblingLean.Hypercube.exists_goodCenterSample_of_optimized_chord_annulusMean_inv_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T06:12:23.44377+00:00
-- url     : https://prove2.me/submissions/2d055d15-5b9a-4861-8502-78c88dfa6dc8

module
public import Definitions.hex_77.hex_2b.Def_LeanPool_PebblingLean_Concentration
public import Definitions.hex_c7.hex_2e.Def_LeanPool_PebblingLean_UpperBoundDelivery
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Tactic.Positivity.Finset
public import Definitions.hex_de.hex_b6.Def_LeanPool_PebblingLean_UpperBoundProbability
public import Theorems.hex_85.hex_c0.Thm_PebblingLean_Hypercube_hypercube_card_mul_inv_two_pow_succ_lt_one
public import Theorems.hex_25.hex_0d.Thm_PebblingLean_Hypercube_exists_goodCenterSample_of_optimized_chord_annulusMean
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
theorem _root_.solution
    {n N rIn rOut T : ℕ} {gap : ℝ}
    (hgap_pos : 0 < gap)
    (hmu_pos : 0 < (N : ℝ) * (annulusMean n rIn rOut : ℝ))
    (hmean : (T : ℝ) + gap ≤ (N : ℝ) * (annulusMean n rIn rOut : ℝ))
    (hexp :
      Real.exp
        (-(gap ^ 2 /
          (4 * (2 ^ (rOut - rIn) : ℝ) *
            ((N : ℝ) * (annulusMean n rIn rOut : ℝ))))) ≤
        (((1 : ℚ) / (2 ^ (n + 1) : ℚ) : ℚ) : ℝ)) :
    ∃ sample : CenterSample n N,
      IsGoodCenterList n rIn rOut T sample.toList := by
  exact exists_goodCenterSample_of_optimized_chord_annulusMean
    (eps := (1 : ℚ) / (2 ^ (n + 1) : ℚ))
    hgap_pos hmu_pos hmean (by simpa using hexp)
    (hypercube_card_mul_inv_two_pow_succ_lt_one n)
end PebblingLean.Hypercube
