-- Prove2me | solution 1 for TDudley.subsetENetCard_le_coveringNumber_half
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:08:17.372289+00:00
-- url     : https://prove2.me/submissions/6a4db267-46f3-468c-991a-73dbeaf53c32

import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Cases
import Definitions.hex_8f.hex_89.Def_SLT_TDudley
import Theorems.hex_bb.hex_79.Thm_TDudley_IsSubsetENet_of_exists_dist
import Theorems.hex_d2.hex_ff.Thm_exists_enet_subset_from_half


set_option autoImplicit false
open scoped BigOperators
open scoped Real
open scoped Nat
open scoped Classical
open scoped Pointwise
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric Real Topology
variable {α : Type*} [PseudoMetricSpace α]
namespace TDudley
theorem _root_.solution
  {α : Type*} [PseudoMetricSpace α] {T : Set α}
  (hT_totallyBounded : TotallyBounded T) (h_T_nonempty : T.Nonempty)
  {ε : ℝ} (hε : 0 < ε) :
  (TDudley.subsetENetCard T ε : WithTop ℕ) ≤ _root_.coveringNumber (ε / 2) T := by
  obtain ⟨u, hu_net, hu_subset, hu_card⟩ :=
    exists_enet_subset_from_half hε hT_totallyBounded h_T_nonempty
  have hu_cover : TDudley.IsSubsetENet T (u : Set α) ε := by
    exact TDudley.IsSubsetENet.of_exists_dist u.finite_toSet hu_subset
      (fun x hx => by
        have hx_cover := hu_net hx
        rw [mem_iUnion₂] at hx_cover
        obtain ⟨y, hy_mem, hy_ball⟩ := hx_cover
        exact ⟨y, hy_mem, mem_closedBall.mp hy_ball⟩)
  have h_card_le : TDudley.subsetENetCard T ε ≤ u.card := by
    unfold TDudley.subsetENetCard
    exact Nat.sInf_le ⟨u, hu_cover, rfl⟩
  exact le_trans (by exact_mod_cast h_card_le) hu_card
end TDudley
