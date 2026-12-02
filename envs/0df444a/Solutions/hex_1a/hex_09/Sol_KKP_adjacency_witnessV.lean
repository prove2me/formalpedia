-- Prove2me | solution 1 for KKP.adjacency_witnessV
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T11:58:52.442337+00:00
-- url     : https://prove2.me/submissions/a222707e-f7a1-4027-8f97-30e11c5d9455

module
public import Definitions.hex_54.hex_99.Def_KKP_Bridge
public import Definitions.hex_66.hex_84.Def_KKP_Witness
public import Theorems.hex_18.hex_de.Thm_KKP_balanced_part_sum
public import Theorems.hex_2d.hex_19.Thm_KKP_sum_zero_coordinate


set_option autoImplicit true
@[expose] public section
public section
open KKP
open Matrix
namespace KKP
theorem _root_.solution (s : ℕ) (hs : 0 < s) (v : BridgeVertex s) :
    ((bridgeGraph s).adjMatrix ℝ *ᵥ witnessV s) v =
      match v with
      | .inl (i, a) => if i.val = 0 ∧ a.val = 0 then 3 * (s : ℝ) else 0
      | .inr b => 9 * (s : ℝ) + if b.val = 0 then (s : ℝ) - 1 else 0 := by
  cases v with
  | inl p =>
    rcases p with ⟨i, a⟩
    fin_cases i <;> by_cases ha : a.val = 0 <;>
      simp [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
        SimpleGraph.adjMatrix, bridgeGraph, bridgeAdj, witnessV,
        Fin.sum_univ_succ, ha, balanced_part_sum s hs]
    all_goals ring
  | inr b =>
    fin_cases b <;>
      simp +contextual [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
        SimpleGraph.adjMatrix, bridgeGraph, bridgeAdj, witnessV,
        Fin.sum_univ_succ, sum_zero_coordinate s hs]
    all_goals ring
end KKP
