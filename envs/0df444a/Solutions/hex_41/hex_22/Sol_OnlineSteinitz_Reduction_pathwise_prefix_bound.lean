-- Prove2me | solution 1 for OnlineSteinitz.Reduction.pathwise_prefix_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:37:45.197997+00:00
-- url     : https://prove2.me/submissions/6e2d34e1-ea2d-44ba-9e0e-aa0f68949e0a

import Theorems.hex_59.hex_a9.Thm_OnlineSteinitz_Reduction_boundary_path_identity
import Theorems.hex_81.hex_55.Thm_OnlineSteinitz_Reduction_router_completion
import Theorems.hex_af.hex_54.Thm_OnlineSteinitz_Reduction_router_history_facts
import Theorems.hex_d5.hex_fb.Thm_OnlineSteinitz_Reduction_local_repair_bound
import Theorems.hex_c2.hex_31.Thm_OnlineSteinitz_Reduction_tree_facts

open scoped BigOperators
open OnlineSteinitz.Reduction

theorem solution {T : ℕ} (hT : 0 < T) {E Ω : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (rules : Node T → Signer E Ω) (ω : Node T → Ω) (v : Fin T → E)
    (hv : ∀ i, ‖v i‖ ≤ 1) (V W : ℕ → ℝ)
    (hloc : ∀ u ∈ internalNodes T, terminalGood V W u.2.val
      (proposedHistory ((execute rules ω (List.ofFn v)).localHistory u))) :
    prefixGood V W (execute rules ω (List.ofFn v)) := by
  intro k hk
  rw [boundary_path_identity T hT (output (execute rules ω (List.ofFn v))) k hk]
  unfold prefixBudget
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro u hu
  have huI : u ∈ internalNodes T := (Finset.mem_filter.mp hu).1
  obtain ⟨hα0, hα1⟩ := (tree_facts T).2.2 k u hu
  obtain ⟨hlen, -, hsplit⟩ := (router_completion hT rules ω v).2 u huI
  obtain ⟨-, hrep, hsub⟩ := router_history_facts rules ω (List.ofFn v) u huI
  set props := proposedHistory ((execute rules ω (List.ofFn v)).localHistory u) with hprops
  have hplen : props.length = u.2.val := by simpa [props, proposedHistory] using hlen
  have hpx : ∀ e ∈ props, ‖e.1‖ ≤ 1 := by
    intro e he
    simp only [props, proposedHistory, List.mem_map] at he
    obtain ⟨a, ha, rfl⟩ := he
    have hmem : a.vector ∈ List.ofFn v :=
      hsub.subset (List.mem_map.mpr ⟨a, ha, rfl⟩)
    rw [List.mem_ofFn] at hmem
    obtain ⟨j, hj⟩ := hmem
    simp only
    rw [← hj]; exact hv j
  obtain ⟨-, -, hb, -⟩ := local_repair_bound u.2.val props hplen hpx
  obtain ⟨hV, hW⟩ := hloc u huI
  have herr : ‖splitError (output (execute rules ω (List.ofFn v))) u‖ ≤
      (V u.2.val + W u.2.val) / 2 + (if Odd u.2.val then 1 else 0) := by
    rw [hsplit, hrep]
    refine hb.trans ?_
    have : ‖signedVector props‖ + |signedCount props| ≤ V u.2.val + W u.2.val := add_le_add hV hW
    linarith
  have hnn : 0 ≤ (V u.2.val + W u.2.val) / 2 + (if Odd u.2.val then 1 else 0) :=
    (norm_nonneg _).trans herr
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hα0]
  calc alpha u k * ‖splitError (output (execute rules ω (List.ofFn v))) u‖
      ≤ 1 * ((V u.2.val + W u.2.val) / 2 + (if Odd u.2.val then 1 else 0)) :=
        mul_le_mul hα1 herr (norm_nonneg _) zero_le_one
    _ = _ := one_mul _
