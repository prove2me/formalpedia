-- Prove2me | solution 1 for FactorialHypergraph.sum_inv_sq_Ico_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:34:10.450948+00:00
-- url     : https://prove2.me/submissions/12a43669-c55b-4493-85f1-1c455bb22f7c

import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
import Definitions.hex_a8.hex_0e.Def_FactorialHypergraph_MertensSecond
import Theorems.hex_50.hex_24.Thm_FactorialHypergraph_sum_Ico_sub_succ


set_option autoImplicit true
open FactorialHypergraph
open Finset ArithmeticFunction
namespace FactorialHypergraph
theorem _root_.solution (N : ℕ) : ∑ n ∈ Finset.Ico 2 N, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 := by
  rcases le_or_gt 2 N with hN | hN
  · have key : ∀ n ∈ Finset.Ico 2 N,
        (1 : ℝ) / (n : ℝ) ^ 2 ≤ (fun m : ℕ => 1 / ((m : ℝ) - 1)) n
          - (fun m : ℕ => 1 / ((m : ℝ) - 1)) (n + 1) := by
      intro n hn
      simp only [Finset.mem_Ico] at hn
      have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
      have hcast : ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) := by push_cast; ring
      simp only [hcast]
      rw [div_sub_div _ _ (by linarith) (by linarith), div_le_div_iff₀ (by positivity) (by nlinarith)]
      nlinarith
    refine le_trans (Finset.sum_le_sum key) ?_
    rw [sum_Ico_sub_succ (fun m : ℕ => 1 / ((m : ℝ) - 1)) hN]
    have h1 : (0 : ℝ) ≤ 1 / ((N : ℝ) - 1) := by
      have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      apply div_nonneg (by norm_num)
      linarith
    norm_num
    linarith
  · have : Finset.Ico 2 N = ∅ := Finset.Ico_eq_empty (by omega)
    rw [this]
    norm_num
end FactorialHypergraph
