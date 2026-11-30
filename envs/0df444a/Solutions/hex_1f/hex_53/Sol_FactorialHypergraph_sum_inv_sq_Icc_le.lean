-- Prove2me | solution 1 for FactorialHypergraph.sum_inv_sq_Icc_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:17:39.414977+00:00
-- url     : https://prove2.me/submissions/1631d752-bc62-444b-93bf-a6539c4b829e

import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
import Definitions.hex_29.hex_b3.Def_FactorialHypergraph_MertensAux
import Definitions.hex_83.hex_bb.Def_FactorialHypergraph_A3Euler

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution (N : ℕ) : ∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 := by
  have key : ∀ M : ℕ, 1 ≤ M → ∑ n ∈ Finset.Icc 2 M, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 - 1 / (M : ℝ) := by
    intro M hM
    induction M with
    | zero => omega
    | succ k ih =>
      rcases Nat.lt_or_ge k 1 with hk | hk
      · interval_cases k
        norm_num
      · rw [Finset.sum_Icc_succ_top (by omega)]
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hih := ih hk
        have hstep : (1 : ℝ) / ((k : ℝ) + 1) ^ 2 ≤ 1 / (k : ℝ) - 1 / ((k : ℝ) + 1) := by
          rw [div_sub_div _ _ (by linarith) (by linarith),
            div_le_div_iff₀ (by positivity) (by positivity)]
          ring_nf
          nlinarith
        push_cast
        push_cast at hih
        linarith
  rcases Nat.lt_or_ge N 1 with hN | hN
  · interval_cases N
    norm_num
  · have h2 := key N hN
    have hpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    linarith
end FactorialHypergraph
