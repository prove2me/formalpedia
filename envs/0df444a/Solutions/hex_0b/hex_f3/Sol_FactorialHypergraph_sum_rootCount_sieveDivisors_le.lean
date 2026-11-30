-- Prove2me | solution 1 for FactorialHypergraph.sum_rootCount_sieveDivisors_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:53:49.17125+00:00
-- url     : https://prove2.me/submissions/d3f13540-38c0-4f34-a7d0-939abb668fb0

import Definitions.hex_61.hex_3d.Def_FactorialHypergraph_A3Local
import Definitions.hex_3f.hex_d4.Def_FactorialHypergraph_A3Product
import Definitions.hex_75.hex_2d.Def_FactorialHypergraph_A3Sieve
import Definitions.hex_0f.hex_8b.Def_FactorialHypergraph_A3Apply
import Theorems.hex_fc.hex_22.Thm_FactorialHypergraph_sum_card_divisors_le
import Theorems.hex_94.hex_07.Thm_FactorialHypergraph_coprime_of_mem_sieveDivisors
import Theorems.hex_58.hex_8e.Thm_FactorialHypergraph_rootCount_le_card_divisors


set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution (m : ℕ) (z D : ℝ) (hD : 1 ≤ D) :
    ∑ d ∈ sieveDivisors (sievePrimes m z) with (((d : ℕ) : ℝ) ≤ D), (rootCount d : ℝ)
      ≤ D * (1 + Real.log D) := by
  classical
  set M := ⌊D⌋₊ with hM
  have hM1 : 1 ≤ M := Nat.le_floor (by exact_mod_cast hD)
  have hsub : (sieveDivisors (sievePrimes m z)).filter (fun d => ((d : ℕ) : ℝ) ≤ D)
      ⊆ Finset.Icc 1 M := by
    intro d hd
    obtain ⟨hd1, hd2⟩ := Finset.mem_filter.mp hd
    obtain ⟨-, hpos⟩ := coprime_of_mem_sieveDivisors hd1
    exact Finset.mem_Icc.mpr ⟨hpos, Nat.le_floor hd2⟩
  calc ∑ d ∈ sieveDivisors (sievePrimes m z) with (((d : ℕ) : ℝ) ≤ D), (rootCount d : ℝ)
      ≤ ∑ d ∈ Finset.Icc 1 M, (rootCount d : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)
    _ ≤ ∑ d ∈ Finset.Icc 1 M, ((d.divisors.card : ℕ) : ℝ) := by
        refine Finset.sum_le_sum (fun d hd => ?_)
        have hd1 : d ≠ 0 := by have := (Finset.mem_Icc.mp hd).1; omega
        exact_mod_cast rootCount_le_card_divisors hd1
    _ ≤ (M : ℝ) * (1 + Real.log M) := sum_card_divisors_le M
    _ ≤ D * (1 + Real.log D) := by
        have hM0 : (1:ℝ) ≤ (M:ℝ) := by exact_mod_cast hM1
        have hMD : (M : ℝ) ≤ D := Nat.floor_le (by linarith)
        have hlog : Real.log M ≤ Real.log D := Real.log_le_log (by linarith) hMD
        have hlogD : 0 ≤ Real.log D := Real.log_nonneg hD
        nlinarith
end FactorialHypergraph
