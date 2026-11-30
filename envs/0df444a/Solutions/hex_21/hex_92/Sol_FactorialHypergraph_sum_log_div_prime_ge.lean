-- Prove2me | solution 1 for FactorialHypergraph.sum_log_div_prime_ge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:05:35.527133+00:00
-- url     : https://prove2.me/submissions/666cbd9e-f2c1-4ff6-bf35-8c67a4d2a5de

import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_c6.hex_a6.Def_FactorialHypergraph_MertensLower
import Theorems.hex_d4.hex_f4.Thm_FactorialHypergraph_sum_vonMangoldt_div_ge
import Theorems.hex_d7.hex_57.Thm_FactorialHypergraph_sum_vonMangoldt_nonprime_le
import Theorems.hex_6d.hex_be.Thm_FactorialHypergraph_sum_vonMangoldt_split

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      Real.log N - C ≤ ∑ p ∈ primesLE N, Real.log p / p := by
  classical
  obtain ⟨C₃, hC₃0, hC₃⟩ := sum_vonMangoldt_nonprime_le
  refine ⟨1 + C₃, by linarith, fun N hN => ?_⟩
  have h1 := sum_vonMangoldt_div_ge hN
  have h2 := sum_vonMangoldt_split N
  have h3 := hC₃ N
  rw [h2] at h1
  linarith
end FactorialHypergraph
