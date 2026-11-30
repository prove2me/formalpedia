-- Prove2me | solution 1 for FactorialHypergraph.sieveProduct_factor_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:27:37.326987+00:00
-- url     : https://prove2.me/submissions/5390a2d8-8a91-4b85-a5b8-ac5954b6f1a5

import Definitions.hex_83.hex_bb.Def_FactorialHypergraph_A3Euler
import Definitions.hex_c6.hex_a6.Def_FactorialHypergraph_MertensLower
import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_3f.hex_d4.Def_FactorialHypergraph_A3Product
import Theorems.hex_13.hex_b5.Thm_FactorialHypergraph_mem_sievePrimes
import Theorems.hex_96.hex_53.Thm_FactorialHypergraph_rootCount_of_mem_sievePrimes
import Theorems.hex_5f.hex_39.Thm_FactorialHypergraph_chi5_eq_one_iff
import Theorems.hex_40.hex_22.Thm_FactorialHypergraph_eleven_le_of_chi5_eq_one


set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {m ℓ : ℕ} {z : ℝ} (hℓ : ℓ ∈ sievePrimes m z) :
    0 < 1 - (rootCount ℓ : ℝ) / (ℓ : ℝ) ∧ 1 - (rootCount ℓ : ℝ) / (ℓ : ℝ) ≤ 1 := by
  obtain ⟨-, hp, -⟩ := mem_sievePrimes.mp hℓ
  have h := rootCount_of_mem_sievePrimes hℓ
  have hpos : (0 : ℝ) < (ℓ : ℝ) := by
    have : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hp.two_le
    linarith
  split_ifs at h with hchi
  · have h11 : (11 : ℕ) ≤ ℓ := eleven_le_of_chi5_eq_one hp ((chi5_eq_one_iff ℓ).mpr hchi)
    have h11' : (11 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast h11
    rw [h]
    constructor
    · have : (2 : ℝ) / (ℓ : ℝ) ≤ 2 / 11 := by gcongr
      push_cast
      linarith
    · have : (0 : ℝ) ≤ (2 : ℕ) / (ℓ : ℝ) := by positivity
      linarith
  · rw [h]; norm_num
end FactorialHypergraph
