-- Prove2me | solution 1 for FactorialHypergraph.ne_two_five_of_mem_sievePrimes
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:36:00.365145+00:00
-- url     : https://prove2.me/submissions/d22c4dc5-57a0-42bf-8177-d42d50ed41cf

import Definitions.hex_83.hex_bb.Def_FactorialHypergraph_A3Euler
import Definitions.hex_c6.hex_a6.Def_FactorialHypergraph_MertensLower
import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_3f.hex_d4.Def_FactorialHypergraph_A3Product
import Theorems.hex_13.hex_b5.Thm_FactorialHypergraph_mem_sievePrimes

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {m ℓ : ℕ} {z : ℝ} (h : ℓ ∈ sievePrimes m z) :
    ℓ ≠ 2 ∧ ℓ ≠ 5 := by
  obtain ⟨-, -, h10⟩ := mem_sievePrimes.mp h
  constructor
  · rintro rfl; exact h10 (Dvd.dvd.mul_right (by norm_num) m)
  · rintro rfl; exact h10 (Dvd.dvd.mul_right (by norm_num) m)
end FactorialHypergraph
