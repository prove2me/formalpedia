-- Prove2me | solution 1 for FactorialHypergraph.mem_sievePrimes
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:32:19.50506+00:00
-- url     : https://prove2.me/submissions/5e235520-f941-48a3-b742-07884fd0b3e7

import Definitions.hex_83.hex_bb.Def_FactorialHypergraph_A3Euler
import Definitions.hex_c6.hex_a6.Def_FactorialHypergraph_MertensLower
import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_3f.hex_d4.Def_FactorialHypergraph_A3Product

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {m ℓ : ℕ} {z : ℝ} :
    ℓ ∈ sievePrimes m z ↔ ℓ ≤ ⌊z⌋₊ ∧ Nat.Prime ℓ ∧ ¬ (ℓ ∣ 10 * m) := by
  simp [sievePrimes, Finset.mem_filter, Finset.mem_range]
end FactorialHypergraph
