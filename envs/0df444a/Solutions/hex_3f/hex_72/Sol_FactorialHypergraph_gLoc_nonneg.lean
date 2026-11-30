-- Prove2me | solution 1 for FactorialHypergraph.gLoc_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:04:22.757426+00:00
-- url     : https://prove2.me/submissions/b32b3568-886f-431c-88a7-b8f977cb1adc

import Definitions.hex_47.hex_5c.Def_FactorialHypergraph_A3Mertens
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
import Theorems.hex_5f.hex_39.Thm_FactorialHypergraph_chi5_eq_one_iff
import Theorems.hex_40.hex_22.Thm_FactorialHypergraph_eleven_le_of_chi5_eq_one


set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {p : ℕ} (hp : p.Prime) : 0 ≤ gLoc p := by
  unfold gLoc
  split_ifs with h1 h2
  · have : (11 : ℕ) ≤ p := eleven_le_of_chi5_eq_one hp ((chi5_eq_one_iff p).mpr h1)
    have : (11 : ℝ) ≤ (p : ℝ) := by exact_mod_cast this
    have h2 : (0 : ℝ) < (p : ℝ) - 2 := by linarith
    positivity
  · norm_num
  · norm_num
end FactorialHypergraph
