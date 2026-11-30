-- Prove2me | solution 1 for FactorialHypergraph.level_eq_of_application
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:25:30.415142+00:00
-- url     : https://prove2.me/submissions/0c7ca9d1-a7d6-4101-8c92-d614298c7910

import Definitions.hex_75.hex_2d.Def_FactorialHypergraph_A3Sieve
import Definitions.hex_da.hex_d5.Def_FactorialHypergraph_A3SieveAudit

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {H : ℝ} (hH : 0 < H) :
    (H ^ ((1 : ℝ) / 20)) ^ (10 : ℕ) = H ^ ((1 : ℝ) / 2) := by
  rw [← Real.rpow_natCast (H ^ ((1 : ℝ) / 20)) 10, ← Real.rpow_mul hH.le]
  norm_num
end FactorialHypergraph
