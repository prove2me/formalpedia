-- Prove2me | solution 1 for N4Code.linear_fiber_disjoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:17:16.696378+00:00
-- url     : https://prove2.me/submissions/6e9e895e-a7d3-45df-b5ca-d94c0e545727

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n3 n5 n6 : ℕ} {i j : ℕ} (hij : i ≠ j) :
    Disjoint (fiber (linearCode n3 n5 n6) i) (fiber (linearCode n3 n5 n6) j) := by
  rw [Finset.disjoint_left]
  intro t ht ht'
  have hci : colVal (linearCode n3 n5 n6 t) = i := (Finset.mem_filter.mp ht).2
  have hcj : colVal (linearCode n3 n5 n6 t) = j := (Finset.mem_filter.mp ht').2
  exact hij (hci.symm.trans hcj)
end N4Code
