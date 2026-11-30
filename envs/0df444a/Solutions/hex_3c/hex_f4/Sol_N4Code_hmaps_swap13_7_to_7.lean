-- Prove2me | solution 1 for N4Code.hmaps_swap13_7_to_7
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:29:38.158866+00:00
-- url     : https://prove2.me/submissions/f0e41ac1-b0fe-4c64-9dfe-8eb81e03f753

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution (v : ℕ) (hv : v ∈ ({1,2,3,4,5,6,7} : Finset ℕ)) :
    colVal (rowPermute swap13 (colOfNat v)) = 7 ↔ v = 7 := by
  simp [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with h1 | h2 | h3 | h4 | h5 | h6 | h7 <;> subst v <;> decide
end N4Code
