-- Prove2me | solution 1 for N4Code.hmaps_rho26_2356_to_1356
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:26:55.535435+00:00
-- url     : https://prove2.me/submissions/ae16b896-12ad-4812-8b77-9abf210a830b

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution (v : ℕ) (hv : v ∈ ({2,3,5,6} : Finset ℕ)) :
    colVal (rowPermute rho26 (colOfNat v)) ∈ ({1,3,5,6} : Finset ℕ) := by
  simp [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with h2 | h3 | h5 | h6 <;> subst v <;> decide
end N4Code
