-- Prove2me | solution 2 for N4Code.tableK_0
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:15:36.733678+00:00
-- url     : https://prove2.me/submissions/761d2da5-367a-4b2e-bece-d7b9563987f6

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Positivity
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
set_option autoImplicit true
open scoped BigOperators
noncomputable section
open N4Code
set_option maxRecDepth 1000000
theorem solution (a4 a5 a6 a7 : ℕ) : tableK a4 a5 a6 a7 0 = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
