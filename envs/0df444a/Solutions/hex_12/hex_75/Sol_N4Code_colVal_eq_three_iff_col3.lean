-- Prove2me | solution 1 for N4Code.colVal_eq_three_iff_col3
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T09:55:32.202211+00:00
-- url     : https://prove2.me/submissions/ff94b789-31d3-4ec1-acff-c092d26677ec

import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Interval
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_a8.hex_a3.Def_N4Code_Definitions
import Theorems.hex_8c.hex_05.Thm_N4Code_colVal_eq_iff_colOfNat

set_option autoImplicit true
open scoped BigOperators
noncomputable section
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution (c : Column) : colVal c = 3 ↔ c = col3 := by
  simpa [show colOfNat 3 = col3 by decide] using (colVal_eq_iff_colOfNat c 3 (by norm_num))
end N4Code
