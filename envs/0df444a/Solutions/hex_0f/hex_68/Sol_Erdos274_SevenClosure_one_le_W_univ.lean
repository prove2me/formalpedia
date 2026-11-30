-- Prove2me | solution 1 for Erdos274.SevenClosure.one_le_W_univ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:24:57.42297+00:00
-- url     : https://prove2.me/submissions/53cf49c8-8b5c-4a01-899f-42d2481ad805

module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Group.Indicator
public import Definitions.hex_78.hex_e2.Def_Erdos274_KnownCases_Solvable_ExpWeight
public import Theorems.hex_89.hex_3f.Thm_Erdos274_ExpWeight_one_le_W_univ

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.SevenClosure
open Set ExpWeight
open scoped ENNReal
variable {ι κ : Type*} [Fintype ι] {r : ι → ℝ≥0∞}
namespace Erdos274.SevenClosure
theorem _root_.solution : 1 ≤ W r univ := ExpWeight.one_le_W_univ
end Erdos274.SevenClosure
