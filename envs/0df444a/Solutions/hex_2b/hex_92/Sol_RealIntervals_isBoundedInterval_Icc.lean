-- Prove2me | solution 1 for RealIntervals.isBoundedInterval_Icc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:41:56.862529+00:00
-- url     : https://prove2.me/submissions/1a80ced6-79ef-4803-bf9a-4d1697643726

import Mathlib
import Definitions.hex_a2.hex_96.Def_OneMfld_RealIntervals

set_option autoImplicit true
open Set
open RealIntervals
open BoundedIntervalKind
namespace RealIntervals
theorem _root_.solution (a b : ℝ) (lt : a < b) : isBoundedInterval (Icc a b) := by
  use ⟨a, b, lt, IccKind⟩; simp only [BoundedInterval_as_set]
end RealIntervals
