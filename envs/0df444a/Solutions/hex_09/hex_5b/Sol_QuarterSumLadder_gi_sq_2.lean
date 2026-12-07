-- Prove2me | solution 2 for QuarterSumLadder.gi_sq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:08:41.736245+00:00
-- url     : https://prove2.me/submissions/f6c57bbe-61ec-4436-a748-6b83ead06c2a

module
public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Definitions.hex_0d.hex_15.Def_QuarterSumLadder_Basic
set_option autoImplicit true
@[expose] public section
public section
open QuarterSumLadder
theorem solution : gi ^ 2 = -1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
