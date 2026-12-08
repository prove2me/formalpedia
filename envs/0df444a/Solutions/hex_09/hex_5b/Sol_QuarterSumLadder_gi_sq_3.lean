-- Prove2me | solution 3 for QuarterSumLadder.gi_sq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:21:35.153852+00:00
-- url     : https://prove2.me/submissions/29b3b590-78b6-44c0-ab3c-d7943023bc9b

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
