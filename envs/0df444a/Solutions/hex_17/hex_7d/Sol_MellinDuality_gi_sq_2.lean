-- Prove2me | solution 2 for MellinDuality.gi_sq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:13.405841+00:00
-- url     : https://prove2.me/submissions/15d4ea49-cba3-4c33-8c73-9f01d0fc333f

module
public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Definitions.hex_53.hex_ec.Def_MellinDuality_Basic
set_option autoImplicit true
@[expose] public section
public section
open MellinDuality
theorem solution : gi ^ 2 = -1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
