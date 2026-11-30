-- Prove2me | solution 1 for SumsDifferences.GridClosedForm.B_zero_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:12:04.282291+00:00
-- url     : https://prove2.me/submissions/95fa12f8-6ebd-4317-9e4b-1c1e834060cc

module
public import Mathlib
public import Definitions.hex_0f.hex_3c.Def_SumDifference_ThetaGridClosedForm

set_option autoImplicit true
@[expose] public section
public section
open Real
open SumsDifferences
open SumsDifferences.GridClosedForm
namespace SumsDifferences.GridClosedForm
theorem _root_.solution : B 0 0 = exp 1 - 1 := by
  unfold B; simp [integral_exp]
end SumsDifferences.GridClosedForm
