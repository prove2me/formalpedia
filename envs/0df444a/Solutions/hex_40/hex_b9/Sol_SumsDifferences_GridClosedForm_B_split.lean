-- Prove2me | solution 1 for SumsDifferences.GridClosedForm.B_split
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:33:42.311775+00:00
-- url     : https://prove2.me/submissions/d69ca035-90b1-4026-946c-a49109390001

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
theorem _root_.solution (m k : ℕ) : B m k = B m (k + 1) + B (m + 1) k := by
  unfold B
  rw [← intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  congr 1; ext t; ring
end SumsDifferences.GridClosedForm
