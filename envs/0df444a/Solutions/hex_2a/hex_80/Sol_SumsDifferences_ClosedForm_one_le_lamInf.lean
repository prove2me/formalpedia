-- Prove2me | solution 1 for SumsDifferences.ClosedForm.one_le_lamInf
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:18:52.71377+00:00
-- url     : https://prove2.me/submissions/cfc9fbbf-de66-42a7-b01c-9c48e5b98ece

module
public import Mathlib
public import Definitions.hex_ba.hex_62.Def_SumDifference_ThetaTwoCopyLemma
public import Definitions.hex_0f.hex_3c.Def_SumDifference_ThetaGridClosedForm
public import Definitions.hex_8d.hex_b3.Def_SumDifference_ThetaMultiScaleCore
public import Definitions.hex_10.hex_d8.Def_SumDifference_ThetaClosedFormBound

set_option autoImplicit true
@[expose] public section
public section
open Finset Real Pointwise
open SumsDifferences
open SumsDifferences.ClosedForm
open CoupledEntropy CoupledForms
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
namespace SumsDifferences.ClosedForm
theorem _root_.solution : 1 ≤ lamInf := by
  have := Real.exp_one_gt_d9
  unfold lamInf
  rw [le_div_iff₀ (by linarith)]
  linarith
end SumsDifferences.ClosedForm
