-- Prove2me | solution 1 for SumsDifferences.ClosedForm.lamInf_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:14:40.481963+00:00
-- url     : https://prove2.me/submissions/45e27dd5-6188-405f-ab13-17d26f421c46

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
theorem _root_.solution : lamInf = (9451 * exp 1 - 3286) / (5378 * exp 1 + 787) := by
  unfold lamInf
  rw [div_eq_div_iff (by linarith [Real.exp_one_gt_d9]) (by linarith [Real.exp_one_gt_d9])]
  ring
end SumsDifferences.ClosedForm
