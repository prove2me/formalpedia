-- Prove2me | solution 1 for SumsDifferences.lamSup_le_closed_form
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T05:45:09.516692+00:00
-- url     : https://prove2.me/submissions/6197a0a6-ed01-4463-a82f-360b0258d737

module
public import Mathlib
public import Definitions.hex_ba.hex_62.Def_SumDifference_ThetaTwoCopyLemma
public import Definitions.hex_0f.hex_3c.Def_SumDifference_ThetaGridClosedForm
public import Definitions.hex_8d.hex_b3.Def_SumDifference_ThetaMultiScaleCore
public import Definitions.hex_10.hex_d8.Def_SumDifference_ThetaClosedFormBound
public import Theorems.hex_74.hex_aa.Thm_SumsDifferences_pair_ceiling_entropic
public import Theorems.hex_89.hex_e0.Thm_SumsDifferences_lamSup_le_of_pair_ceiling


set_option autoImplicit true
@[expose] public section
public section
open Finset Real Pointwise
open SumsDifferences
namespace SumsDifferences
theorem _root_.solution : lamSup ≤ (9451 * exp 1 - 3286) / (5378 * exp 1 + 787) :=
  lamSup_le_of_pair_ceiling pair_ceiling_entropic
end SumsDifferences
