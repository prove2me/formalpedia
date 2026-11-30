-- Prove2me | solution 1 for SumsDifferences.one_le_lamSup
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:58:52.174256+00:00
-- url     : https://prove2.me/submissions/2c2b827a-f7df-491d-bd15-3f84626c0e61

module
public import Mathlib
public import Definitions.hex_c1.hex_04.Def_SumDifference_ThetaLocalization
public import Definitions.hex_8d.hex_b3.Def_SumDifference_ThetaMultiScaleCore
public import Theorems.hex_55.hex_5d.Thm_SumsDifferences_one_le_of_pair_ceiling
public import Theorems.hex_3a.hex_a6.Thm_SumsDifferences_two_mem_pairCeilingExponents

set_option autoImplicit true
@[expose] public section
public section
open Finset Pointwise
open SumsDifferences
namespace SumsDifferences
theorem _root_.solution : 1 ≤ lamSup :=
  le_csInf ⟨2, two_mem_pairCeilingExponents⟩ fun _ h => one_le_of_pair_ceiling h
end SumsDifferences
