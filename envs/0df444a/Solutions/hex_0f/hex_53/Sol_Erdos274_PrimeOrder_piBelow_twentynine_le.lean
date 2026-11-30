-- Prove2me | solution 1 for Erdos274.PrimeOrder.piBelow_twentynine_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:19:25.399832+00:00
-- url     : https://prove2.me/submissions/3e2e81eb-a7ca-4403-af9a-f2e2d6944de6

module
public import Definitions.hex_0b.hex_e7.Def_Erdos274_Arithmetic_Efficiency
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.FieldTheory.Finite.Basic
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder
public import Theorems.hex_0b.hex_69.Thm_Erdos274_PrimeOrder_piBelow_twentynine

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.PrimeOrder
open Finset
namespace Erdos274.PrimeOrder
theorem _root_.solution : piBelow 29 ≤ 31 / 5 := by
  rw [piBelow_twentynine]; norm_num
end Erdos274.PrimeOrder
