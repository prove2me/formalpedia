-- Prove2me | solution 1 for Erdos274.PrimeOrder.piBelow_seventeen_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:17:32.032847+00:00
-- url     : https://prove2.me/submissions/88cf7085-4d39-4be2-b88d-ecd5bb12644d

module
public import Definitions.hex_0b.hex_e7.Def_Erdos274_Arithmetic_Efficiency
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.FieldTheory.Finite.Basic
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder
public import Theorems.hex_43.hex_66.Thm_Erdos274_PrimeOrder_piBelow_seventeen

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.PrimeOrder
open Finset
namespace Erdos274.PrimeOrder
theorem _root_.solution : piBelow 17 ≤ 21 / 4 := by
  rw [piBelow_seventeen]; norm_num
end Erdos274.PrimeOrder
