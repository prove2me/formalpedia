-- Prove2me | solution 1 for Erdos274.PrimeOrder.piBelow_def
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:55:53.520116+00:00
-- url     : https://prove2.me/submissions/f84dcafc-bc1f-4e79-921e-dbc8875b4bd7

module
public import Definitions.hex_0b.hex_e7.Def_Erdos274_Arithmetic_Efficiency
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.FieldTheory.Finite.Basic
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.PrimeOrder
open Finset
namespace Erdos274.PrimeOrder
theorem _root_.solution (p : ℕ) : piBelow p = mertensProd p.primesBelow := rfl
end Erdos274.PrimeOrder
