-- Prove2me | solution 1 for YM192Core.thm1_deg3_zero_subtraction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:42:48.704882+00:00
-- url     : https://prove2.me/submissions/721ef3dd-00e5-4992-8128-3bfa07c5850b

import Theorems.hex_94.hex_ae.Thm_YM192Core_add_assoc_c
import Theorems.hex_a5.hex_49.Thm_YM192Core_add_comm_c
import Theorems.hex_f5.hex_e5.Thm_YM192Core_left_distrib_c
import Theorems.hex_62.hex_20.Thm_YM192Core_mul_one_c
import Theorems.hex_cc.hex_47.Thm_YM192Core_one_mul_c
import Theorems.hex_51.hex_8c.Thm_YM192Core_right_distrib_c

open YM192Core

theorem solution (U1 U2 A1 B2 E3 : Nat) :
    let A0 : Nat := 1 + 2 * U1 + 3 * (U1 * U1)
    let B1 : Nat := 2 * U2
    (A0 + A1) * (1 + B1 + B2) * (1 + E3)
      = (A0 + B1)
        + A1
        + (2 * U1 + 3 * (U1 * U1) + A1) * B1
        + (A0 + A1) * B2
        + (A0 + A1) * (1 + B1 + B2) * E3 := by
  intro A0 B1
  let X := A0 + A1
  let Y := 2 * U1 + 3 * (U1 * U1) + A1
  have hX : X = 1 + Y :=
    calc (1 + 2 * U1 + 3 * (U1 * U1)) + A1
      _ = (1 + (2 * U1 + 3 * (U1 * U1))) + A1 := congrArg (· + A1) (add_assoc_c 1 (2 * U1) (3 * (U1 * U1)))
      _ = 1 + (2 * U1 + 3 * (U1 * U1) + A1) := add_assoc_c 1 (2 * U1 + 3 * (U1 * U1)) A1
  have hXB1 : X * B1 = B1 + Y * B1 :=
    calc X * B1
      _ = (1 + Y) * B1 := congrArg (· * B1) hX
      _ = 1 * B1 + Y * B1 := right_distrib_c 1 Y B1
      _ = B1 + Y * B1 := congrArg (· + Y * B1) (one_mul_c B1)
  have hCore : X * (1 + B1) = ((A0 + B1) + A1) + Y * B1 :=
    calc X * (1 + B1)
      _ = X * 1 + X * B1 := left_distrib_c X 1 B1
      _ = X + X * B1 := congrArg (· + X * B1) (mul_one_c X)
      _ = X + (B1 + Y * B1) := congrArg (X + ·) hXB1
      _ = (X + B1) + Y * B1 := (add_assoc_c X B1 (Y * B1)).symm
      _ = (A0 + (A1 + B1)) + Y * B1 := congrArg (· + Y * B1) (add_assoc_c A0 A1 B1)
      _ = (A0 + (B1 + A1)) + Y * B1 := congrArg (fun z => (A0 + z) + Y * B1) (add_comm_c A1 B1)
      _ = ((A0 + B1) + A1) + Y * B1 := congrArg (· + Y * B1) (add_assoc_c A0 B1 A1).symm
  have hMid : X * (1 + B1 + B2) = (((A0 + B1) + A1) + Y * B1) + X * B2 :=
    calc X * (1 + B1 + B2)
      _ = X * (1 + B1) + X * B2 := left_distrib_c X (1 + B1) B2
      _ = (((A0 + B1) + A1) + Y * B1) + X * B2 := congrArg (· + X * B2) hCore
  exact
    calc X * (1 + B1 + B2) * (1 + E3)
      _ = X * (1 + B1 + B2) * 1 + X * (1 + B1 + B2) * E3 := left_distrib_c (X * (1 + B1 + B2)) 1 E3
      _ = X * (1 + B1 + B2) + X * (1 + B1 + B2) * E3 := congrArg (· + X * (1 + B1 + B2) * E3) (mul_one_c _)
      _ = ((((A0 + B1) + A1) + Y * B1) + X * B2) + X * (1 + B1 + B2) * E3 := congrArg (· + X * (1 + B1 + B2) * E3) hMid
