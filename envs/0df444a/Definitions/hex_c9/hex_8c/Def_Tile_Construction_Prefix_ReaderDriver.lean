-- Prove2me | Definitions.hex_c9.hex_8c.Def_Tile_Construction_Prefix_ReaderDriver
-- name    : Tile_Construction_Prefix_ReaderDriver
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:10:51.831587+00:00
-- url     : https://prove2.me/theorems/c98c6a1b-f0e8-4194-9638-83f3d066cd69
-- title:
--   Tile.Construction.Prefix.ReaderDriver
-- statement:
--   The Q6SER and PROBE6 drivers, as emitted from the physical model.
--
--   Definition layer of module `Tile.Construction.Prefix.ReaderDriver` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/ReaderDriver.lean

/- GENERATED Q6SER / PROBE6 DRIVERS. DO NOT EDIT BY HAND. -/

import Mathlib.Data.List.Basic

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6serGen

/-- The 447 states of the Q6SER driver. -/
inductive QState where
  | q_A_1_0_p
  | q_A_1_0_p0
  | q_A_1_0_p00
  | q_A_1_0_p000
  | q_A_1_0_p0000
  | q_A_1_0_p00000
  | q_A_1_0_p00001
  | q_A_1_1_p
  | q_A_1_1_p0
  | q_A_1_1_p00
  | q_A_1_1_p000
  | q_A_1_1_p0000
  | q_A_1_1_p00000
  | q_A_1_1_p00001
  | q_A_10_0_p
  | q_A_10_0_p0
  | q_A_10_0_p00
  | q_A_10_0_p000
  | q_A_10_0_p0000
  | q_A_10_0_p00000
  | q_A_10_0_p00001
  | q_A_10_1_p
  | q_A_10_1_p0
  | q_A_10_1_p00
  | q_A_10_1_p000
  | q_A_10_1_p0000
  | q_A_10_1_p00000
  | q_A_10_1_p00001
  | q_A_11_0_p
  | q_A_11_0_p0
  | q_A_11_0_p00
  | q_A_11_0_p000
  | q_A_11_0_p0000
  | q_A_11_0_p00000
  | q_A_11_0_p00001
  | q_A_11_1_p
  | q_A_11_1_p0
  | q_A_11_1_p00
  | q_A_11_1_p000
  | q_A_11_1_p0000
  | q_A_11_1_p00000
  | q_A_11_1_p00001
  | q_A_12_0_p
  | q_A_12_0_p0
  | q_A_12_0_p00
  | q_A_12_0_p000
  | q_A_12_0_p0000
  | q_A_12_0_p00000
  | q_A_12_0_p00001
  | q_A_12_1_p
  | q_A_12_1_p0
  | q_A_12_1_p00
  | q_A_12_1_p000
  | q_A_12_1_p0000
  | q_A_12_1_p00000
  | q_A_12_1_p00001
  | q_A_13_0_p
  | q_A_13_0_p0
  | q_A_13_0_p00
  | q_A_13_0_p000
  | q_A_13_0_p0000
  | q_A_13_0_p00000
  | q_A_13_0_p00001
  | q_A_13_1_p
  | q_A_13_1_p0
  | q_A_13_1_p00
  | q_A_13_1_p000
  | q_A_13_1_p0000
  | q_A_13_1_p00000
  | q_A_13_1_p00001
  | q_A_14_0_p
  | q_A_14_0_p0
  | q_A_14_0_p00
  | q_A_14_0_p000
  | q_A_14_0_p0000
  | q_A_14_0_p00000
  | q_A_14_0_p00001
  | q_A_14_1_p
  | q_A_14_1_p0
  | q_A_14_1_p00
  | q_A_14_1_p000
  | q_A_14_1_p0000
  | q_A_14_1_p00000
  | q_A_14_1_p00001
  | q_A_15_0_p
  | q_A_15_0_p0
  | q_A_15_0_p00
  | q_A_15_0_p000
  | q_A_15_0_p0000
  | q_A_15_0_p00000
  | q_A_15_0_p00001
  | q_A_15_1_p
  | q_A_15_1_p0
  | q_A_15_1_p00
  | q_A_15_1_p000
  | q_A_15_1_p0000
  | q_A_15_1_p00000
  | q_A_15_1_p00001
  | q_A_2_0_p
  | q_A_2_0_p0
  | q_A_2_0_p00
  | q_A_2_0_p000
  | q_A_2_0_p0000
  | q_A_2_0_p00000
  | q_A_2_0_p00001
  | q_A_2_1_p
  | q_A_2_1_p0
  | q_A_2_1_p00
  | q_A_2_1_p000
  | q_A_2_1_p0000
  | q_A_2_1_p00000
  | q_A_2_1_p00001
  | q_A_3_0_p
  | q_A_3_0_p0
  | q_A_3_0_p00
  | q_A_3_0_p000
  | q_A_3_0_p0000
  | q_A_3_0_p00000
  | q_A_3_0_p00001
  | q_A_3_1_p
  | q_A_3_1_p0
  | q_A_3_1_p00
  | q_A_3_1_p000
  | q_A_3_1_p0000
  | q_A_3_1_p00000
  | q_A_3_1_p00001
  | q_A_4_0_p
  | q_A_4_0_p0
  | q_A_4_0_p00
  | q_A_4_0_p000
  | q_A_4_0_p0000
  | q_A_4_0_p00000
  | q_A_4_0_p00001
  | q_A_4_1_p
  | q_A_4_1_p0
  | q_A_4_1_p00
  | q_A_4_1_p000
  | q_A_4_1_p0000
  | q_A_4_1_p00000
  | q_A_4_1_p00001
  | q_A_5_0_p
  | q_A_5_0_p0
  | q_A_5_0_p00
  | q_A_5_0_p000
  | q_A_5_0_p0000
  | q_A_5_0_p00000
  | q_A_5_0_p00001
  | q_A_5_1_p
  | q_A_5_1_p0
  | q_A_5_1_p00
  | q_A_5_1_p000
  | q_A_5_1_p0000
  | q_A_5_1_p00000
  | q_A_5_1_p00001
  | q_A_6_0_p
  | q_A_6_0_p0
  | q_A_6_0_p00
  | q_A_6_0_p000
  | q_A_6_0_p0000
  | q_A_6_0_p00000
  | q_A_6_0_p00001
  | q_A_6_1_p
  | q_A_6_1_p0
  | q_A_6_1_p00
  | q_A_6_1_p000
  | q_A_6_1_p0000
  | q_A_6_1_p00000
  | q_A_6_1_p00001
  | q_A_7_0_p
  | q_A_7_0_p0
  | q_A_7_0_p00
  | q_A_7_0_p000
  | q_A_7_0_p0000
  | q_A_7_0_p00000
  | q_A_7_0_p00001
  | q_A_7_1_p
  | q_A_7_1_p0
  | q_A_7_1_p00
  | q_A_7_1_p000
  | q_A_7_1_p0000
  | q_A_7_1_p00000
  | q_A_7_1_p00001
  | q_A_8_0_p
  | q_A_8_0_p0
  | q_A_8_0_p00
  | q_A_8_0_p000
  | q_A_8_0_p0000
  | q_A_8_0_p00000
  | q_A_8_0_p00001
  | q_A_8_1_p
  | q_A_8_1_p0
  | q_A_8_1_p00
  | q_A_8_1_p000
  | q_A_8_1_p0000
  | q_A_8_1_p00000
  | q_A_8_1_p00001
  | q_A_9_0_p
  | q_A_9_0_p0
  | q_A_9_0_p00
  | q_A_9_0_p000
  | q_A_9_0_p0000
  | q_A_9_0_p00000
  | q_A_9_0_p00001
  | q_A_9_1_p
  | q_A_9_1_p0
  | q_A_9_1_p00
  | q_A_9_1_p000
  | q_A_9_1_p0000
  | q_A_9_1_p00000
  | q_A_9_1_p00001
  | q_B_1_0_p
  | q_B_1_0_p0
  | q_B_1_0_p00
  | q_B_1_0_p000
  | q_B_1_0_p0000
  | q_B_1_0_p00000
  | q_B_1_0_p00001
  | q_B_1_0_p0001
  | q_B_1_0_p00010
  | q_B_1_0_p00011
  | q_B_10_0_p
  | q_B_10_0_p0
  | q_B_10_0_p00
  | q_B_10_0_p000
  | q_B_10_0_p0000
  | q_B_10_0_p00000
  | q_B_10_0_p00001
  | q_B_10_0_p0001
  | q_B_10_0_p00010
  | q_B_10_0_p00011
  | q_B_11_0_p
  | q_B_11_0_p0
  | q_B_11_0_p00
  | q_B_11_0_p000
  | q_B_11_0_p0000
  | q_B_11_0_p00000
  | q_B_11_0_p00001
  | q_B_11_0_p0001
  | q_B_11_0_p00010
  | q_B_11_0_p00011
  | q_B_12_0_p
  | q_B_12_0_p0
  | q_B_12_0_p00
  | q_B_12_0_p000
  | q_B_12_0_p0000
  | q_B_12_0_p00000
  | q_B_12_0_p00001
  | q_B_12_0_p0001
  | q_B_12_0_p00010
  | q_B_12_0_p00011
  | q_B_13_0_p
  | q_B_13_0_p0
  | q_B_13_0_p00
  | q_B_13_0_p000
  | q_B_13_0_p0000
  | q_B_13_0_p00000
  | q_B_13_0_p00001
  | q_B_13_0_p0001
  | q_B_13_0_p00010
  | q_B_13_0_p00011
  | q_B_14_0_p
  | q_B_14_0_p0
  | q_B_14_0_p00
  | q_B_14_0_p000
  | q_B_14_0_p0000
  | q_B_14_0_p00000
  | q_B_14_0_p00001
  | q_B_14_0_p0001
  | q_B_14_0_p00010
  | q_B_14_0_p00011
  | q_B_15_0_p
  | q_B_15_0_p0
  | q_B_15_0_p00
  | q_B_15_0_p000
  | q_B_15_0_p0000
  | q_B_15_0_p00000
  | q_B_15_0_p00001
  | q_B_15_0_p0001
  | q_B_15_0_p00010
  | q_B_2_0_p
  | q_B_2_0_p0
  | q_B_2_0_p00
  | q_B_2_0_p000
  | q_B_2_0_p0000
  | q_B_2_0_p00000
  | q_B_2_0_p00001
  | q_B_2_0_p0001
  | q_B_2_0_p00010
  | q_B_2_0_p00011
  | q_B_3_0_p
  | q_B_3_0_p0
  | q_B_3_0_p00
  | q_B_3_0_p000
  | q_B_3_0_p0000
  | q_B_3_0_p00000
  | q_B_3_0_p00001
  | q_B_3_0_p0001
  | q_B_3_0_p00010
  | q_B_3_0_p00011
  | q_B_4_0_p
  | q_B_4_0_p0
  | q_B_4_0_p00
  | q_B_4_0_p000
  | q_B_4_0_p0000
  | q_B_4_0_p00000
  | q_B_4_0_p00001
  | q_B_4_0_p0001
  | q_B_4_0_p00010
  | q_B_4_0_p00011
  | q_B_5_0_p
  | q_B_5_0_p0
  | q_B_5_0_p00
  | q_B_5_0_p000
  | q_B_5_0_p0000
  | q_B_5_0_p00000
  | q_B_5_0_p00001
  | q_B_5_0_p0001
  | q_B_5_0_p00010
  | q_B_5_0_p00011
  | q_B_6_0_p
  | q_B_6_0_p0
  | q_B_6_0_p00
  | q_B_6_0_p000
  | q_B_6_0_p0000
  | q_B_6_0_p00000
  | q_B_6_0_p00001
  | q_B_6_0_p0001
  | q_B_6_0_p00010
  | q_B_6_0_p00011
  | q_B_7_0_p
  | q_B_7_0_p0
  | q_B_7_0_p00
  | q_B_7_0_p000
  | q_B_7_0_p0000
  | q_B_7_0_p00000
  | q_B_7_0_p00001
  | q_B_7_0_p0001
  | q_B_7_0_p00010
  | q_B_7_0_p00011
  | q_B_8_0_p
  | q_B_8_0_p0
  | q_B_8_0_p00
  | q_B_8_0_p000
  | q_B_8_0_p0000
  | q_B_8_0_p00000
  | q_B_8_0_p00001
  | q_B_8_0_p0001
  | q_B_8_0_p00010
  | q_B_8_0_p00011
  | q_B_9_0_p
  | q_B_9_0_p0
  | q_B_9_0_p00
  | q_B_9_0_p000
  | q_B_9_0_p0000
  | q_B_9_0_p00000
  | q_B_9_0_p00001
  | q_B_9_0_p0001
  | q_B_9_0_p00010
  | q_B_9_0_p00011
  | q_BAD
  | q_BODY_15_0_p
  | q_BODY_15_0_p0
  | q_BODY_15_0_p00
  | q_BODY_15_0_p000
  | q_BODY_15_0_p0001
  | q_BODY_15_0_p00010
  | q_BODY_15_0_p001
  | q_BODY_15_0_p0011
  | q_BODY_15_0_p00110
  | q_BODY_15_0_p00111
  | q_BODY_15_0_p01
  | q_BODY_15_0_p010
  | q_BODY_15_0_p0100
  | q_BODY_15_0_p01000
  | q_BODY_15_0_p01001
  | q_BODY_15_0_p0101
  | q_BODY_15_0_p01010
  | q_BODY_15_0_p01011
  | q_BODY_15_0_p1
  | q_BODY_15_0_p10
  | q_BODY_15_0_p100
  | q_BODY_15_0_p1000
  | q_BODY_15_0_p10000
  | q_BODY_15_0_p10001
  | q_BODY_15_0_p1001
  | q_BODY_15_0_p10010
  | q_BODY_15_0_p10011
  | q_BODY_15_0_p101
  | q_BODY_15_0_p1010
  | q_BODY_15_0_p10100
  | q_BODY_15_0_p10101
  | q_BODY_15_0_p1011
  | q_BODY_15_0_p10110
  | q_BODY_15_0_p10111
  | q_BODY_15_0_p11
  | q_BODY_15_0_p110
  | q_BODY_15_0_p1100
  | q_BODY_15_0_p11000
  | q_BODY_15_0_p11001
  | q_BODY_15_0_p1101
  | q_BODY_15_0_p11010
  | q_BODY_15_0_p11011
  | q_BODY_15_0_p111
  | q_BODY_15_0_p1110
  | q_BODY_15_0_p11100
  | q_BODY_15_0_p11101
  | q_BODY_15_0_p1111
  | q_BODY_15_0_p11110
  | q_BODY_15_0_p11111
  | q_D0_0_0_p
  | q_D0_0_0_p0
  | q_D0_0_0_p01
  | q_D0_0_0_p010
  | q_D0_0_0_p0101
  | q_D0_0_0_p01010
  | q_D0_0_0_p01011
  | q_D1_0_0_p
  | q_D1_0_0_p0
  | q_D1_0_0_p01
  | q_D1_0_0_p010
  | q_D1_0_0_p0101
  | q_D1_0_0_p01010
  | q_D1_0_0_p01011
  | q_DONE_15_0_p
  | q_E_15_0_p
  | q_E_15_0_p0
  | q_E_15_0_p00
  | q_E_15_0_p001
  | q_E_15_0_p0010
  | q_E_15_0_p00100
  | q_HEAD
  | q_MARK_0_0_p
  | q_MARK_0_0_p0
  | q_MARK_0_0_p00
  | q_MARK_0_0_p000
  | q_MARK_0_0_p0001
  | q_MARK_0_0_p00010
  | q_MARK_0_0_p00011
  | q_P_15_0_p
  | q_P_15_0_p0
  | q_P_15_0_p00
  | q_P_15_0_p000
  | q_P_15_0_p0000
  | q_P_15_0_p00000
  | q_P_15_0_p00001
  | q_P_15_0_p0001
  | q_P_15_0_p00010
  deriving DecidableEq, Repr

/-- One bit-level Q6SER step: `(written bit, next state)`. -/
def qdelta : QState → Bool → Bool × QState
  | .q_A_1_0_p, false => (false, .q_A_1_0_p0)
  | .q_A_1_0_p, true => (true, .q_BAD)
  | .q_A_1_0_p0, false => (false, .q_A_1_0_p00)
  | .q_A_1_0_p0, true => (true, .q_BAD)
  | .q_A_1_0_p00, false => (false, .q_A_1_0_p000)
  | .q_A_1_0_p00, true => (true, .q_BAD)
  | .q_A_1_0_p000, false => (false, .q_A_1_0_p0000)
  | .q_A_1_0_p000, true => (true, .q_BAD)
  | .q_A_1_0_p0000, false => (false, .q_A_1_0_p00000)
  | .q_A_1_0_p0000, true => (false, .q_A_1_0_p00001)
  | .q_A_1_0_p00000, false => (false, .q_B_1_0_p)
  | .q_A_1_0_p00000, true => (true, .q_BAD)
  | .q_A_1_0_p00001, false => (false, .q_B_1_0_p)
  | .q_A_1_0_p00001, true => (true, .q_BAD)
  | .q_A_1_1_p, false => (false, .q_A_1_1_p0)
  | .q_A_1_1_p, true => (true, .q_BAD)
  | .q_A_1_1_p0, false => (false, .q_A_1_1_p00)
  | .q_A_1_1_p0, true => (true, .q_BAD)
  | .q_A_1_1_p00, false => (false, .q_A_1_1_p000)
  | .q_A_1_1_p00, true => (true, .q_BAD)
  | .q_A_1_1_p000, false => (false, .q_A_1_1_p0000)
  | .q_A_1_1_p000, true => (true, .q_BAD)
  | .q_A_1_1_p0000, false => (true, .q_A_1_1_p00000)
  | .q_A_1_1_p0000, true => (true, .q_A_1_1_p00001)
  | .q_A_1_1_p00000, false => (false, .q_B_1_0_p)
  | .q_A_1_1_p00000, true => (true, .q_BAD)
  | .q_A_1_1_p00001, false => (false, .q_B_1_0_p)
  | .q_A_1_1_p00001, true => (true, .q_BAD)
  | .q_A_10_0_p, false => (false, .q_A_10_0_p0)
  | .q_A_10_0_p, true => (true, .q_BAD)
  | .q_A_10_0_p0, false => (false, .q_A_10_0_p00)
  | .q_A_10_0_p0, true => (true, .q_BAD)
  | .q_A_10_0_p00, false => (false, .q_A_10_0_p000)
  | .q_A_10_0_p00, true => (true, .q_BAD)
  | .q_A_10_0_p000, false => (false, .q_A_10_0_p0000)
  | .q_A_10_0_p000, true => (true, .q_BAD)
  | .q_A_10_0_p0000, false => (false, .q_A_10_0_p00000)
  | .q_A_10_0_p0000, true => (false, .q_A_10_0_p00001)
  | .q_A_10_0_p00000, false => (false, .q_B_10_0_p)
  | .q_A_10_0_p00000, true => (true, .q_BAD)
  | .q_A_10_0_p00001, false => (false, .q_B_10_0_p)
  | .q_A_10_0_p00001, true => (true, .q_BAD)
  | .q_A_10_1_p, false => (false, .q_A_10_1_p0)
  | .q_A_10_1_p, true => (true, .q_BAD)
  | .q_A_10_1_p0, false => (false, .q_A_10_1_p00)
  | .q_A_10_1_p0, true => (true, .q_BAD)
  | .q_A_10_1_p00, false => (false, .q_A_10_1_p000)
  | .q_A_10_1_p00, true => (true, .q_BAD)
  | .q_A_10_1_p000, false => (false, .q_A_10_1_p0000)
  | .q_A_10_1_p000, true => (true, .q_BAD)
  | .q_A_10_1_p0000, false => (true, .q_A_10_1_p00000)
  | .q_A_10_1_p0000, true => (true, .q_A_10_1_p00001)
  | .q_A_10_1_p00000, false => (false, .q_B_10_0_p)
  | .q_A_10_1_p00000, true => (true, .q_BAD)
  | .q_A_10_1_p00001, false => (false, .q_B_10_0_p)
  | .q_A_10_1_p00001, true => (true, .q_BAD)
  | .q_A_11_0_p, false => (false, .q_A_11_0_p0)
  | .q_A_11_0_p, true => (true, .q_BAD)
  | .q_A_11_0_p0, false => (false, .q_A_11_0_p00)
  | .q_A_11_0_p0, true => (true, .q_BAD)
  | .q_A_11_0_p00, false => (false, .q_A_11_0_p000)
  | .q_A_11_0_p00, true => (true, .q_BAD)
  | .q_A_11_0_p000, false => (false, .q_A_11_0_p0000)
  | .q_A_11_0_p000, true => (true, .q_BAD)
  | .q_A_11_0_p0000, false => (false, .q_A_11_0_p00000)
  | .q_A_11_0_p0000, true => (false, .q_A_11_0_p00001)
  | .q_A_11_0_p00000, false => (false, .q_B_11_0_p)
  | .q_A_11_0_p00000, true => (true, .q_BAD)
  | .q_A_11_0_p00001, false => (false, .q_B_11_0_p)
  | .q_A_11_0_p00001, true => (true, .q_BAD)
  | .q_A_11_1_p, false => (false, .q_A_11_1_p0)
  | .q_A_11_1_p, true => (true, .q_BAD)
  | .q_A_11_1_p0, false => (false, .q_A_11_1_p00)
  | .q_A_11_1_p0, true => (true, .q_BAD)
  | .q_A_11_1_p00, false => (false, .q_A_11_1_p000)
  | .q_A_11_1_p00, true => (true, .q_BAD)
  | .q_A_11_1_p000, false => (false, .q_A_11_1_p0000)
  | .q_A_11_1_p000, true => (true, .q_BAD)
  | .q_A_11_1_p0000, false => (true, .q_A_11_1_p00000)
  | .q_A_11_1_p0000, true => (true, .q_A_11_1_p00001)
  | .q_A_11_1_p00000, false => (false, .q_B_11_0_p)
  | .q_A_11_1_p00000, true => (true, .q_BAD)
  | .q_A_11_1_p00001, false => (false, .q_B_11_0_p)
  | .q_A_11_1_p00001, true => (true, .q_BAD)
  | .q_A_12_0_p, false => (false, .q_A_12_0_p0)
  | .q_A_12_0_p, true => (true, .q_BAD)
  | .q_A_12_0_p0, false => (false, .q_A_12_0_p00)
  | .q_A_12_0_p0, true => (true, .q_BAD)
  | .q_A_12_0_p00, false => (false, .q_A_12_0_p000)
  | .q_A_12_0_p00, true => (true, .q_BAD)
  | .q_A_12_0_p000, false => (false, .q_A_12_0_p0000)
  | .q_A_12_0_p000, true => (true, .q_BAD)
  | .q_A_12_0_p0000, false => (false, .q_A_12_0_p00000)
  | .q_A_12_0_p0000, true => (false, .q_A_12_0_p00001)
  | .q_A_12_0_p00000, false => (false, .q_B_12_0_p)
  | .q_A_12_0_p00000, true => (true, .q_BAD)
  | .q_A_12_0_p00001, false => (false, .q_B_12_0_p)
  | .q_A_12_0_p00001, true => (true, .q_BAD)
  | .q_A_12_1_p, false => (false, .q_A_12_1_p0)
  | .q_A_12_1_p, true => (true, .q_BAD)
  | .q_A_12_1_p0, false => (false, .q_A_12_1_p00)
  | .q_A_12_1_p0, true => (true, .q_BAD)
  | .q_A_12_1_p00, false => (false, .q_A_12_1_p000)
  | .q_A_12_1_p00, true => (true, .q_BAD)
  | .q_A_12_1_p000, false => (false, .q_A_12_1_p0000)
  | .q_A_12_1_p000, true => (true, .q_BAD)
  | .q_A_12_1_p0000, false => (true, .q_A_12_1_p00000)
  | .q_A_12_1_p0000, true => (true, .q_A_12_1_p00001)
  | .q_A_12_1_p00000, false => (false, .q_B_12_0_p)
  | .q_A_12_1_p00000, true => (true, .q_BAD)
  | .q_A_12_1_p00001, false => (false, .q_B_12_0_p)
  | .q_A_12_1_p00001, true => (true, .q_BAD)
  | .q_A_13_0_p, false => (false, .q_A_13_0_p0)
  | .q_A_13_0_p, true => (true, .q_BAD)
  | .q_A_13_0_p0, false => (false, .q_A_13_0_p00)
  | .q_A_13_0_p0, true => (true, .q_BAD)
  | .q_A_13_0_p00, false => (false, .q_A_13_0_p000)
  | .q_A_13_0_p00, true => (true, .q_BAD)
  | .q_A_13_0_p000, false => (false, .q_A_13_0_p0000)
  | .q_A_13_0_p000, true => (true, .q_BAD)
  | .q_A_13_0_p0000, false => (false, .q_A_13_0_p00000)
  | .q_A_13_0_p0000, true => (false, .q_A_13_0_p00001)
  | .q_A_13_0_p00000, false => (false, .q_B_13_0_p)
  | .q_A_13_0_p00000, true => (true, .q_BAD)
  | .q_A_13_0_p00001, false => (false, .q_B_13_0_p)
  | .q_A_13_0_p00001, true => (true, .q_BAD)
  | .q_A_13_1_p, false => (false, .q_A_13_1_p0)
  | .q_A_13_1_p, true => (true, .q_BAD)
  | .q_A_13_1_p0, false => (false, .q_A_13_1_p00)
  | .q_A_13_1_p0, true => (true, .q_BAD)
  | .q_A_13_1_p00, false => (false, .q_A_13_1_p000)
  | .q_A_13_1_p00, true => (true, .q_BAD)
  | .q_A_13_1_p000, false => (false, .q_A_13_1_p0000)
  | .q_A_13_1_p000, true => (true, .q_BAD)
  | .q_A_13_1_p0000, false => (true, .q_A_13_1_p00000)
  | .q_A_13_1_p0000, true => (true, .q_A_13_1_p00001)
  | .q_A_13_1_p00000, false => (false, .q_B_13_0_p)
  | .q_A_13_1_p00000, true => (true, .q_BAD)
  | .q_A_13_1_p00001, false => (false, .q_B_13_0_p)
  | .q_A_13_1_p00001, true => (true, .q_BAD)
  | .q_A_14_0_p, false => (false, .q_A_14_0_p0)
  | .q_A_14_0_p, true => (true, .q_BAD)
  | .q_A_14_0_p0, false => (false, .q_A_14_0_p00)
  | .q_A_14_0_p0, true => (true, .q_BAD)
  | .q_A_14_0_p00, false => (false, .q_A_14_0_p000)
  | .q_A_14_0_p00, true => (true, .q_BAD)
  | .q_A_14_0_p000, false => (false, .q_A_14_0_p0000)
  | .q_A_14_0_p000, true => (true, .q_BAD)
  | .q_A_14_0_p0000, false => (false, .q_A_14_0_p00000)
  | .q_A_14_0_p0000, true => (false, .q_A_14_0_p00001)
  | .q_A_14_0_p00000, false => (false, .q_B_14_0_p)
  | .q_A_14_0_p00000, true => (true, .q_BAD)
  | .q_A_14_0_p00001, false => (false, .q_B_14_0_p)
  | .q_A_14_0_p00001, true => (true, .q_BAD)
  | .q_A_14_1_p, false => (false, .q_A_14_1_p0)
  | .q_A_14_1_p, true => (true, .q_BAD)
  | .q_A_14_1_p0, false => (false, .q_A_14_1_p00)
  | .q_A_14_1_p0, true => (true, .q_BAD)
  | .q_A_14_1_p00, false => (false, .q_A_14_1_p000)
  | .q_A_14_1_p00, true => (true, .q_BAD)
  | .q_A_14_1_p000, false => (false, .q_A_14_1_p0000)
  | .q_A_14_1_p000, true => (true, .q_BAD)
  | .q_A_14_1_p0000, false => (true, .q_A_14_1_p00000)
  | .q_A_14_1_p0000, true => (true, .q_A_14_1_p00001)
  | .q_A_14_1_p00000, false => (false, .q_B_14_0_p)
  | .q_A_14_1_p00000, true => (true, .q_BAD)
  | .q_A_14_1_p00001, false => (false, .q_B_14_0_p)
  | .q_A_14_1_p00001, true => (true, .q_BAD)
  | .q_A_15_0_p, false => (false, .q_A_15_0_p0)
  | .q_A_15_0_p, true => (true, .q_BAD)
  | .q_A_15_0_p0, false => (false, .q_A_15_0_p00)
  | .q_A_15_0_p0, true => (true, .q_BAD)
  | .q_A_15_0_p00, false => (false, .q_A_15_0_p000)
  | .q_A_15_0_p00, true => (true, .q_BAD)
  | .q_A_15_0_p000, false => (false, .q_A_15_0_p0000)
  | .q_A_15_0_p000, true => (true, .q_BAD)
  | .q_A_15_0_p0000, false => (false, .q_A_15_0_p00000)
  | .q_A_15_0_p0000, true => (false, .q_A_15_0_p00001)
  | .q_A_15_0_p00000, false => (false, .q_B_15_0_p)
  | .q_A_15_0_p00000, true => (true, .q_BAD)
  | .q_A_15_0_p00001, false => (false, .q_B_15_0_p)
  | .q_A_15_0_p00001, true => (true, .q_BAD)
  | .q_A_15_1_p, false => (false, .q_A_15_1_p0)
  | .q_A_15_1_p, true => (true, .q_BAD)
  | .q_A_15_1_p0, false => (false, .q_A_15_1_p00)
  | .q_A_15_1_p0, true => (true, .q_BAD)
  | .q_A_15_1_p00, false => (false, .q_A_15_1_p000)
  | .q_A_15_1_p00, true => (true, .q_BAD)
  | .q_A_15_1_p000, false => (false, .q_A_15_1_p0000)
  | .q_A_15_1_p000, true => (true, .q_BAD)
  | .q_A_15_1_p0000, false => (true, .q_A_15_1_p00000)
  | .q_A_15_1_p0000, true => (true, .q_A_15_1_p00001)
  | .q_A_15_1_p00000, false => (false, .q_B_15_0_p)
  | .q_A_15_1_p00000, true => (true, .q_BAD)
  | .q_A_15_1_p00001, false => (false, .q_B_15_0_p)
  | .q_A_15_1_p00001, true => (true, .q_BAD)
  | .q_A_2_0_p, false => (false, .q_A_2_0_p0)
  | .q_A_2_0_p, true => (true, .q_BAD)
  | .q_A_2_0_p0, false => (false, .q_A_2_0_p00)
  | .q_A_2_0_p0, true => (true, .q_BAD)
  | .q_A_2_0_p00, false => (false, .q_A_2_0_p000)
  | .q_A_2_0_p00, true => (true, .q_BAD)
  | .q_A_2_0_p000, false => (false, .q_A_2_0_p0000)
  | .q_A_2_0_p000, true => (true, .q_BAD)
  | .q_A_2_0_p0000, false => (false, .q_A_2_0_p00000)
  | .q_A_2_0_p0000, true => (false, .q_A_2_0_p00001)
  | .q_A_2_0_p00000, false => (false, .q_B_2_0_p)
  | .q_A_2_0_p00000, true => (true, .q_BAD)
  | .q_A_2_0_p00001, false => (false, .q_B_2_0_p)
  | .q_A_2_0_p00001, true => (true, .q_BAD)
  | .q_A_2_1_p, false => (false, .q_A_2_1_p0)
  | .q_A_2_1_p, true => (true, .q_BAD)
  | .q_A_2_1_p0, false => (false, .q_A_2_1_p00)
  | .q_A_2_1_p0, true => (true, .q_BAD)
  | .q_A_2_1_p00, false => (false, .q_A_2_1_p000)
  | .q_A_2_1_p00, true => (true, .q_BAD)
  | .q_A_2_1_p000, false => (false, .q_A_2_1_p0000)
  | .q_A_2_1_p000, true => (true, .q_BAD)
  | .q_A_2_1_p0000, false => (true, .q_A_2_1_p00000)
  | .q_A_2_1_p0000, true => (true, .q_A_2_1_p00001)
  | .q_A_2_1_p00000, false => (false, .q_B_2_0_p)
  | .q_A_2_1_p00000, true => (true, .q_BAD)
  | .q_A_2_1_p00001, false => (false, .q_B_2_0_p)
  | .q_A_2_1_p00001, true => (true, .q_BAD)
  | .q_A_3_0_p, false => (false, .q_A_3_0_p0)
  | .q_A_3_0_p, true => (true, .q_BAD)
  | .q_A_3_0_p0, false => (false, .q_A_3_0_p00)
  | .q_A_3_0_p0, true => (true, .q_BAD)
  | .q_A_3_0_p00, false => (false, .q_A_3_0_p000)
  | .q_A_3_0_p00, true => (true, .q_BAD)
  | .q_A_3_0_p000, false => (false, .q_A_3_0_p0000)
  | .q_A_3_0_p000, true => (true, .q_BAD)
  | .q_A_3_0_p0000, false => (false, .q_A_3_0_p00000)
  | .q_A_3_0_p0000, true => (false, .q_A_3_0_p00001)
  | .q_A_3_0_p00000, false => (false, .q_B_3_0_p)
  | .q_A_3_0_p00000, true => (true, .q_BAD)
  | .q_A_3_0_p00001, false => (false, .q_B_3_0_p)
  | .q_A_3_0_p00001, true => (true, .q_BAD)
  | .q_A_3_1_p, false => (false, .q_A_3_1_p0)
  | .q_A_3_1_p, true => (true, .q_BAD)
  | .q_A_3_1_p0, false => (false, .q_A_3_1_p00)
  | .q_A_3_1_p0, true => (true, .q_BAD)
  | .q_A_3_1_p00, false => (false, .q_A_3_1_p000)
  | .q_A_3_1_p00, true => (true, .q_BAD)
  | .q_A_3_1_p000, false => (false, .q_A_3_1_p0000)
  | .q_A_3_1_p000, true => (true, .q_BAD)
  | .q_A_3_1_p0000, false => (true, .q_A_3_1_p00000)
  | .q_A_3_1_p0000, true => (true, .q_A_3_1_p00001)
  | .q_A_3_1_p00000, false => (false, .q_B_3_0_p)
  | .q_A_3_1_p00000, true => (true, .q_BAD)
  | .q_A_3_1_p00001, false => (false, .q_B_3_0_p)
  | .q_A_3_1_p00001, true => (true, .q_BAD)
  | .q_A_4_0_p, false => (false, .q_A_4_0_p0)
  | .q_A_4_0_p, true => (true, .q_BAD)
  | .q_A_4_0_p0, false => (false, .q_A_4_0_p00)
  | .q_A_4_0_p0, true => (true, .q_BAD)
  | .q_A_4_0_p00, false => (false, .q_A_4_0_p000)
  | .q_A_4_0_p00, true => (true, .q_BAD)
  | .q_A_4_0_p000, false => (false, .q_A_4_0_p0000)
  | .q_A_4_0_p000, true => (true, .q_BAD)
  | .q_A_4_0_p0000, false => (false, .q_A_4_0_p00000)
  | .q_A_4_0_p0000, true => (false, .q_A_4_0_p00001)
  | .q_A_4_0_p00000, false => (false, .q_B_4_0_p)
  | .q_A_4_0_p00000, true => (true, .q_BAD)
  | .q_A_4_0_p00001, false => (false, .q_B_4_0_p)
  | .q_A_4_0_p00001, true => (true, .q_BAD)
  | .q_A_4_1_p, false => (false, .q_A_4_1_p0)
  | .q_A_4_1_p, true => (true, .q_BAD)
  | .q_A_4_1_p0, false => (false, .q_A_4_1_p00)
  | .q_A_4_1_p0, true => (true, .q_BAD)
  | .q_A_4_1_p00, false => (false, .q_A_4_1_p000)
  | .q_A_4_1_p00, true => (true, .q_BAD)
  | .q_A_4_1_p000, false => (false, .q_A_4_1_p0000)
  | .q_A_4_1_p000, true => (true, .q_BAD)
  | .q_A_4_1_p0000, false => (true, .q_A_4_1_p00000)
  | .q_A_4_1_p0000, true => (true, .q_A_4_1_p00001)
  | .q_A_4_1_p00000, false => (false, .q_B_4_0_p)
  | .q_A_4_1_p00000, true => (true, .q_BAD)
  | .q_A_4_1_p00001, false => (false, .q_B_4_0_p)
  | .q_A_4_1_p00001, true => (true, .q_BAD)
  | .q_A_5_0_p, false => (false, .q_A_5_0_p0)
  | .q_A_5_0_p, true => (true, .q_BAD)
  | .q_A_5_0_p0, false => (false, .q_A_5_0_p00)
  | .q_A_5_0_p0, true => (true, .q_BAD)
  | .q_A_5_0_p00, false => (false, .q_A_5_0_p000)
  | .q_A_5_0_p00, true => (true, .q_BAD)
  | .q_A_5_0_p000, false => (false, .q_A_5_0_p0000)
  | .q_A_5_0_p000, true => (true, .q_BAD)
  | .q_A_5_0_p0000, false => (false, .q_A_5_0_p00000)
  | .q_A_5_0_p0000, true => (false, .q_A_5_0_p00001)
  | .q_A_5_0_p00000, false => (false, .q_B_5_0_p)
  | .q_A_5_0_p00000, true => (true, .q_BAD)
  | .q_A_5_0_p00001, false => (false, .q_B_5_0_p)
  | .q_A_5_0_p00001, true => (true, .q_BAD)
  | .q_A_5_1_p, false => (false, .q_A_5_1_p0)
  | .q_A_5_1_p, true => (true, .q_BAD)
  | .q_A_5_1_p0, false => (false, .q_A_5_1_p00)
  | .q_A_5_1_p0, true => (true, .q_BAD)
  | .q_A_5_1_p00, false => (false, .q_A_5_1_p000)
  | .q_A_5_1_p00, true => (true, .q_BAD)
  | .q_A_5_1_p000, false => (false, .q_A_5_1_p0000)
  | .q_A_5_1_p000, true => (true, .q_BAD)
  | .q_A_5_1_p0000, false => (true, .q_A_5_1_p00000)
  | .q_A_5_1_p0000, true => (true, .q_A_5_1_p00001)
  | .q_A_5_1_p00000, false => (false, .q_B_5_0_p)
  | .q_A_5_1_p00000, true => (true, .q_BAD)
  | .q_A_5_1_p00001, false => (false, .q_B_5_0_p)
  | .q_A_5_1_p00001, true => (true, .q_BAD)
  | .q_A_6_0_p, false => (false, .q_A_6_0_p0)
  | .q_A_6_0_p, true => (true, .q_BAD)
  | .q_A_6_0_p0, false => (false, .q_A_6_0_p00)
  | .q_A_6_0_p0, true => (true, .q_BAD)
  | .q_A_6_0_p00, false => (false, .q_A_6_0_p000)
  | .q_A_6_0_p00, true => (true, .q_BAD)
  | .q_A_6_0_p000, false => (false, .q_A_6_0_p0000)
  | .q_A_6_0_p000, true => (true, .q_BAD)
  | .q_A_6_0_p0000, false => (false, .q_A_6_0_p00000)
  | .q_A_6_0_p0000, true => (false, .q_A_6_0_p00001)
  | .q_A_6_0_p00000, false => (false, .q_B_6_0_p)
  | .q_A_6_0_p00000, true => (true, .q_BAD)
  | .q_A_6_0_p00001, false => (false, .q_B_6_0_p)
  | .q_A_6_0_p00001, true => (true, .q_BAD)
  | .q_A_6_1_p, false => (false, .q_A_6_1_p0)
  | .q_A_6_1_p, true => (true, .q_BAD)
  | .q_A_6_1_p0, false => (false, .q_A_6_1_p00)
  | .q_A_6_1_p0, true => (true, .q_BAD)
  | .q_A_6_1_p00, false => (false, .q_A_6_1_p000)
  | .q_A_6_1_p00, true => (true, .q_BAD)
  | .q_A_6_1_p000, false => (false, .q_A_6_1_p0000)
  | .q_A_6_1_p000, true => (true, .q_BAD)
  | .q_A_6_1_p0000, false => (true, .q_A_6_1_p00000)
  | .q_A_6_1_p0000, true => (true, .q_A_6_1_p00001)
  | .q_A_6_1_p00000, false => (false, .q_B_6_0_p)
  | .q_A_6_1_p00000, true => (true, .q_BAD)
  | .q_A_6_1_p00001, false => (false, .q_B_6_0_p)
  | .q_A_6_1_p00001, true => (true, .q_BAD)
  | .q_A_7_0_p, false => (false, .q_A_7_0_p0)
  | .q_A_7_0_p, true => (true, .q_BAD)
  | .q_A_7_0_p0, false => (false, .q_A_7_0_p00)
  | .q_A_7_0_p0, true => (true, .q_BAD)
  | .q_A_7_0_p00, false => (false, .q_A_7_0_p000)
  | .q_A_7_0_p00, true => (true, .q_BAD)
  | .q_A_7_0_p000, false => (false, .q_A_7_0_p0000)
  | .q_A_7_0_p000, true => (true, .q_BAD)
  | .q_A_7_0_p0000, false => (false, .q_A_7_0_p00000)
  | .q_A_7_0_p0000, true => (false, .q_A_7_0_p00001)
  | .q_A_7_0_p00000, false => (false, .q_B_7_0_p)
  | .q_A_7_0_p00000, true => (true, .q_BAD)
  | .q_A_7_0_p00001, false => (false, .q_B_7_0_p)
  | .q_A_7_0_p00001, true => (true, .q_BAD)
  | .q_A_7_1_p, false => (false, .q_A_7_1_p0)
  | .q_A_7_1_p, true => (true, .q_BAD)
  | .q_A_7_1_p0, false => (false, .q_A_7_1_p00)
  | .q_A_7_1_p0, true => (true, .q_BAD)
  | .q_A_7_1_p00, false => (false, .q_A_7_1_p000)
  | .q_A_7_1_p00, true => (true, .q_BAD)
  | .q_A_7_1_p000, false => (false, .q_A_7_1_p0000)
  | .q_A_7_1_p000, true => (true, .q_BAD)
  | .q_A_7_1_p0000, false => (true, .q_A_7_1_p00000)
  | .q_A_7_1_p0000, true => (true, .q_A_7_1_p00001)
  | .q_A_7_1_p00000, false => (false, .q_B_7_0_p)
  | .q_A_7_1_p00000, true => (true, .q_BAD)
  | .q_A_7_1_p00001, false => (false, .q_B_7_0_p)
  | .q_A_7_1_p00001, true => (true, .q_BAD)
  | .q_A_8_0_p, false => (false, .q_A_8_0_p0)
  | .q_A_8_0_p, true => (true, .q_BAD)
  | .q_A_8_0_p0, false => (false, .q_A_8_0_p00)
  | .q_A_8_0_p0, true => (true, .q_BAD)
  | .q_A_8_0_p00, false => (false, .q_A_8_0_p000)
  | .q_A_8_0_p00, true => (true, .q_BAD)
  | .q_A_8_0_p000, false => (false, .q_A_8_0_p0000)
  | .q_A_8_0_p000, true => (true, .q_BAD)
  | .q_A_8_0_p0000, false => (false, .q_A_8_0_p00000)
  | .q_A_8_0_p0000, true => (false, .q_A_8_0_p00001)
  | .q_A_8_0_p00000, false => (false, .q_B_8_0_p)
  | .q_A_8_0_p00000, true => (true, .q_BAD)
  | .q_A_8_0_p00001, false => (false, .q_B_8_0_p)
  | .q_A_8_0_p00001, true => (true, .q_BAD)
  | .q_A_8_1_p, false => (false, .q_A_8_1_p0)
  | .q_A_8_1_p, true => (true, .q_BAD)
  | .q_A_8_1_p0, false => (false, .q_A_8_1_p00)
  | .q_A_8_1_p0, true => (true, .q_BAD)
  | .q_A_8_1_p00, false => (false, .q_A_8_1_p000)
  | .q_A_8_1_p00, true => (true, .q_BAD)
  | .q_A_8_1_p000, false => (false, .q_A_8_1_p0000)
  | .q_A_8_1_p000, true => (true, .q_BAD)
  | .q_A_8_1_p0000, false => (true, .q_A_8_1_p00000)
  | .q_A_8_1_p0000, true => (true, .q_A_8_1_p00001)
  | .q_A_8_1_p00000, false => (false, .q_B_8_0_p)
  | .q_A_8_1_p00000, true => (true, .q_BAD)
  | .q_A_8_1_p00001, false => (false, .q_B_8_0_p)
  | .q_A_8_1_p00001, true => (true, .q_BAD)
  | .q_A_9_0_p, false => (false, .q_A_9_0_p0)
  | .q_A_9_0_p, true => (true, .q_BAD)
  | .q_A_9_0_p0, false => (false, .q_A_9_0_p00)
  | .q_A_9_0_p0, true => (true, .q_BAD)
  | .q_A_9_0_p00, false => (false, .q_A_9_0_p000)
  | .q_A_9_0_p00, true => (true, .q_BAD)
  | .q_A_9_0_p000, false => (false, .q_A_9_0_p0000)
  | .q_A_9_0_p000, true => (true, .q_BAD)
  | .q_A_9_0_p0000, false => (false, .q_A_9_0_p00000)
  | .q_A_9_0_p0000, true => (false, .q_A_9_0_p00001)
  | .q_A_9_0_p00000, false => (false, .q_B_9_0_p)
  | .q_A_9_0_p00000, true => (true, .q_BAD)
  | .q_A_9_0_p00001, false => (false, .q_B_9_0_p)
  | .q_A_9_0_p00001, true => (true, .q_BAD)
  | .q_A_9_1_p, false => (false, .q_A_9_1_p0)
  | .q_A_9_1_p, true => (true, .q_BAD)
  | .q_A_9_1_p0, false => (false, .q_A_9_1_p00)
  | .q_A_9_1_p0, true => (true, .q_BAD)
  | .q_A_9_1_p00, false => (false, .q_A_9_1_p000)
  | .q_A_9_1_p00, true => (true, .q_BAD)
  | .q_A_9_1_p000, false => (false, .q_A_9_1_p0000)
  | .q_A_9_1_p000, true => (true, .q_BAD)
  | .q_A_9_1_p0000, false => (true, .q_A_9_1_p00000)
  | .q_A_9_1_p0000, true => (true, .q_A_9_1_p00001)
  | .q_A_9_1_p00000, false => (false, .q_B_9_0_p)
  | .q_A_9_1_p00000, true => (true, .q_BAD)
  | .q_A_9_1_p00001, false => (false, .q_B_9_0_p)
  | .q_A_9_1_p00001, true => (true, .q_BAD)
  | .q_B_1_0_p, false => (false, .q_B_1_0_p0)
  | .q_B_1_0_p, true => (true, .q_BAD)
  | .q_B_1_0_p0, false => (false, .q_B_1_0_p00)
  | .q_B_1_0_p0, true => (true, .q_BAD)
  | .q_B_1_0_p00, false => (false, .q_B_1_0_p000)
  | .q_B_1_0_p00, true => (true, .q_BAD)
  | .q_B_1_0_p000, false => (false, .q_B_1_0_p0000)
  | .q_B_1_0_p000, true => (true, .q_B_1_0_p0001)
  | .q_B_1_0_p0000, false => (false, .q_B_1_0_p00000)
  | .q_B_1_0_p0000, true => (true, .q_B_1_0_p00001)
  | .q_B_1_0_p00000, false => (false, .q_A_1_0_p)
  | .q_B_1_0_p00000, true => (true, .q_BAD)
  | .q_B_1_0_p00001, false => (false, .q_A_1_1_p)
  | .q_B_1_0_p00001, true => (true, .q_BAD)
  | .q_B_1_0_p0001, false => (false, .q_B_1_0_p00010)
  | .q_B_1_0_p0001, true => (false, .q_B_1_0_p00011)
  | .q_B_1_0_p00010, false => (false, .q_B_2_0_p)
  | .q_B_1_0_p00010, true => (true, .q_BAD)
  | .q_B_1_0_p00011, false => (false, .q_B_2_0_p)
  | .q_B_1_0_p00011, true => (true, .q_BAD)
  | .q_B_10_0_p, false => (false, .q_B_10_0_p0)
  | .q_B_10_0_p, true => (true, .q_BAD)
  | .q_B_10_0_p0, false => (false, .q_B_10_0_p00)
  | .q_B_10_0_p0, true => (true, .q_BAD)
  | .q_B_10_0_p00, false => (false, .q_B_10_0_p000)
  | .q_B_10_0_p00, true => (true, .q_BAD)
  | .q_B_10_0_p000, false => (false, .q_B_10_0_p0000)
  | .q_B_10_0_p000, true => (true, .q_B_10_0_p0001)
  | .q_B_10_0_p0000, false => (false, .q_B_10_0_p00000)
  | .q_B_10_0_p0000, true => (true, .q_B_10_0_p00001)
  | .q_B_10_0_p00000, false => (false, .q_A_10_0_p)
  | .q_B_10_0_p00000, true => (true, .q_BAD)
  | .q_B_10_0_p00001, false => (false, .q_A_10_1_p)
  | .q_B_10_0_p00001, true => (true, .q_BAD)
  | .q_B_10_0_p0001, false => (false, .q_B_10_0_p00010)
  | .q_B_10_0_p0001, true => (false, .q_B_10_0_p00011)
  | .q_B_10_0_p00010, false => (false, .q_B_11_0_p)
  | .q_B_10_0_p00010, true => (true, .q_BAD)
  | .q_B_10_0_p00011, false => (false, .q_B_11_0_p)
  | .q_B_10_0_p00011, true => (true, .q_BAD)
  | .q_B_11_0_p, false => (false, .q_B_11_0_p0)
  | .q_B_11_0_p, true => (true, .q_BAD)
  | .q_B_11_0_p0, false => (false, .q_B_11_0_p00)
  | .q_B_11_0_p0, true => (true, .q_BAD)
  | .q_B_11_0_p00, false => (false, .q_B_11_0_p000)
  | .q_B_11_0_p00, true => (true, .q_BAD)
  | .q_B_11_0_p000, false => (false, .q_B_11_0_p0000)
  | .q_B_11_0_p000, true => (true, .q_B_11_0_p0001)
  | .q_B_11_0_p0000, false => (false, .q_B_11_0_p00000)
  | .q_B_11_0_p0000, true => (true, .q_B_11_0_p00001)
  | .q_B_11_0_p00000, false => (false, .q_A_11_0_p)
  | .q_B_11_0_p00000, true => (true, .q_BAD)
  | .q_B_11_0_p00001, false => (false, .q_A_11_1_p)
  | .q_B_11_0_p00001, true => (true, .q_BAD)
  | .q_B_11_0_p0001, false => (false, .q_B_11_0_p00010)
  | .q_B_11_0_p0001, true => (false, .q_B_11_0_p00011)
  | .q_B_11_0_p00010, false => (false, .q_B_12_0_p)
  | .q_B_11_0_p00010, true => (true, .q_BAD)
  | .q_B_11_0_p00011, false => (false, .q_B_12_0_p)
  | .q_B_11_0_p00011, true => (true, .q_BAD)
  | .q_B_12_0_p, false => (false, .q_B_12_0_p0)
  | .q_B_12_0_p, true => (true, .q_BAD)
  | .q_B_12_0_p0, false => (false, .q_B_12_0_p00)
  | .q_B_12_0_p0, true => (true, .q_BAD)
  | .q_B_12_0_p00, false => (false, .q_B_12_0_p000)
  | .q_B_12_0_p00, true => (true, .q_BAD)
  | .q_B_12_0_p000, false => (false, .q_B_12_0_p0000)
  | .q_B_12_0_p000, true => (true, .q_B_12_0_p0001)
  | .q_B_12_0_p0000, false => (false, .q_B_12_0_p00000)
  | .q_B_12_0_p0000, true => (true, .q_B_12_0_p00001)
  | .q_B_12_0_p00000, false => (false, .q_A_12_0_p)
  | .q_B_12_0_p00000, true => (true, .q_BAD)
  | .q_B_12_0_p00001, false => (false, .q_A_12_1_p)
  | .q_B_12_0_p00001, true => (true, .q_BAD)
  | .q_B_12_0_p0001, false => (false, .q_B_12_0_p00010)
  | .q_B_12_0_p0001, true => (false, .q_B_12_0_p00011)
  | .q_B_12_0_p00010, false => (false, .q_B_13_0_p)
  | .q_B_12_0_p00010, true => (true, .q_BAD)
  | .q_B_12_0_p00011, false => (false, .q_B_13_0_p)
  | .q_B_12_0_p00011, true => (true, .q_BAD)
  | .q_B_13_0_p, false => (false, .q_B_13_0_p0)
  | .q_B_13_0_p, true => (true, .q_BAD)
  | .q_B_13_0_p0, false => (false, .q_B_13_0_p00)
  | .q_B_13_0_p0, true => (true, .q_BAD)
  | .q_B_13_0_p00, false => (false, .q_B_13_0_p000)
  | .q_B_13_0_p00, true => (true, .q_BAD)
  | .q_B_13_0_p000, false => (false, .q_B_13_0_p0000)
  | .q_B_13_0_p000, true => (true, .q_B_13_0_p0001)
  | .q_B_13_0_p0000, false => (false, .q_B_13_0_p00000)
  | .q_B_13_0_p0000, true => (true, .q_B_13_0_p00001)
  | .q_B_13_0_p00000, false => (false, .q_A_13_0_p)
  | .q_B_13_0_p00000, true => (true, .q_BAD)
  | .q_B_13_0_p00001, false => (false, .q_A_13_1_p)
  | .q_B_13_0_p00001, true => (true, .q_BAD)
  | .q_B_13_0_p0001, false => (false, .q_B_13_0_p00010)
  | .q_B_13_0_p0001, true => (false, .q_B_13_0_p00011)
  | .q_B_13_0_p00010, false => (false, .q_B_14_0_p)
  | .q_B_13_0_p00010, true => (true, .q_BAD)
  | .q_B_13_0_p00011, false => (false, .q_B_14_0_p)
  | .q_B_13_0_p00011, true => (true, .q_BAD)
  | .q_B_14_0_p, false => (false, .q_B_14_0_p0)
  | .q_B_14_0_p, true => (true, .q_BAD)
  | .q_B_14_0_p0, false => (false, .q_B_14_0_p00)
  | .q_B_14_0_p0, true => (true, .q_BAD)
  | .q_B_14_0_p00, false => (false, .q_B_14_0_p000)
  | .q_B_14_0_p00, true => (true, .q_BAD)
  | .q_B_14_0_p000, false => (false, .q_B_14_0_p0000)
  | .q_B_14_0_p000, true => (true, .q_B_14_0_p0001)
  | .q_B_14_0_p0000, false => (false, .q_B_14_0_p00000)
  | .q_B_14_0_p0000, true => (true, .q_B_14_0_p00001)
  | .q_B_14_0_p00000, false => (false, .q_A_14_0_p)
  | .q_B_14_0_p00000, true => (true, .q_BAD)
  | .q_B_14_0_p00001, false => (false, .q_A_14_1_p)
  | .q_B_14_0_p00001, true => (true, .q_BAD)
  | .q_B_14_0_p0001, false => (false, .q_B_14_0_p00010)
  | .q_B_14_0_p0001, true => (false, .q_B_14_0_p00011)
  | .q_B_14_0_p00010, false => (false, .q_B_15_0_p)
  | .q_B_14_0_p00010, true => (true, .q_BAD)
  | .q_B_14_0_p00011, false => (false, .q_B_15_0_p)
  | .q_B_14_0_p00011, true => (true, .q_BAD)
  | .q_B_15_0_p, false => (false, .q_B_15_0_p0)
  | .q_B_15_0_p, true => (true, .q_BAD)
  | .q_B_15_0_p0, false => (false, .q_B_15_0_p00)
  | .q_B_15_0_p0, true => (true, .q_BAD)
  | .q_B_15_0_p00, false => (false, .q_B_15_0_p000)
  | .q_B_15_0_p00, true => (true, .q_BAD)
  | .q_B_15_0_p000, false => (false, .q_B_15_0_p0000)
  | .q_B_15_0_p000, true => (true, .q_B_15_0_p0001)
  | .q_B_15_0_p0000, false => (false, .q_B_15_0_p00000)
  | .q_B_15_0_p0000, true => (true, .q_B_15_0_p00001)
  | .q_B_15_0_p00000, false => (false, .q_A_15_0_p)
  | .q_B_15_0_p00000, true => (true, .q_BAD)
  | .q_B_15_0_p00001, false => (false, .q_A_15_1_p)
  | .q_B_15_0_p00001, true => (true, .q_BAD)
  | .q_B_15_0_p0001, false => (false, .q_B_15_0_p00010)
  | .q_B_15_0_p0001, true => (true, .q_BAD)
  | .q_B_15_0_p00010, false => (false, .q_BODY_15_0_p)
  | .q_B_15_0_p00010, true => (true, .q_BAD)
  | .q_B_2_0_p, false => (false, .q_B_2_0_p0)
  | .q_B_2_0_p, true => (true, .q_BAD)
  | .q_B_2_0_p0, false => (false, .q_B_2_0_p00)
  | .q_B_2_0_p0, true => (true, .q_BAD)
  | .q_B_2_0_p00, false => (false, .q_B_2_0_p000)
  | .q_B_2_0_p00, true => (true, .q_BAD)
  | .q_B_2_0_p000, false => (false, .q_B_2_0_p0000)
  | .q_B_2_0_p000, true => (true, .q_B_2_0_p0001)
  | .q_B_2_0_p0000, false => (false, .q_B_2_0_p00000)
  | .q_B_2_0_p0000, true => (true, .q_B_2_0_p00001)
  | .q_B_2_0_p00000, false => (false, .q_A_2_0_p)
  | .q_B_2_0_p00000, true => (true, .q_BAD)
  | .q_B_2_0_p00001, false => (false, .q_A_2_1_p)
  | .q_B_2_0_p00001, true => (true, .q_BAD)
  | .q_B_2_0_p0001, false => (false, .q_B_2_0_p00010)
  | .q_B_2_0_p0001, true => (false, .q_B_2_0_p00011)
  | .q_B_2_0_p00010, false => (false, .q_B_3_0_p)
  | .q_B_2_0_p00010, true => (true, .q_BAD)
  | .q_B_2_0_p00011, false => (false, .q_B_3_0_p)
  | .q_B_2_0_p00011, true => (true, .q_BAD)
  | .q_B_3_0_p, false => (false, .q_B_3_0_p0)
  | .q_B_3_0_p, true => (true, .q_BAD)
  | .q_B_3_0_p0, false => (false, .q_B_3_0_p00)
  | .q_B_3_0_p0, true => (true, .q_BAD)
  | .q_B_3_0_p00, false => (false, .q_B_3_0_p000)
  | .q_B_3_0_p00, true => (true, .q_BAD)
  | .q_B_3_0_p000, false => (false, .q_B_3_0_p0000)
  | .q_B_3_0_p000, true => (true, .q_B_3_0_p0001)
  | .q_B_3_0_p0000, false => (false, .q_B_3_0_p00000)
  | .q_B_3_0_p0000, true => (true, .q_B_3_0_p00001)
  | .q_B_3_0_p00000, false => (false, .q_A_3_0_p)
  | .q_B_3_0_p00000, true => (true, .q_BAD)
  | .q_B_3_0_p00001, false => (false, .q_A_3_1_p)
  | .q_B_3_0_p00001, true => (true, .q_BAD)
  | .q_B_3_0_p0001, false => (false, .q_B_3_0_p00010)
  | .q_B_3_0_p0001, true => (false, .q_B_3_0_p00011)
  | .q_B_3_0_p00010, false => (false, .q_B_4_0_p)
  | .q_B_3_0_p00010, true => (true, .q_BAD)
  | .q_B_3_0_p00011, false => (false, .q_B_4_0_p)
  | .q_B_3_0_p00011, true => (true, .q_BAD)
  | .q_B_4_0_p, false => (false, .q_B_4_0_p0)
  | .q_B_4_0_p, true => (true, .q_BAD)
  | .q_B_4_0_p0, false => (false, .q_B_4_0_p00)
  | .q_B_4_0_p0, true => (true, .q_BAD)
  | .q_B_4_0_p00, false => (false, .q_B_4_0_p000)
  | .q_B_4_0_p00, true => (true, .q_BAD)
  | .q_B_4_0_p000, false => (false, .q_B_4_0_p0000)
  | .q_B_4_0_p000, true => (true, .q_B_4_0_p0001)
  | .q_B_4_0_p0000, false => (false, .q_B_4_0_p00000)
  | .q_B_4_0_p0000, true => (true, .q_B_4_0_p00001)
  | .q_B_4_0_p00000, false => (false, .q_A_4_0_p)
  | .q_B_4_0_p00000, true => (true, .q_BAD)
  | .q_B_4_0_p00001, false => (false, .q_A_4_1_p)
  | .q_B_4_0_p00001, true => (true, .q_BAD)
  | .q_B_4_0_p0001, false => (false, .q_B_4_0_p00010)
  | .q_B_4_0_p0001, true => (false, .q_B_4_0_p00011)
  | .q_B_4_0_p00010, false => (false, .q_B_5_0_p)
  | .q_B_4_0_p00010, true => (true, .q_BAD)
  | .q_B_4_0_p00011, false => (false, .q_B_5_0_p)
  | .q_B_4_0_p00011, true => (true, .q_BAD)
  | .q_B_5_0_p, false => (false, .q_B_5_0_p0)
  | .q_B_5_0_p, true => (true, .q_BAD)
  | .q_B_5_0_p0, false => (false, .q_B_5_0_p00)
  | .q_B_5_0_p0, true => (true, .q_BAD)
  | .q_B_5_0_p00, false => (false, .q_B_5_0_p000)
  | .q_B_5_0_p00, true => (true, .q_BAD)
  | .q_B_5_0_p000, false => (false, .q_B_5_0_p0000)
  | .q_B_5_0_p000, true => (true, .q_B_5_0_p0001)
  | .q_B_5_0_p0000, false => (false, .q_B_5_0_p00000)
  | .q_B_5_0_p0000, true => (true, .q_B_5_0_p00001)
  | .q_B_5_0_p00000, false => (false, .q_A_5_0_p)
  | .q_B_5_0_p00000, true => (true, .q_BAD)
  | .q_B_5_0_p00001, false => (false, .q_A_5_1_p)
  | .q_B_5_0_p00001, true => (true, .q_BAD)
  | .q_B_5_0_p0001, false => (false, .q_B_5_0_p00010)
  | .q_B_5_0_p0001, true => (false, .q_B_5_0_p00011)
  | .q_B_5_0_p00010, false => (false, .q_B_6_0_p)
  | .q_B_5_0_p00010, true => (true, .q_BAD)
  | .q_B_5_0_p00011, false => (false, .q_B_6_0_p)
  | .q_B_5_0_p00011, true => (true, .q_BAD)
  | .q_B_6_0_p, false => (false, .q_B_6_0_p0)
  | .q_B_6_0_p, true => (true, .q_BAD)
  | .q_B_6_0_p0, false => (false, .q_B_6_0_p00)
  | .q_B_6_0_p0, true => (true, .q_BAD)
  | .q_B_6_0_p00, false => (false, .q_B_6_0_p000)
  | .q_B_6_0_p00, true => (true, .q_BAD)
  | .q_B_6_0_p000, false => (false, .q_B_6_0_p0000)
  | .q_B_6_0_p000, true => (true, .q_B_6_0_p0001)
  | .q_B_6_0_p0000, false => (false, .q_B_6_0_p00000)
  | .q_B_6_0_p0000, true => (true, .q_B_6_0_p00001)
  | .q_B_6_0_p00000, false => (false, .q_A_6_0_p)
  | .q_B_6_0_p00000, true => (true, .q_BAD)
  | .q_B_6_0_p00001, false => (false, .q_A_6_1_p)
  | .q_B_6_0_p00001, true => (true, .q_BAD)
  | .q_B_6_0_p0001, false => (false, .q_B_6_0_p00010)
  | .q_B_6_0_p0001, true => (false, .q_B_6_0_p00011)
  | .q_B_6_0_p00010, false => (false, .q_B_7_0_p)
  | .q_B_6_0_p00010, true => (true, .q_BAD)
  | .q_B_6_0_p00011, false => (false, .q_B_7_0_p)
  | .q_B_6_0_p00011, true => (true, .q_BAD)
  | .q_B_7_0_p, false => (false, .q_B_7_0_p0)
  | .q_B_7_0_p, true => (true, .q_BAD)
  | .q_B_7_0_p0, false => (false, .q_B_7_0_p00)
  | .q_B_7_0_p0, true => (true, .q_BAD)
  | .q_B_7_0_p00, false => (false, .q_B_7_0_p000)
  | .q_B_7_0_p00, true => (true, .q_BAD)
  | .q_B_7_0_p000, false => (false, .q_B_7_0_p0000)
  | .q_B_7_0_p000, true => (true, .q_B_7_0_p0001)
  | .q_B_7_0_p0000, false => (false, .q_B_7_0_p00000)
  | .q_B_7_0_p0000, true => (true, .q_B_7_0_p00001)
  | .q_B_7_0_p00000, false => (false, .q_A_7_0_p)
  | .q_B_7_0_p00000, true => (true, .q_BAD)
  | .q_B_7_0_p00001, false => (false, .q_A_7_1_p)
  | .q_B_7_0_p00001, true => (true, .q_BAD)
  | .q_B_7_0_p0001, false => (false, .q_B_7_0_p00010)
  | .q_B_7_0_p0001, true => (false, .q_B_7_0_p00011)
  | .q_B_7_0_p00010, false => (false, .q_B_8_0_p)
  | .q_B_7_0_p00010, true => (true, .q_BAD)
  | .q_B_7_0_p00011, false => (false, .q_B_8_0_p)
  | .q_B_7_0_p00011, true => (true, .q_BAD)
  | .q_B_8_0_p, false => (false, .q_B_8_0_p0)
  | .q_B_8_0_p, true => (true, .q_BAD)
  | .q_B_8_0_p0, false => (false, .q_B_8_0_p00)
  | .q_B_8_0_p0, true => (true, .q_BAD)
  | .q_B_8_0_p00, false => (false, .q_B_8_0_p000)
  | .q_B_8_0_p00, true => (true, .q_BAD)
  | .q_B_8_0_p000, false => (false, .q_B_8_0_p0000)
  | .q_B_8_0_p000, true => (true, .q_B_8_0_p0001)
  | .q_B_8_0_p0000, false => (false, .q_B_8_0_p00000)
  | .q_B_8_0_p0000, true => (true, .q_B_8_0_p00001)
  | .q_B_8_0_p00000, false => (false, .q_A_8_0_p)
  | .q_B_8_0_p00000, true => (true, .q_BAD)
  | .q_B_8_0_p00001, false => (false, .q_A_8_1_p)
  | .q_B_8_0_p00001, true => (true, .q_BAD)
  | .q_B_8_0_p0001, false => (false, .q_B_8_0_p00010)
  | .q_B_8_0_p0001, true => (false, .q_B_8_0_p00011)
  | .q_B_8_0_p00010, false => (false, .q_B_9_0_p)
  | .q_B_8_0_p00010, true => (true, .q_BAD)
  | .q_B_8_0_p00011, false => (false, .q_B_9_0_p)
  | .q_B_8_0_p00011, true => (true, .q_BAD)
  | .q_B_9_0_p, false => (false, .q_B_9_0_p0)
  | .q_B_9_0_p, true => (true, .q_BAD)
  | .q_B_9_0_p0, false => (false, .q_B_9_0_p00)
  | .q_B_9_0_p0, true => (true, .q_BAD)
  | .q_B_9_0_p00, false => (false, .q_B_9_0_p000)
  | .q_B_9_0_p00, true => (true, .q_BAD)
  | .q_B_9_0_p000, false => (false, .q_B_9_0_p0000)
  | .q_B_9_0_p000, true => (true, .q_B_9_0_p0001)
  | .q_B_9_0_p0000, false => (false, .q_B_9_0_p00000)
  | .q_B_9_0_p0000, true => (true, .q_B_9_0_p00001)
  | .q_B_9_0_p00000, false => (false, .q_A_9_0_p)
  | .q_B_9_0_p00000, true => (true, .q_BAD)
  | .q_B_9_0_p00001, false => (false, .q_A_9_1_p)
  | .q_B_9_0_p00001, true => (true, .q_BAD)
  | .q_B_9_0_p0001, false => (false, .q_B_9_0_p00010)
  | .q_B_9_0_p0001, true => (false, .q_B_9_0_p00011)
  | .q_B_9_0_p00010, false => (false, .q_B_10_0_p)
  | .q_B_9_0_p00010, true => (true, .q_BAD)
  | .q_B_9_0_p00011, false => (false, .q_B_10_0_p)
  | .q_B_9_0_p00011, true => (true, .q_BAD)
  | .q_BAD, false => (false, .q_BAD)
  | .q_BAD, true => (true, .q_BAD)
  | .q_BODY_15_0_p, false => (false, .q_BODY_15_0_p0)
  | .q_BODY_15_0_p, true => (true, .q_BODY_15_0_p1)
  | .q_BODY_15_0_p0, false => (false, .q_BODY_15_0_p00)
  | .q_BODY_15_0_p0, true => (true, .q_BODY_15_0_p01)
  | .q_BODY_15_0_p00, false => (false, .q_BODY_15_0_p000)
  | .q_BODY_15_0_p00, true => (true, .q_BODY_15_0_p001)
  | .q_BODY_15_0_p000, false => (false, .q_BAD)
  | .q_BODY_15_0_p000, true => (true, .q_BODY_15_0_p0001)
  | .q_BODY_15_0_p0001, false => (false, .q_BODY_15_0_p00010)
  | .q_BODY_15_0_p0001, true => (true, .q_BAD)
  | .q_BODY_15_0_p00010, false => (false, .q_P_15_0_p)
  | .q_BODY_15_0_p00010, true => (true, .q_BAD)
  | .q_BODY_15_0_p001, false => (false, .q_BAD)
  | .q_BODY_15_0_p001, true => (true, .q_BODY_15_0_p0011)
  | .q_BODY_15_0_p0011, false => (false, .q_BODY_15_0_p00110)
  | .q_BODY_15_0_p0011, true => (false, .q_BODY_15_0_p00111)
  | .q_BODY_15_0_p00110, false => (false, .q_BODY_15_0_p)
  | .q_BODY_15_0_p00110, true => (false, .q_BODY_15_0_p)
  | .q_BODY_15_0_p00111, false => (false, .q_BODY_15_0_p)
  | .q_BODY_15_0_p00111, true => (false, .q_BODY_15_0_p)
  | .q_BODY_15_0_p01, false => (false, .q_BODY_15_0_p010)
  | .q_BODY_15_0_p01, true => (true, .q_BAD)
  | .q_BODY_15_0_p010, false => (false, .q_BODY_15_0_p0100)
  | .q_BODY_15_0_p010, true => (true, .q_BODY_15_0_p0101)
  | .q_BODY_15_0_p0100, false => (false, .q_BODY_15_0_p01000)
  | .q_BODY_15_0_p0100, true => (true, .q_BODY_15_0_p01001)
  | .q_BODY_15_0_p01000, false => (false, .q_BODY_15_0_p)
  | .q_BODY_15_0_p01000, true => (true, .q_BAD)
  | .q_BODY_15_0_p01001, false => (false, .q_BODY_15_0_p)
  | .q_BODY_15_0_p01001, true => (true, .q_BAD)
  | .q_BODY_15_0_p0101, false => (false, .q_BODY_15_0_p01010)
  | .q_BODY_15_0_p0101, true => (true, .q_BODY_15_0_p01011)
  | .q_BODY_15_0_p01010, false => (false, .q_BODY_15_0_p)
  | .q_BODY_15_0_p01010, true => (true, .q_BAD)
  | .q_BODY_15_0_p01011, false => (false, .q_BODY_15_0_p)
  | .q_BODY_15_0_p01011, true => (true, .q_BAD)
  | .q_BODY_15_0_p1, false => (false, .q_BODY_15_0_p10)
  | .q_BODY_15_0_p1, true => (true, .q_BODY_15_0_p11)
  | .q_BODY_15_0_p10, false => (false, .q_BODY_15_0_p100)
  | .q_BODY_15_0_p10, true => (true, .q_BODY_15_0_p101)
  | .q_BODY_15_0_p100, false => (false, .q_BODY_15_0_p1000)
  | .q_BODY_15_0_p100, true => (false, .q_BODY_15_0_p1001)
  | .q_BODY_15_0_p1000, false => (false, .q_BODY_15_0_p10000)
  | .q_BODY_15_0_p1000, true => (false, .q_BODY_15_0_p10001)
  | .q_BODY_15_0_p10000, false => (false, .q_BODY_15_0_p)
  | .q_BODY_15_0_p10000, true => (true, .q_BODY_15_0_p)
  | .q_BODY_15_0_p10001, false => (false, .q_BODY_15_0_p)
  | .q_BODY_15_0_p10001, true => (true, .q_BODY_15_0_p)
  | .q_BODY_15_0_p1001, false => (false, .q_BODY_15_0_p10010)
  | .q_BODY_15_0_p1001, true => (false, .q_BODY_15_0_p10011)
  | .q_BODY_15_0_p10010, false => (false, .q_BODY_15_0_p)
  | .q_BODY_15_0_p10010, true => (true, .q_BODY_15_0_p)
  | .q_BODY_15_0_p10011, false => (false, .q_BODY_15_0_p)
  | .q_BODY_15_0_p10011, true => (true, .q_BODY_15_0_p)
  | .q_BODY_15_0_p101, false => (false, .q_BODY_15_0_p1010)
  | .q_BODY_15_0_p101, true => (false, .q_BODY_15_0_p1011)
  | .q_BODY_15_0_p1010, false => (false, .q_BODY_15_0_p10100)
  | .q_BODY_15_0_p1010, true => (false, .q_BODY_15_0_p10101)
  | .q_BODY_15_0_p10100, false => (false, .q_BODY_15_0_p)
  | .q_BODY_15_0_p10100, true => (true, .q_BODY_15_0_p)
  | .q_BODY_15_0_p10101, false => (false, .q_BODY_15_0_p)
  | .q_BODY_15_0_p10101, true => (true, .q_BODY_15_0_p)
  | .q_BODY_15_0_p1011, false => (false, .q_BODY_15_0_p10110)
  | .q_BODY_15_0_p1011, true => (false, .q_BODY_15_0_p10111)
  | .q_BODY_15_0_p10110, false => (false, .q_BODY_15_0_p)
  | .q_BODY_15_0_p10110, true => (true, .q_BODY_15_0_p)
  | .q_BODY_15_0_p10111, false => (false, .q_BODY_15_0_p)
  | .q_BODY_15_0_p10111, true => (true, .q_BODY_15_0_p)
  | .q_BODY_15_0_p11, false => (false, .q_BODY_15_0_p110)
  | .q_BODY_15_0_p11, true => (true, .q_BODY_15_0_p111)
  | .q_BODY_15_0_p110, false => (false, .q_BODY_15_0_p1100)
  | .q_BODY_15_0_p110, true => (false, .q_BODY_15_0_p1101)
  | .q_BODY_15_0_p1100, false => (false, .q_BODY_15_0_p11000)
  | .q_BODY_15_0_p1100, true => (false, .q_BODY_15_0_p11001)
  | .q_BODY_15_0_p11000, false => (false, .q_BODY_15_0_p)
  | .q_BODY_15_0_p11000, true => (true, .q_BODY_15_0_p)
  | .q_BODY_15_0_p11001, false => (false, .q_BODY_15_0_p)
  | .q_BODY_15_0_p11001, true => (true, .q_BODY_15_0_p)
  | .q_BODY_15_0_p1101, false => (false, .q_BODY_15_0_p11010)
  | .q_BODY_15_0_p1101, true => (false, .q_BODY_15_0_p11011)
  | .q_BODY_15_0_p11010, false => (false, .q_BODY_15_0_p)
  | .q_BODY_15_0_p11010, true => (true, .q_BODY_15_0_p)
  | .q_BODY_15_0_p11011, false => (false, .q_BODY_15_0_p)
  | .q_BODY_15_0_p11011, true => (true, .q_BODY_15_0_p)
  | .q_BODY_15_0_p111, false => (false, .q_BODY_15_0_p1110)
  | .q_BODY_15_0_p111, true => (false, .q_BODY_15_0_p1111)
  | .q_BODY_15_0_p1110, false => (false, .q_BODY_15_0_p11100)
  | .q_BODY_15_0_p1110, true => (false, .q_BODY_15_0_p11101)
  | .q_BODY_15_0_p11100, false => (false, .q_BODY_15_0_p)
  | .q_BODY_15_0_p11100, true => (true, .q_BODY_15_0_p)
  | .q_BODY_15_0_p11101, false => (false, .q_BODY_15_0_p)
  | .q_BODY_15_0_p11101, true => (true, .q_BODY_15_0_p)
  | .q_BODY_15_0_p1111, false => (false, .q_BODY_15_0_p11110)
  | .q_BODY_15_0_p1111, true => (false, .q_BODY_15_0_p11111)
  | .q_BODY_15_0_p11110, false => (false, .q_BODY_15_0_p)
  | .q_BODY_15_0_p11110, true => (true, .q_BODY_15_0_p)
  | .q_BODY_15_0_p11111, false => (false, .q_BODY_15_0_p)
  | .q_BODY_15_0_p11111, true => (true, .q_BODY_15_0_p)
  | .q_D0_0_0_p, false => (false, .q_D0_0_0_p0)
  | .q_D0_0_0_p, true => (true, .q_BAD)
  | .q_D0_0_0_p0, false => (false, .q_BAD)
  | .q_D0_0_0_p0, true => (true, .q_D0_0_0_p01)
  | .q_D0_0_0_p01, false => (false, .q_D0_0_0_p010)
  | .q_D0_0_0_p01, true => (true, .q_BAD)
  | .q_D0_0_0_p010, false => (false, .q_BAD)
  | .q_D0_0_0_p010, true => (true, .q_D0_0_0_p0101)
  | .q_D0_0_0_p0101, false => (false, .q_D0_0_0_p01010)
  | .q_D0_0_0_p0101, true => (true, .q_D0_0_0_p01011)
  | .q_D0_0_0_p01010, false => (false, .q_D1_0_0_p)
  | .q_D0_0_0_p01010, true => (true, .q_BAD)
  | .q_D0_0_0_p01011, false => (false, .q_D1_0_0_p)
  | .q_D0_0_0_p01011, true => (true, .q_BAD)
  | .q_D1_0_0_p, false => (false, .q_D1_0_0_p0)
  | .q_D1_0_0_p, true => (true, .q_BAD)
  | .q_D1_0_0_p0, false => (false, .q_BAD)
  | .q_D1_0_0_p0, true => (true, .q_D1_0_0_p01)
  | .q_D1_0_0_p01, false => (false, .q_D1_0_0_p010)
  | .q_D1_0_0_p01, true => (true, .q_BAD)
  | .q_D1_0_0_p010, false => (false, .q_BAD)
  | .q_D1_0_0_p010, true => (true, .q_D1_0_0_p0101)
  | .q_D1_0_0_p0101, false => (false, .q_D1_0_0_p01010)
  | .q_D1_0_0_p0101, true => (true, .q_D1_0_0_p01011)
  | .q_D1_0_0_p01010, false => (false, .q_MARK_0_0_p)
  | .q_D1_0_0_p01010, true => (true, .q_BAD)
  | .q_D1_0_0_p01011, false => (false, .q_MARK_0_0_p)
  | .q_D1_0_0_p01011, true => (true, .q_BAD)
  | .q_DONE_15_0_p, false => (false, .q_BAD)
  | .q_DONE_15_0_p, true => (true, .q_BAD)
  | .q_E_15_0_p, false => (false, .q_E_15_0_p0)
  | .q_E_15_0_p, true => (true, .q_BAD)
  | .q_E_15_0_p0, false => (false, .q_E_15_0_p00)
  | .q_E_15_0_p0, true => (true, .q_BAD)
  | .q_E_15_0_p00, false => (false, .q_BAD)
  | .q_E_15_0_p00, true => (true, .q_E_15_0_p001)
  | .q_E_15_0_p001, false => (false, .q_E_15_0_p0010)
  | .q_E_15_0_p001, true => (true, .q_BAD)
  | .q_E_15_0_p0010, false => (false, .q_E_15_0_p00100)
  | .q_E_15_0_p0010, true => (true, .q_BAD)
  | .q_E_15_0_p00100, false => (false, .q_DONE_15_0_p)
  | .q_E_15_0_p00100, true => (true, .q_BAD)
  | .q_HEAD, false => (false, .q_BAD)
  | .q_HEAD, true => (true, .q_D0_0_0_p)
  | .q_MARK_0_0_p, false => (false, .q_MARK_0_0_p0)
  | .q_MARK_0_0_p, true => (true, .q_BAD)
  | .q_MARK_0_0_p0, false => (false, .q_MARK_0_0_p00)
  | .q_MARK_0_0_p0, true => (true, .q_BAD)
  | .q_MARK_0_0_p00, false => (false, .q_MARK_0_0_p000)
  | .q_MARK_0_0_p00, true => (true, .q_BAD)
  | .q_MARK_0_0_p000, false => (false, .q_BAD)
  | .q_MARK_0_0_p000, true => (true, .q_MARK_0_0_p0001)
  | .q_MARK_0_0_p0001, false => (false, .q_MARK_0_0_p00010)
  | .q_MARK_0_0_p0001, true => (false, .q_MARK_0_0_p00011)
  | .q_MARK_0_0_p00010, false => (false, .q_B_1_0_p)
  | .q_MARK_0_0_p00010, true => (true, .q_BAD)
  | .q_MARK_0_0_p00011, false => (false, .q_B_1_0_p)
  | .q_MARK_0_0_p00011, true => (true, .q_BAD)
  | .q_P_15_0_p, false => (false, .q_P_15_0_p0)
  | .q_P_15_0_p, true => (true, .q_BAD)
  | .q_P_15_0_p0, false => (false, .q_P_15_0_p00)
  | .q_P_15_0_p0, true => (true, .q_BAD)
  | .q_P_15_0_p00, false => (false, .q_P_15_0_p000)
  | .q_P_15_0_p00, true => (true, .q_BAD)
  | .q_P_15_0_p000, false => (false, .q_P_15_0_p0000)
  | .q_P_15_0_p000, true => (true, .q_P_15_0_p0001)
  | .q_P_15_0_p0000, false => (false, .q_P_15_0_p00000)
  | .q_P_15_0_p0000, true => (true, .q_P_15_0_p00001)
  | .q_P_15_0_p00000, false => (false, .q_P_15_0_p)
  | .q_P_15_0_p00000, true => (true, .q_BAD)
  | .q_P_15_0_p00001, false => (false, .q_P_15_0_p)
  | .q_P_15_0_p00001, true => (true, .q_BAD)
  | .q_P_15_0_p0001, false => (false, .q_P_15_0_p00010)
  | .q_P_15_0_p0001, true => (true, .q_BAD)
  | .q_P_15_0_p00010, false => (false, .q_E_15_0_p)
  | .q_P_15_0_p00010, true => (true, .q_BAD)

/-- The initial Q6SER state (it reads the leading `1` of the word). -/
def qInitial : QState := .q_HEAD

/-- The `DONE` states: a row may end there (key `Q6SER-complete`). -/
def qdone : QState → Bool
  | .q_A_1_0_p => false
  | .q_A_1_0_p0 => false
  | .q_A_1_0_p00 => false
  | .q_A_1_0_p000 => false
  | .q_A_1_0_p0000 => false
  | .q_A_1_0_p00000 => false
  | .q_A_1_0_p00001 => false
  | .q_A_1_1_p => false
  | .q_A_1_1_p0 => false
  | .q_A_1_1_p00 => false
  | .q_A_1_1_p000 => false
  | .q_A_1_1_p0000 => false
  | .q_A_1_1_p00000 => false
  | .q_A_1_1_p00001 => false
  | .q_A_10_0_p => false
  | .q_A_10_0_p0 => false
  | .q_A_10_0_p00 => false
  | .q_A_10_0_p000 => false
  | .q_A_10_0_p0000 => false
  | .q_A_10_0_p00000 => false
  | .q_A_10_0_p00001 => false
  | .q_A_10_1_p => false
  | .q_A_10_1_p0 => false
  | .q_A_10_1_p00 => false
  | .q_A_10_1_p000 => false
  | .q_A_10_1_p0000 => false
  | .q_A_10_1_p00000 => false
  | .q_A_10_1_p00001 => false
  | .q_A_11_0_p => false
  | .q_A_11_0_p0 => false
  | .q_A_11_0_p00 => false
  | .q_A_11_0_p000 => false
  | .q_A_11_0_p0000 => false
  | .q_A_11_0_p00000 => false
  | .q_A_11_0_p00001 => false
  | .q_A_11_1_p => false
  | .q_A_11_1_p0 => false
  | .q_A_11_1_p00 => false
  | .q_A_11_1_p000 => false
  | .q_A_11_1_p0000 => false
  | .q_A_11_1_p00000 => false
  | .q_A_11_1_p00001 => false
  | .q_A_12_0_p => false
  | .q_A_12_0_p0 => false
  | .q_A_12_0_p00 => false
  | .q_A_12_0_p000 => false
  | .q_A_12_0_p0000 => false
  | .q_A_12_0_p00000 => false
  | .q_A_12_0_p00001 => false
  | .q_A_12_1_p => false
  | .q_A_12_1_p0 => false
  | .q_A_12_1_p00 => false
  | .q_A_12_1_p000 => false
  | .q_A_12_1_p0000 => false
  | .q_A_12_1_p00000 => false
  | .q_A_12_1_p00001 => false
  | .q_A_13_0_p => false
  | .q_A_13_0_p0 => false
  | .q_A_13_0_p00 => false
  | .q_A_13_0_p000 => false
  | .q_A_13_0_p0000 => false
  | .q_A_13_0_p00000 => false
  | .q_A_13_0_p00001 => false
  | .q_A_13_1_p => false
  | .q_A_13_1_p0 => false
  | .q_A_13_1_p00 => false
  | .q_A_13_1_p000 => false
  | .q_A_13_1_p0000 => false
  | .q_A_13_1_p00000 => false
  | .q_A_13_1_p00001 => false
  | .q_A_14_0_p => false
  | .q_A_14_0_p0 => false
  | .q_A_14_0_p00 => false
  | .q_A_14_0_p000 => false
  | .q_A_14_0_p0000 => false
  | .q_A_14_0_p00000 => false
  | .q_A_14_0_p00001 => false
  | .q_A_14_1_p => false
  | .q_A_14_1_p0 => false
  | .q_A_14_1_p00 => false
  | .q_A_14_1_p000 => false
  | .q_A_14_1_p0000 => false
  | .q_A_14_1_p00000 => false
  | .q_A_14_1_p00001 => false
  | .q_A_15_0_p => false
  | .q_A_15_0_p0 => false
  | .q_A_15_0_p00 => false
  | .q_A_15_0_p000 => false
  | .q_A_15_0_p0000 => false
  | .q_A_15_0_p00000 => false
  | .q_A_15_0_p00001 => false
  | .q_A_15_1_p => false
  | .q_A_15_1_p0 => false
  | .q_A_15_1_p00 => false
  | .q_A_15_1_p000 => false
  | .q_A_15_1_p0000 => false
  | .q_A_15_1_p00000 => false
  | .q_A_15_1_p00001 => false
  | .q_A_2_0_p => false
  | .q_A_2_0_p0 => false
  | .q_A_2_0_p00 => false
  | .q_A_2_0_p000 => false
  | .q_A_2_0_p0000 => false
  | .q_A_2_0_p00000 => false
  | .q_A_2_0_p00001 => false
  | .q_A_2_1_p => false
  | .q_A_2_1_p0 => false
  | .q_A_2_1_p00 => false
  | .q_A_2_1_p000 => false
  | .q_A_2_1_p0000 => false
  | .q_A_2_1_p00000 => false
  | .q_A_2_1_p00001 => false
  | .q_A_3_0_p => false
  | .q_A_3_0_p0 => false
  | .q_A_3_0_p00 => false
  | .q_A_3_0_p000 => false
  | .q_A_3_0_p0000 => false
  | .q_A_3_0_p00000 => false
  | .q_A_3_0_p00001 => false
  | .q_A_3_1_p => false
  | .q_A_3_1_p0 => false
  | .q_A_3_1_p00 => false
  | .q_A_3_1_p000 => false
  | .q_A_3_1_p0000 => false
  | .q_A_3_1_p00000 => false
  | .q_A_3_1_p00001 => false
  | .q_A_4_0_p => false
  | .q_A_4_0_p0 => false
  | .q_A_4_0_p00 => false
  | .q_A_4_0_p000 => false
  | .q_A_4_0_p0000 => false
  | .q_A_4_0_p00000 => false
  | .q_A_4_0_p00001 => false
  | .q_A_4_1_p => false
  | .q_A_4_1_p0 => false
  | .q_A_4_1_p00 => false
  | .q_A_4_1_p000 => false
  | .q_A_4_1_p0000 => false
  | .q_A_4_1_p00000 => false
  | .q_A_4_1_p00001 => false
  | .q_A_5_0_p => false
  | .q_A_5_0_p0 => false
  | .q_A_5_0_p00 => false
  | .q_A_5_0_p000 => false
  | .q_A_5_0_p0000 => false
  | .q_A_5_0_p00000 => false
  | .q_A_5_0_p00001 => false
  | .q_A_5_1_p => false
  | .q_A_5_1_p0 => false
  | .q_A_5_1_p00 => false
  | .q_A_5_1_p000 => false
  | .q_A_5_1_p0000 => false
  | .q_A_5_1_p00000 => false
  | .q_A_5_1_p00001 => false
  | .q_A_6_0_p => false
  | .q_A_6_0_p0 => false
  | .q_A_6_0_p00 => false
  | .q_A_6_0_p000 => false
  | .q_A_6_0_p0000 => false
  | .q_A_6_0_p00000 => false
  | .q_A_6_0_p00001 => false
  | .q_A_6_1_p => false
  | .q_A_6_1_p0 => false
  | .q_A_6_1_p00 => false
  | .q_A_6_1_p000 => false
  | .q_A_6_1_p0000 => false
  | .q_A_6_1_p00000 => false
  | .q_A_6_1_p00001 => false
  | .q_A_7_0_p => false
  | .q_A_7_0_p0 => false
  | .q_A_7_0_p00 => false
  | .q_A_7_0_p000 => false
  | .q_A_7_0_p0000 => false
  | .q_A_7_0_p00000 => false
  | .q_A_7_0_p00001 => false
  | .q_A_7_1_p => false
  | .q_A_7_1_p0 => false
  | .q_A_7_1_p00 => false
  | .q_A_7_1_p000 => false
  | .q_A_7_1_p0000 => false
  | .q_A_7_1_p00000 => false
  | .q_A_7_1_p00001 => false
  | .q_A_8_0_p => false
  | .q_A_8_0_p0 => false
  | .q_A_8_0_p00 => false
  | .q_A_8_0_p000 => false
  | .q_A_8_0_p0000 => false
  | .q_A_8_0_p00000 => false
  | .q_A_8_0_p00001 => false
  | .q_A_8_1_p => false
  | .q_A_8_1_p0 => false
  | .q_A_8_1_p00 => false
  | .q_A_8_1_p000 => false
  | .q_A_8_1_p0000 => false
  | .q_A_8_1_p00000 => false
  | .q_A_8_1_p00001 => false
  | .q_A_9_0_p => false
  | .q_A_9_0_p0 => false
  | .q_A_9_0_p00 => false
  | .q_A_9_0_p000 => false
  | .q_A_9_0_p0000 => false
  | .q_A_9_0_p00000 => false
  | .q_A_9_0_p00001 => false
  | .q_A_9_1_p => false
  | .q_A_9_1_p0 => false
  | .q_A_9_1_p00 => false
  | .q_A_9_1_p000 => false
  | .q_A_9_1_p0000 => false
  | .q_A_9_1_p00000 => false
  | .q_A_9_1_p00001 => false
  | .q_B_1_0_p => false
  | .q_B_1_0_p0 => false
  | .q_B_1_0_p00 => false
  | .q_B_1_0_p000 => false
  | .q_B_1_0_p0000 => false
  | .q_B_1_0_p00000 => false
  | .q_B_1_0_p00001 => false
  | .q_B_1_0_p0001 => false
  | .q_B_1_0_p00010 => false
  | .q_B_1_0_p00011 => false
  | .q_B_10_0_p => false
  | .q_B_10_0_p0 => false
  | .q_B_10_0_p00 => false
  | .q_B_10_0_p000 => false
  | .q_B_10_0_p0000 => false
  | .q_B_10_0_p00000 => false
  | .q_B_10_0_p00001 => false
  | .q_B_10_0_p0001 => false
  | .q_B_10_0_p00010 => false
  | .q_B_10_0_p00011 => false
  | .q_B_11_0_p => false
  | .q_B_11_0_p0 => false
  | .q_B_11_0_p00 => false
  | .q_B_11_0_p000 => false
  | .q_B_11_0_p0000 => false
  | .q_B_11_0_p00000 => false
  | .q_B_11_0_p00001 => false
  | .q_B_11_0_p0001 => false
  | .q_B_11_0_p00010 => false
  | .q_B_11_0_p00011 => false
  | .q_B_12_0_p => false
  | .q_B_12_0_p0 => false
  | .q_B_12_0_p00 => false
  | .q_B_12_0_p000 => false
  | .q_B_12_0_p0000 => false
  | .q_B_12_0_p00000 => false
  | .q_B_12_0_p00001 => false
  | .q_B_12_0_p0001 => false
  | .q_B_12_0_p00010 => false
  | .q_B_12_0_p00011 => false
  | .q_B_13_0_p => false
  | .q_B_13_0_p0 => false
  | .q_B_13_0_p00 => false
  | .q_B_13_0_p000 => false
  | .q_B_13_0_p0000 => false
  | .q_B_13_0_p00000 => false
  | .q_B_13_0_p00001 => false
  | .q_B_13_0_p0001 => false
  | .q_B_13_0_p00010 => false
  | .q_B_13_0_p00011 => false
  | .q_B_14_0_p => false
  | .q_B_14_0_p0 => false
  | .q_B_14_0_p00 => false
  | .q_B_14_0_p000 => false
  | .q_B_14_0_p0000 => false
  | .q_B_14_0_p00000 => false
  | .q_B_14_0_p00001 => false
  | .q_B_14_0_p0001 => false
  | .q_B_14_0_p00010 => false
  | .q_B_14_0_p00011 => false
  | .q_B_15_0_p => false
  | .q_B_15_0_p0 => false
  | .q_B_15_0_p00 => false
  | .q_B_15_0_p000 => false
  | .q_B_15_0_p0000 => false
  | .q_B_15_0_p00000 => false
  | .q_B_15_0_p00001 => false
  | .q_B_15_0_p0001 => false
  | .q_B_15_0_p00010 => false
  | .q_B_2_0_p => false
  | .q_B_2_0_p0 => false
  | .q_B_2_0_p00 => false
  | .q_B_2_0_p000 => false
  | .q_B_2_0_p0000 => false
  | .q_B_2_0_p00000 => false
  | .q_B_2_0_p00001 => false
  | .q_B_2_0_p0001 => false
  | .q_B_2_0_p00010 => false
  | .q_B_2_0_p00011 => false
  | .q_B_3_0_p => false
  | .q_B_3_0_p0 => false
  | .q_B_3_0_p00 => false
  | .q_B_3_0_p000 => false
  | .q_B_3_0_p0000 => false
  | .q_B_3_0_p00000 => false
  | .q_B_3_0_p00001 => false
  | .q_B_3_0_p0001 => false
  | .q_B_3_0_p00010 => false
  | .q_B_3_0_p00011 => false
  | .q_B_4_0_p => false
  | .q_B_4_0_p0 => false
  | .q_B_4_0_p00 => false
  | .q_B_4_0_p000 => false
  | .q_B_4_0_p0000 => false
  | .q_B_4_0_p00000 => false
  | .q_B_4_0_p00001 => false
  | .q_B_4_0_p0001 => false
  | .q_B_4_0_p00010 => false
  | .q_B_4_0_p00011 => false
  | .q_B_5_0_p => false
  | .q_B_5_0_p0 => false
  | .q_B_5_0_p00 => false
  | .q_B_5_0_p000 => false
  | .q_B_5_0_p0000 => false
  | .q_B_5_0_p00000 => false
  | .q_B_5_0_p00001 => false
  | .q_B_5_0_p0001 => false
  | .q_B_5_0_p00010 => false
  | .q_B_5_0_p00011 => false
  | .q_B_6_0_p => false
  | .q_B_6_0_p0 => false
  | .q_B_6_0_p00 => false
  | .q_B_6_0_p000 => false
  | .q_B_6_0_p0000 => false
  | .q_B_6_0_p00000 => false
  | .q_B_6_0_p00001 => false
  | .q_B_6_0_p0001 => false
  | .q_B_6_0_p00010 => false
  | .q_B_6_0_p00011 => false
  | .q_B_7_0_p => false
  | .q_B_7_0_p0 => false
  | .q_B_7_0_p00 => false
  | .q_B_7_0_p000 => false
  | .q_B_7_0_p0000 => false
  | .q_B_7_0_p00000 => false
  | .q_B_7_0_p00001 => false
  | .q_B_7_0_p0001 => false
  | .q_B_7_0_p00010 => false
  | .q_B_7_0_p00011 => false
  | .q_B_8_0_p => false
  | .q_B_8_0_p0 => false
  | .q_B_8_0_p00 => false
  | .q_B_8_0_p000 => false
  | .q_B_8_0_p0000 => false
  | .q_B_8_0_p00000 => false
  | .q_B_8_0_p00001 => false
  | .q_B_8_0_p0001 => false
  | .q_B_8_0_p00010 => false
  | .q_B_8_0_p00011 => false
  | .q_B_9_0_p => false
  | .q_B_9_0_p0 => false
  | .q_B_9_0_p00 => false
  | .q_B_9_0_p000 => false
  | .q_B_9_0_p0000 => false
  | .q_B_9_0_p00000 => false
  | .q_B_9_0_p00001 => false
  | .q_B_9_0_p0001 => false
  | .q_B_9_0_p00010 => false
  | .q_B_9_0_p00011 => false
  | .q_BAD => false
  | .q_BODY_15_0_p => false
  | .q_BODY_15_0_p0 => false
  | .q_BODY_15_0_p00 => false
  | .q_BODY_15_0_p000 => false
  | .q_BODY_15_0_p0001 => false
  | .q_BODY_15_0_p00010 => false
  | .q_BODY_15_0_p001 => false
  | .q_BODY_15_0_p0011 => false
  | .q_BODY_15_0_p00110 => false
  | .q_BODY_15_0_p00111 => false
  | .q_BODY_15_0_p01 => false
  | .q_BODY_15_0_p010 => false
  | .q_BODY_15_0_p0100 => false
  | .q_BODY_15_0_p01000 => false
  | .q_BODY_15_0_p01001 => false
  | .q_BODY_15_0_p0101 => false
  | .q_BODY_15_0_p01010 => false
  | .q_BODY_15_0_p01011 => false
  | .q_BODY_15_0_p1 => false
  | .q_BODY_15_0_p10 => false
  | .q_BODY_15_0_p100 => false
  | .q_BODY_15_0_p1000 => false
  | .q_BODY_15_0_p10000 => false
  | .q_BODY_15_0_p10001 => false
  | .q_BODY_15_0_p1001 => false
  | .q_BODY_15_0_p10010 => false
  | .q_BODY_15_0_p10011 => false
  | .q_BODY_15_0_p101 => false
  | .q_BODY_15_0_p1010 => false
  | .q_BODY_15_0_p10100 => false
  | .q_BODY_15_0_p10101 => false
  | .q_BODY_15_0_p1011 => false
  | .q_BODY_15_0_p10110 => false
  | .q_BODY_15_0_p10111 => false
  | .q_BODY_15_0_p11 => false
  | .q_BODY_15_0_p110 => false
  | .q_BODY_15_0_p1100 => false
  | .q_BODY_15_0_p11000 => false
  | .q_BODY_15_0_p11001 => false
  | .q_BODY_15_0_p1101 => false
  | .q_BODY_15_0_p11010 => false
  | .q_BODY_15_0_p11011 => false
  | .q_BODY_15_0_p111 => false
  | .q_BODY_15_0_p1110 => false
  | .q_BODY_15_0_p11100 => false
  | .q_BODY_15_0_p11101 => false
  | .q_BODY_15_0_p1111 => false
  | .q_BODY_15_0_p11110 => false
  | .q_BODY_15_0_p11111 => false
  | .q_D0_0_0_p => false
  | .q_D0_0_0_p0 => false
  | .q_D0_0_0_p01 => false
  | .q_D0_0_0_p010 => false
  | .q_D0_0_0_p0101 => false
  | .q_D0_0_0_p01010 => false
  | .q_D0_0_0_p01011 => false
  | .q_D1_0_0_p => false
  | .q_D1_0_0_p0 => false
  | .q_D1_0_0_p01 => false
  | .q_D1_0_0_p010 => false
  | .q_D1_0_0_p0101 => false
  | .q_D1_0_0_p01010 => false
  | .q_D1_0_0_p01011 => false
  | .q_DONE_15_0_p => true
  | .q_E_15_0_p => false
  | .q_E_15_0_p0 => false
  | .q_E_15_0_p00 => false
  | .q_E_15_0_p001 => false
  | .q_E_15_0_p0010 => false
  | .q_E_15_0_p00100 => false
  | .q_HEAD => false
  | .q_MARK_0_0_p => false
  | .q_MARK_0_0_p0 => false
  | .q_MARK_0_0_p00 => false
  | .q_MARK_0_0_p000 => false
  | .q_MARK_0_0_p0001 => false
  | .q_MARK_0_0_p00010 => false
  | .q_MARK_0_0_p00011 => false
  | .q_P_15_0_p => false
  | .q_P_15_0_p0 => false
  | .q_P_15_0_p00 => false
  | .q_P_15_0_p000 => false
  | .q_P_15_0_p0000 => false
  | .q_P_15_0_p00000 => false
  | .q_P_15_0_p00001 => false
  | .q_P_15_0_p0001 => false
  | .q_P_15_0_p00010 => false

/-- States from which the trigger state is unreachable. -/
def qpost : QState → Bool
  | .q_A_1_0_p => false
  | .q_A_1_0_p0 => false
  | .q_A_1_0_p00 => false
  | .q_A_1_0_p000 => false
  | .q_A_1_0_p0000 => false
  | .q_A_1_0_p00000 => false
  | .q_A_1_0_p00001 => false
  | .q_A_1_1_p => false
  | .q_A_1_1_p0 => false
  | .q_A_1_1_p00 => false
  | .q_A_1_1_p000 => false
  | .q_A_1_1_p0000 => false
  | .q_A_1_1_p00000 => false
  | .q_A_1_1_p00001 => false
  | .q_A_10_0_p => false
  | .q_A_10_0_p0 => false
  | .q_A_10_0_p00 => false
  | .q_A_10_0_p000 => false
  | .q_A_10_0_p0000 => false
  | .q_A_10_0_p00000 => false
  | .q_A_10_0_p00001 => false
  | .q_A_10_1_p => false
  | .q_A_10_1_p0 => false
  | .q_A_10_1_p00 => false
  | .q_A_10_1_p000 => false
  | .q_A_10_1_p0000 => false
  | .q_A_10_1_p00000 => false
  | .q_A_10_1_p00001 => false
  | .q_A_11_0_p => false
  | .q_A_11_0_p0 => false
  | .q_A_11_0_p00 => false
  | .q_A_11_0_p000 => false
  | .q_A_11_0_p0000 => false
  | .q_A_11_0_p00000 => false
  | .q_A_11_0_p00001 => false
  | .q_A_11_1_p => false
  | .q_A_11_1_p0 => false
  | .q_A_11_1_p00 => false
  | .q_A_11_1_p000 => false
  | .q_A_11_1_p0000 => false
  | .q_A_11_1_p00000 => false
  | .q_A_11_1_p00001 => false
  | .q_A_12_0_p => false
  | .q_A_12_0_p0 => false
  | .q_A_12_0_p00 => false
  | .q_A_12_0_p000 => false
  | .q_A_12_0_p0000 => false
  | .q_A_12_0_p00000 => false
  | .q_A_12_0_p00001 => false
  | .q_A_12_1_p => false
  | .q_A_12_1_p0 => false
  | .q_A_12_1_p00 => false
  | .q_A_12_1_p000 => false
  | .q_A_12_1_p0000 => false
  | .q_A_12_1_p00000 => false
  | .q_A_12_1_p00001 => false
  | .q_A_13_0_p => false
  | .q_A_13_0_p0 => false
  | .q_A_13_0_p00 => false
  | .q_A_13_0_p000 => false
  | .q_A_13_0_p0000 => false
  | .q_A_13_0_p00000 => false
  | .q_A_13_0_p00001 => false
  | .q_A_13_1_p => false
  | .q_A_13_1_p0 => false
  | .q_A_13_1_p00 => false
  | .q_A_13_1_p000 => false
  | .q_A_13_1_p0000 => false
  | .q_A_13_1_p00000 => false
  | .q_A_13_1_p00001 => false
  | .q_A_14_0_p => false
  | .q_A_14_0_p0 => false
  | .q_A_14_0_p00 => false
  | .q_A_14_0_p000 => false
  | .q_A_14_0_p0000 => false
  | .q_A_14_0_p00000 => false
  | .q_A_14_0_p00001 => false
  | .q_A_14_1_p => false
  | .q_A_14_1_p0 => false
  | .q_A_14_1_p00 => false
  | .q_A_14_1_p000 => false
  | .q_A_14_1_p0000 => false
  | .q_A_14_1_p00000 => false
  | .q_A_14_1_p00001 => false
  | .q_A_15_0_p => false
  | .q_A_15_0_p0 => false
  | .q_A_15_0_p00 => false
  | .q_A_15_0_p000 => false
  | .q_A_15_0_p0000 => false
  | .q_A_15_0_p00000 => false
  | .q_A_15_0_p00001 => false
  | .q_A_15_1_p => false
  | .q_A_15_1_p0 => false
  | .q_A_15_1_p00 => false
  | .q_A_15_1_p000 => false
  | .q_A_15_1_p0000 => false
  | .q_A_15_1_p00000 => false
  | .q_A_15_1_p00001 => false
  | .q_A_2_0_p => false
  | .q_A_2_0_p0 => false
  | .q_A_2_0_p00 => false
  | .q_A_2_0_p000 => false
  | .q_A_2_0_p0000 => false
  | .q_A_2_0_p00000 => false
  | .q_A_2_0_p00001 => false
  | .q_A_2_1_p => false
  | .q_A_2_1_p0 => false
  | .q_A_2_1_p00 => false
  | .q_A_2_1_p000 => false
  | .q_A_2_1_p0000 => false
  | .q_A_2_1_p00000 => false
  | .q_A_2_1_p00001 => false
  | .q_A_3_0_p => false
  | .q_A_3_0_p0 => false
  | .q_A_3_0_p00 => false
  | .q_A_3_0_p000 => false
  | .q_A_3_0_p0000 => false
  | .q_A_3_0_p00000 => false
  | .q_A_3_0_p00001 => false
  | .q_A_3_1_p => false
  | .q_A_3_1_p0 => false
  | .q_A_3_1_p00 => false
  | .q_A_3_1_p000 => false
  | .q_A_3_1_p0000 => false
  | .q_A_3_1_p00000 => false
  | .q_A_3_1_p00001 => false
  | .q_A_4_0_p => false
  | .q_A_4_0_p0 => false
  | .q_A_4_0_p00 => false
  | .q_A_4_0_p000 => false
  | .q_A_4_0_p0000 => false
  | .q_A_4_0_p00000 => false
  | .q_A_4_0_p00001 => false
  | .q_A_4_1_p => false
  | .q_A_4_1_p0 => false
  | .q_A_4_1_p00 => false
  | .q_A_4_1_p000 => false
  | .q_A_4_1_p0000 => false
  | .q_A_4_1_p00000 => false
  | .q_A_4_1_p00001 => false
  | .q_A_5_0_p => false
  | .q_A_5_0_p0 => false
  | .q_A_5_0_p00 => false
  | .q_A_5_0_p000 => false
  | .q_A_5_0_p0000 => false
  | .q_A_5_0_p00000 => false
  | .q_A_5_0_p00001 => false
  | .q_A_5_1_p => false
  | .q_A_5_1_p0 => false
  | .q_A_5_1_p00 => false
  | .q_A_5_1_p000 => false
  | .q_A_5_1_p0000 => false
  | .q_A_5_1_p00000 => false
  | .q_A_5_1_p00001 => false
  | .q_A_6_0_p => false
  | .q_A_6_0_p0 => false
  | .q_A_6_0_p00 => false
  | .q_A_6_0_p000 => false
  | .q_A_6_0_p0000 => false
  | .q_A_6_0_p00000 => false
  | .q_A_6_0_p00001 => false
  | .q_A_6_1_p => false
  | .q_A_6_1_p0 => false
  | .q_A_6_1_p00 => false
  | .q_A_6_1_p000 => false
  | .q_A_6_1_p0000 => false
  | .q_A_6_1_p00000 => false
  | .q_A_6_1_p00001 => false
  | .q_A_7_0_p => false
  | .q_A_7_0_p0 => false
  | .q_A_7_0_p00 => false
  | .q_A_7_0_p000 => false
  | .q_A_7_0_p0000 => false
  | .q_A_7_0_p00000 => false
  | .q_A_7_0_p00001 => false
  | .q_A_7_1_p => false
  | .q_A_7_1_p0 => false
  | .q_A_7_1_p00 => false
  | .q_A_7_1_p000 => false
  | .q_A_7_1_p0000 => false
  | .q_A_7_1_p00000 => false
  | .q_A_7_1_p00001 => false
  | .q_A_8_0_p => false
  | .q_A_8_0_p0 => false
  | .q_A_8_0_p00 => false
  | .q_A_8_0_p000 => false
  | .q_A_8_0_p0000 => false
  | .q_A_8_0_p00000 => false
  | .q_A_8_0_p00001 => false
  | .q_A_8_1_p => false
  | .q_A_8_1_p0 => false
  | .q_A_8_1_p00 => false
  | .q_A_8_1_p000 => false
  | .q_A_8_1_p0000 => false
  | .q_A_8_1_p00000 => false
  | .q_A_8_1_p00001 => false
  | .q_A_9_0_p => false
  | .q_A_9_0_p0 => false
  | .q_A_9_0_p00 => false
  | .q_A_9_0_p000 => false
  | .q_A_9_0_p0000 => false
  | .q_A_9_0_p00000 => false
  | .q_A_9_0_p00001 => false
  | .q_A_9_1_p => false
  | .q_A_9_1_p0 => false
  | .q_A_9_1_p00 => false
  | .q_A_9_1_p000 => false
  | .q_A_9_1_p0000 => false
  | .q_A_9_1_p00000 => false
  | .q_A_9_1_p00001 => false
  | .q_B_1_0_p => false
  | .q_B_1_0_p0 => false
  | .q_B_1_0_p00 => false
  | .q_B_1_0_p000 => false
  | .q_B_1_0_p0000 => false
  | .q_B_1_0_p00000 => false
  | .q_B_1_0_p00001 => false
  | .q_B_1_0_p0001 => false
  | .q_B_1_0_p00010 => false
  | .q_B_1_0_p00011 => false
  | .q_B_10_0_p => false
  | .q_B_10_0_p0 => false
  | .q_B_10_0_p00 => false
  | .q_B_10_0_p000 => false
  | .q_B_10_0_p0000 => false
  | .q_B_10_0_p00000 => false
  | .q_B_10_0_p00001 => false
  | .q_B_10_0_p0001 => false
  | .q_B_10_0_p00010 => false
  | .q_B_10_0_p00011 => false
  | .q_B_11_0_p => false
  | .q_B_11_0_p0 => false
  | .q_B_11_0_p00 => false
  | .q_B_11_0_p000 => false
  | .q_B_11_0_p0000 => false
  | .q_B_11_0_p00000 => false
  | .q_B_11_0_p00001 => false
  | .q_B_11_0_p0001 => false
  | .q_B_11_0_p00010 => false
  | .q_B_11_0_p00011 => false
  | .q_B_12_0_p => false
  | .q_B_12_0_p0 => false
  | .q_B_12_0_p00 => false
  | .q_B_12_0_p000 => false
  | .q_B_12_0_p0000 => false
  | .q_B_12_0_p00000 => false
  | .q_B_12_0_p00001 => false
  | .q_B_12_0_p0001 => false
  | .q_B_12_0_p00010 => false
  | .q_B_12_0_p00011 => false
  | .q_B_13_0_p => false
  | .q_B_13_0_p0 => false
  | .q_B_13_0_p00 => false
  | .q_B_13_0_p000 => false
  | .q_B_13_0_p0000 => false
  | .q_B_13_0_p00000 => false
  | .q_B_13_0_p00001 => false
  | .q_B_13_0_p0001 => false
  | .q_B_13_0_p00010 => false
  | .q_B_13_0_p00011 => false
  | .q_B_14_0_p => false
  | .q_B_14_0_p0 => false
  | .q_B_14_0_p00 => false
  | .q_B_14_0_p000 => false
  | .q_B_14_0_p0000 => false
  | .q_B_14_0_p00000 => false
  | .q_B_14_0_p00001 => false
  | .q_B_14_0_p0001 => false
  | .q_B_14_0_p00010 => false
  | .q_B_14_0_p00011 => false
  | .q_B_15_0_p => false
  | .q_B_15_0_p0 => false
  | .q_B_15_0_p00 => false
  | .q_B_15_0_p000 => false
  | .q_B_15_0_p0000 => false
  | .q_B_15_0_p00000 => false
  | .q_B_15_0_p00001 => false
  | .q_B_15_0_p0001 => false
  | .q_B_15_0_p00010 => false
  | .q_B_2_0_p => false
  | .q_B_2_0_p0 => false
  | .q_B_2_0_p00 => false
  | .q_B_2_0_p000 => false
  | .q_B_2_0_p0000 => false
  | .q_B_2_0_p00000 => false
  | .q_B_2_0_p00001 => false
  | .q_B_2_0_p0001 => false
  | .q_B_2_0_p00010 => false
  | .q_B_2_0_p00011 => false
  | .q_B_3_0_p => false
  | .q_B_3_0_p0 => false
  | .q_B_3_0_p00 => false
  | .q_B_3_0_p000 => false
  | .q_B_3_0_p0000 => false
  | .q_B_3_0_p00000 => false
  | .q_B_3_0_p00001 => false
  | .q_B_3_0_p0001 => false
  | .q_B_3_0_p00010 => false
  | .q_B_3_0_p00011 => false
  | .q_B_4_0_p => false
  | .q_B_4_0_p0 => false
  | .q_B_4_0_p00 => false
  | .q_B_4_0_p000 => false
  | .q_B_4_0_p0000 => false
  | .q_B_4_0_p00000 => false
  | .q_B_4_0_p00001 => false
  | .q_B_4_0_p0001 => false
  | .q_B_4_0_p00010 => false
  | .q_B_4_0_p00011 => false
  | .q_B_5_0_p => false
  | .q_B_5_0_p0 => false
  | .q_B_5_0_p00 => false
  | .q_B_5_0_p000 => false
  | .q_B_5_0_p0000 => false
  | .q_B_5_0_p00000 => false
  | .q_B_5_0_p00001 => false
  | .q_B_5_0_p0001 => false
  | .q_B_5_0_p00010 => false
  | .q_B_5_0_p00011 => false
  | .q_B_6_0_p => false
  | .q_B_6_0_p0 => false
  | .q_B_6_0_p00 => false
  | .q_B_6_0_p000 => false
  | .q_B_6_0_p0000 => false
  | .q_B_6_0_p00000 => false
  | .q_B_6_0_p00001 => false
  | .q_B_6_0_p0001 => false
  | .q_B_6_0_p00010 => false
  | .q_B_6_0_p00011 => false
  | .q_B_7_0_p => false
  | .q_B_7_0_p0 => false
  | .q_B_7_0_p00 => false
  | .q_B_7_0_p000 => false
  | .q_B_7_0_p0000 => false
  | .q_B_7_0_p00000 => false
  | .q_B_7_0_p00001 => false
  | .q_B_7_0_p0001 => false
  | .q_B_7_0_p00010 => false
  | .q_B_7_0_p00011 => false
  | .q_B_8_0_p => false
  | .q_B_8_0_p0 => false
  | .q_B_8_0_p00 => false
  | .q_B_8_0_p000 => false
  | .q_B_8_0_p0000 => false
  | .q_B_8_0_p00000 => false
  | .q_B_8_0_p00001 => false
  | .q_B_8_0_p0001 => false
  | .q_B_8_0_p00010 => false
  | .q_B_8_0_p00011 => false
  | .q_B_9_0_p => false
  | .q_B_9_0_p0 => false
  | .q_B_9_0_p00 => false
  | .q_B_9_0_p000 => false
  | .q_B_9_0_p0000 => false
  | .q_B_9_0_p00000 => false
  | .q_B_9_0_p00001 => false
  | .q_B_9_0_p0001 => false
  | .q_B_9_0_p00010 => false
  | .q_B_9_0_p00011 => false
  | .q_BAD => true
  | .q_BODY_15_0_p => false
  | .q_BODY_15_0_p0 => false
  | .q_BODY_15_0_p00 => false
  | .q_BODY_15_0_p000 => true
  | .q_BODY_15_0_p0001 => true
  | .q_BODY_15_0_p00010 => true
  | .q_BODY_15_0_p001 => false
  | .q_BODY_15_0_p0011 => false
  | .q_BODY_15_0_p00110 => false
  | .q_BODY_15_0_p00111 => false
  | .q_BODY_15_0_p01 => false
  | .q_BODY_15_0_p010 => false
  | .q_BODY_15_0_p0100 => false
  | .q_BODY_15_0_p01000 => false
  | .q_BODY_15_0_p01001 => false
  | .q_BODY_15_0_p0101 => false
  | .q_BODY_15_0_p01010 => false
  | .q_BODY_15_0_p01011 => false
  | .q_BODY_15_0_p1 => false
  | .q_BODY_15_0_p10 => false
  | .q_BODY_15_0_p100 => false
  | .q_BODY_15_0_p1000 => false
  | .q_BODY_15_0_p10000 => false
  | .q_BODY_15_0_p10001 => false
  | .q_BODY_15_0_p1001 => false
  | .q_BODY_15_0_p10010 => false
  | .q_BODY_15_0_p10011 => false
  | .q_BODY_15_0_p101 => false
  | .q_BODY_15_0_p1010 => false
  | .q_BODY_15_0_p10100 => false
  | .q_BODY_15_0_p10101 => false
  | .q_BODY_15_0_p1011 => false
  | .q_BODY_15_0_p10110 => false
  | .q_BODY_15_0_p10111 => false
  | .q_BODY_15_0_p11 => false
  | .q_BODY_15_0_p110 => false
  | .q_BODY_15_0_p1100 => false
  | .q_BODY_15_0_p11000 => false
  | .q_BODY_15_0_p11001 => false
  | .q_BODY_15_0_p1101 => false
  | .q_BODY_15_0_p11010 => false
  | .q_BODY_15_0_p11011 => false
  | .q_BODY_15_0_p111 => false
  | .q_BODY_15_0_p1110 => false
  | .q_BODY_15_0_p11100 => false
  | .q_BODY_15_0_p11101 => false
  | .q_BODY_15_0_p1111 => false
  | .q_BODY_15_0_p11110 => false
  | .q_BODY_15_0_p11111 => false
  | .q_D0_0_0_p => false
  | .q_D0_0_0_p0 => false
  | .q_D0_0_0_p01 => false
  | .q_D0_0_0_p010 => false
  | .q_D0_0_0_p0101 => false
  | .q_D0_0_0_p01010 => false
  | .q_D0_0_0_p01011 => false
  | .q_D1_0_0_p => false
  | .q_D1_0_0_p0 => false
  | .q_D1_0_0_p01 => false
  | .q_D1_0_0_p010 => false
  | .q_D1_0_0_p0101 => false
  | .q_D1_0_0_p01010 => false
  | .q_D1_0_0_p01011 => false
  | .q_DONE_15_0_p => true
  | .q_E_15_0_p => true
  | .q_E_15_0_p0 => true
  | .q_E_15_0_p00 => true
  | .q_E_15_0_p001 => true
  | .q_E_15_0_p0010 => true
  | .q_E_15_0_p00100 => true
  | .q_HEAD => false
  | .q_MARK_0_0_p => false
  | .q_MARK_0_0_p0 => false
  | .q_MARK_0_0_p00 => false
  | .q_MARK_0_0_p000 => false
  | .q_MARK_0_0_p0001 => false
  | .q_MARK_0_0_p00010 => false
  | .q_MARK_0_0_p00011 => false
  | .q_P_15_0_p => true
  | .q_P_15_0_p0 => true
  | .q_P_15_0_p00 => true
  | .q_P_15_0_p000 => true
  | .q_P_15_0_p0000 => true
  | .q_P_15_0_p00000 => true
  | .q_P_15_0_p00001 => true
  | .q_P_15_0_p0001 => true
  | .q_P_15_0_p00010 => true

/-- Station class: `0` ordinary, `1` tail (double store, marker), `2` trigger (detour). -/
def qcls : QState → Bool → Nat
  | .q_A_1_0_p, false => 0
  | .q_A_1_0_p, true => 0
  | .q_A_1_0_p0, false => 0
  | .q_A_1_0_p0, true => 0
  | .q_A_1_0_p00, false => 0
  | .q_A_1_0_p00, true => 0
  | .q_A_1_0_p000, false => 0
  | .q_A_1_0_p000, true => 0
  | .q_A_1_0_p0000, false => 0
  | .q_A_1_0_p0000, true => 0
  | .q_A_1_0_p00000, false => 0
  | .q_A_1_0_p00000, true => 0
  | .q_A_1_0_p00001, false => 0
  | .q_A_1_0_p00001, true => 0
  | .q_A_1_1_p, false => 0
  | .q_A_1_1_p, true => 0
  | .q_A_1_1_p0, false => 0
  | .q_A_1_1_p0, true => 0
  | .q_A_1_1_p00, false => 0
  | .q_A_1_1_p00, true => 0
  | .q_A_1_1_p000, false => 0
  | .q_A_1_1_p000, true => 0
  | .q_A_1_1_p0000, false => 0
  | .q_A_1_1_p0000, true => 0
  | .q_A_1_1_p00000, false => 0
  | .q_A_1_1_p00000, true => 0
  | .q_A_1_1_p00001, false => 0
  | .q_A_1_1_p00001, true => 0
  | .q_A_10_0_p, false => 0
  | .q_A_10_0_p, true => 0
  | .q_A_10_0_p0, false => 0
  | .q_A_10_0_p0, true => 0
  | .q_A_10_0_p00, false => 0
  | .q_A_10_0_p00, true => 0
  | .q_A_10_0_p000, false => 0
  | .q_A_10_0_p000, true => 0
  | .q_A_10_0_p0000, false => 0
  | .q_A_10_0_p0000, true => 0
  | .q_A_10_0_p00000, false => 0
  | .q_A_10_0_p00000, true => 0
  | .q_A_10_0_p00001, false => 0
  | .q_A_10_0_p00001, true => 0
  | .q_A_10_1_p, false => 0
  | .q_A_10_1_p, true => 0
  | .q_A_10_1_p0, false => 0
  | .q_A_10_1_p0, true => 0
  | .q_A_10_1_p00, false => 0
  | .q_A_10_1_p00, true => 0
  | .q_A_10_1_p000, false => 0
  | .q_A_10_1_p000, true => 0
  | .q_A_10_1_p0000, false => 0
  | .q_A_10_1_p0000, true => 0
  | .q_A_10_1_p00000, false => 0
  | .q_A_10_1_p00000, true => 0
  | .q_A_10_1_p00001, false => 0
  | .q_A_10_1_p00001, true => 0
  | .q_A_11_0_p, false => 0
  | .q_A_11_0_p, true => 0
  | .q_A_11_0_p0, false => 0
  | .q_A_11_0_p0, true => 0
  | .q_A_11_0_p00, false => 0
  | .q_A_11_0_p00, true => 0
  | .q_A_11_0_p000, false => 0
  | .q_A_11_0_p000, true => 0
  | .q_A_11_0_p0000, false => 0
  | .q_A_11_0_p0000, true => 0
  | .q_A_11_0_p00000, false => 0
  | .q_A_11_0_p00000, true => 0
  | .q_A_11_0_p00001, false => 0
  | .q_A_11_0_p00001, true => 0
  | .q_A_11_1_p, false => 0
  | .q_A_11_1_p, true => 0
  | .q_A_11_1_p0, false => 0
  | .q_A_11_1_p0, true => 0
  | .q_A_11_1_p00, false => 0
  | .q_A_11_1_p00, true => 0
  | .q_A_11_1_p000, false => 0
  | .q_A_11_1_p000, true => 0
  | .q_A_11_1_p0000, false => 0
  | .q_A_11_1_p0000, true => 0
  | .q_A_11_1_p00000, false => 0
  | .q_A_11_1_p00000, true => 0
  | .q_A_11_1_p00001, false => 0
  | .q_A_11_1_p00001, true => 0
  | .q_A_12_0_p, false => 0
  | .q_A_12_0_p, true => 0
  | .q_A_12_0_p0, false => 0
  | .q_A_12_0_p0, true => 0
  | .q_A_12_0_p00, false => 0
  | .q_A_12_0_p00, true => 0
  | .q_A_12_0_p000, false => 0
  | .q_A_12_0_p000, true => 0
  | .q_A_12_0_p0000, false => 0
  | .q_A_12_0_p0000, true => 0
  | .q_A_12_0_p00000, false => 0
  | .q_A_12_0_p00000, true => 0
  | .q_A_12_0_p00001, false => 0
  | .q_A_12_0_p00001, true => 0
  | .q_A_12_1_p, false => 0
  | .q_A_12_1_p, true => 0
  | .q_A_12_1_p0, false => 0
  | .q_A_12_1_p0, true => 0
  | .q_A_12_1_p00, false => 0
  | .q_A_12_1_p00, true => 0
  | .q_A_12_1_p000, false => 0
  | .q_A_12_1_p000, true => 0
  | .q_A_12_1_p0000, false => 0
  | .q_A_12_1_p0000, true => 0
  | .q_A_12_1_p00000, false => 0
  | .q_A_12_1_p00000, true => 0
  | .q_A_12_1_p00001, false => 0
  | .q_A_12_1_p00001, true => 0
  | .q_A_13_0_p, false => 0
  | .q_A_13_0_p, true => 0
  | .q_A_13_0_p0, false => 0
  | .q_A_13_0_p0, true => 0
  | .q_A_13_0_p00, false => 0
  | .q_A_13_0_p00, true => 0
  | .q_A_13_0_p000, false => 0
  | .q_A_13_0_p000, true => 0
  | .q_A_13_0_p0000, false => 0
  | .q_A_13_0_p0000, true => 0
  | .q_A_13_0_p00000, false => 0
  | .q_A_13_0_p00000, true => 0
  | .q_A_13_0_p00001, false => 0
  | .q_A_13_0_p00001, true => 0
  | .q_A_13_1_p, false => 0
  | .q_A_13_1_p, true => 0
  | .q_A_13_1_p0, false => 0
  | .q_A_13_1_p0, true => 0
  | .q_A_13_1_p00, false => 0
  | .q_A_13_1_p00, true => 0
  | .q_A_13_1_p000, false => 0
  | .q_A_13_1_p000, true => 0
  | .q_A_13_1_p0000, false => 0
  | .q_A_13_1_p0000, true => 0
  | .q_A_13_1_p00000, false => 0
  | .q_A_13_1_p00000, true => 0
  | .q_A_13_1_p00001, false => 0
  | .q_A_13_1_p00001, true => 0
  | .q_A_14_0_p, false => 0
  | .q_A_14_0_p, true => 0
  | .q_A_14_0_p0, false => 0
  | .q_A_14_0_p0, true => 0
  | .q_A_14_0_p00, false => 0
  | .q_A_14_0_p00, true => 0
  | .q_A_14_0_p000, false => 0
  | .q_A_14_0_p000, true => 0
  | .q_A_14_0_p0000, false => 0
  | .q_A_14_0_p0000, true => 0
  | .q_A_14_0_p00000, false => 0
  | .q_A_14_0_p00000, true => 0
  | .q_A_14_0_p00001, false => 0
  | .q_A_14_0_p00001, true => 0
  | .q_A_14_1_p, false => 0
  | .q_A_14_1_p, true => 0
  | .q_A_14_1_p0, false => 0
  | .q_A_14_1_p0, true => 0
  | .q_A_14_1_p00, false => 0
  | .q_A_14_1_p00, true => 0
  | .q_A_14_1_p000, false => 0
  | .q_A_14_1_p000, true => 0
  | .q_A_14_1_p0000, false => 0
  | .q_A_14_1_p0000, true => 0
  | .q_A_14_1_p00000, false => 0
  | .q_A_14_1_p00000, true => 0
  | .q_A_14_1_p00001, false => 0
  | .q_A_14_1_p00001, true => 0
  | .q_A_15_0_p, false => 0
  | .q_A_15_0_p, true => 0
  | .q_A_15_0_p0, false => 0
  | .q_A_15_0_p0, true => 0
  | .q_A_15_0_p00, false => 0
  | .q_A_15_0_p00, true => 0
  | .q_A_15_0_p000, false => 0
  | .q_A_15_0_p000, true => 0
  | .q_A_15_0_p0000, false => 0
  | .q_A_15_0_p0000, true => 0
  | .q_A_15_0_p00000, false => 0
  | .q_A_15_0_p00000, true => 0
  | .q_A_15_0_p00001, false => 0
  | .q_A_15_0_p00001, true => 0
  | .q_A_15_1_p, false => 0
  | .q_A_15_1_p, true => 0
  | .q_A_15_1_p0, false => 0
  | .q_A_15_1_p0, true => 0
  | .q_A_15_1_p00, false => 0
  | .q_A_15_1_p00, true => 0
  | .q_A_15_1_p000, false => 0
  | .q_A_15_1_p000, true => 0
  | .q_A_15_1_p0000, false => 0
  | .q_A_15_1_p0000, true => 0
  | .q_A_15_1_p00000, false => 0
  | .q_A_15_1_p00000, true => 0
  | .q_A_15_1_p00001, false => 0
  | .q_A_15_1_p00001, true => 0
  | .q_A_2_0_p, false => 0
  | .q_A_2_0_p, true => 0
  | .q_A_2_0_p0, false => 0
  | .q_A_2_0_p0, true => 0
  | .q_A_2_0_p00, false => 0
  | .q_A_2_0_p00, true => 0
  | .q_A_2_0_p000, false => 0
  | .q_A_2_0_p000, true => 0
  | .q_A_2_0_p0000, false => 0
  | .q_A_2_0_p0000, true => 0
  | .q_A_2_0_p00000, false => 0
  | .q_A_2_0_p00000, true => 0
  | .q_A_2_0_p00001, false => 0
  | .q_A_2_0_p00001, true => 0
  | .q_A_2_1_p, false => 0
  | .q_A_2_1_p, true => 0
  | .q_A_2_1_p0, false => 0
  | .q_A_2_1_p0, true => 0
  | .q_A_2_1_p00, false => 0
  | .q_A_2_1_p00, true => 0
  | .q_A_2_1_p000, false => 0
  | .q_A_2_1_p000, true => 0
  | .q_A_2_1_p0000, false => 0
  | .q_A_2_1_p0000, true => 0
  | .q_A_2_1_p00000, false => 0
  | .q_A_2_1_p00000, true => 0
  | .q_A_2_1_p00001, false => 0
  | .q_A_2_1_p00001, true => 0
  | .q_A_3_0_p, false => 0
  | .q_A_3_0_p, true => 0
  | .q_A_3_0_p0, false => 0
  | .q_A_3_0_p0, true => 0
  | .q_A_3_0_p00, false => 0
  | .q_A_3_0_p00, true => 0
  | .q_A_3_0_p000, false => 0
  | .q_A_3_0_p000, true => 0
  | .q_A_3_0_p0000, false => 0
  | .q_A_3_0_p0000, true => 0
  | .q_A_3_0_p00000, false => 0
  | .q_A_3_0_p00000, true => 0
  | .q_A_3_0_p00001, false => 0
  | .q_A_3_0_p00001, true => 0
  | .q_A_3_1_p, false => 0
  | .q_A_3_1_p, true => 0
  | .q_A_3_1_p0, false => 0
  | .q_A_3_1_p0, true => 0
  | .q_A_3_1_p00, false => 0
  | .q_A_3_1_p00, true => 0
  | .q_A_3_1_p000, false => 0
  | .q_A_3_1_p000, true => 0
  | .q_A_3_1_p0000, false => 0
  | .q_A_3_1_p0000, true => 0
  | .q_A_3_1_p00000, false => 0
  | .q_A_3_1_p00000, true => 0
  | .q_A_3_1_p00001, false => 0
  | .q_A_3_1_p00001, true => 0
  | .q_A_4_0_p, false => 0
  | .q_A_4_0_p, true => 0
  | .q_A_4_0_p0, false => 0
  | .q_A_4_0_p0, true => 0
  | .q_A_4_0_p00, false => 0
  | .q_A_4_0_p00, true => 0
  | .q_A_4_0_p000, false => 0
  | .q_A_4_0_p000, true => 0
  | .q_A_4_0_p0000, false => 0
  | .q_A_4_0_p0000, true => 0
  | .q_A_4_0_p00000, false => 0
  | .q_A_4_0_p00000, true => 0
  | .q_A_4_0_p00001, false => 0
  | .q_A_4_0_p00001, true => 0
  | .q_A_4_1_p, false => 0
  | .q_A_4_1_p, true => 0
  | .q_A_4_1_p0, false => 0
  | .q_A_4_1_p0, true => 0
  | .q_A_4_1_p00, false => 0
  | .q_A_4_1_p00, true => 0
  | .q_A_4_1_p000, false => 0
  | .q_A_4_1_p000, true => 0
  | .q_A_4_1_p0000, false => 0
  | .q_A_4_1_p0000, true => 0
  | .q_A_4_1_p00000, false => 0
  | .q_A_4_1_p00000, true => 0
  | .q_A_4_1_p00001, false => 0
  | .q_A_4_1_p00001, true => 0
  | .q_A_5_0_p, false => 0
  | .q_A_5_0_p, true => 0
  | .q_A_5_0_p0, false => 0
  | .q_A_5_0_p0, true => 0
  | .q_A_5_0_p00, false => 0
  | .q_A_5_0_p00, true => 0
  | .q_A_5_0_p000, false => 0
  | .q_A_5_0_p000, true => 0
  | .q_A_5_0_p0000, false => 0
  | .q_A_5_0_p0000, true => 0
  | .q_A_5_0_p00000, false => 0
  | .q_A_5_0_p00000, true => 0
  | .q_A_5_0_p00001, false => 0
  | .q_A_5_0_p00001, true => 0
  | .q_A_5_1_p, false => 0
  | .q_A_5_1_p, true => 0
  | .q_A_5_1_p0, false => 0
  | .q_A_5_1_p0, true => 0
  | .q_A_5_1_p00, false => 0
  | .q_A_5_1_p00, true => 0
  | .q_A_5_1_p000, false => 0
  | .q_A_5_1_p000, true => 0
  | .q_A_5_1_p0000, false => 0
  | .q_A_5_1_p0000, true => 0
  | .q_A_5_1_p00000, false => 0
  | .q_A_5_1_p00000, true => 0
  | .q_A_5_1_p00001, false => 0
  | .q_A_5_1_p00001, true => 0
  | .q_A_6_0_p, false => 0
  | .q_A_6_0_p, true => 0
  | .q_A_6_0_p0, false => 0
  | .q_A_6_0_p0, true => 0
  | .q_A_6_0_p00, false => 0
  | .q_A_6_0_p00, true => 0
  | .q_A_6_0_p000, false => 0
  | .q_A_6_0_p000, true => 0
  | .q_A_6_0_p0000, false => 0
  | .q_A_6_0_p0000, true => 0
  | .q_A_6_0_p00000, false => 0
  | .q_A_6_0_p00000, true => 0
  | .q_A_6_0_p00001, false => 0
  | .q_A_6_0_p00001, true => 0
  | .q_A_6_1_p, false => 0
  | .q_A_6_1_p, true => 0
  | .q_A_6_1_p0, false => 0
  | .q_A_6_1_p0, true => 0
  | .q_A_6_1_p00, false => 0
  | .q_A_6_1_p00, true => 0
  | .q_A_6_1_p000, false => 0
  | .q_A_6_1_p000, true => 0
  | .q_A_6_1_p0000, false => 0
  | .q_A_6_1_p0000, true => 0
  | .q_A_6_1_p00000, false => 0
  | .q_A_6_1_p00000, true => 0
  | .q_A_6_1_p00001, false => 0
  | .q_A_6_1_p00001, true => 0
  | .q_A_7_0_p, false => 0
  | .q_A_7_0_p, true => 0
  | .q_A_7_0_p0, false => 0
  | .q_A_7_0_p0, true => 0
  | .q_A_7_0_p00, false => 0
  | .q_A_7_0_p00, true => 0
  | .q_A_7_0_p000, false => 0
  | .q_A_7_0_p000, true => 0
  | .q_A_7_0_p0000, false => 0
  | .q_A_7_0_p0000, true => 0
  | .q_A_7_0_p00000, false => 0
  | .q_A_7_0_p00000, true => 0
  | .q_A_7_0_p00001, false => 0
  | .q_A_7_0_p00001, true => 0
  | .q_A_7_1_p, false => 0
  | .q_A_7_1_p, true => 0
  | .q_A_7_1_p0, false => 0
  | .q_A_7_1_p0, true => 0
  | .q_A_7_1_p00, false => 0
  | .q_A_7_1_p00, true => 0
  | .q_A_7_1_p000, false => 0
  | .q_A_7_1_p000, true => 0
  | .q_A_7_1_p0000, false => 0
  | .q_A_7_1_p0000, true => 0
  | .q_A_7_1_p00000, false => 0
  | .q_A_7_1_p00000, true => 0
  | .q_A_7_1_p00001, false => 0
  | .q_A_7_1_p00001, true => 0
  | .q_A_8_0_p, false => 0
  | .q_A_8_0_p, true => 0
  | .q_A_8_0_p0, false => 0
  | .q_A_8_0_p0, true => 0
  | .q_A_8_0_p00, false => 0
  | .q_A_8_0_p00, true => 0
  | .q_A_8_0_p000, false => 0
  | .q_A_8_0_p000, true => 0
  | .q_A_8_0_p0000, false => 0
  | .q_A_8_0_p0000, true => 0
  | .q_A_8_0_p00000, false => 0
  | .q_A_8_0_p00000, true => 0
  | .q_A_8_0_p00001, false => 0
  | .q_A_8_0_p00001, true => 0
  | .q_A_8_1_p, false => 0
  | .q_A_8_1_p, true => 0
  | .q_A_8_1_p0, false => 0
  | .q_A_8_1_p0, true => 0
  | .q_A_8_1_p00, false => 0
  | .q_A_8_1_p00, true => 0
  | .q_A_8_1_p000, false => 0
  | .q_A_8_1_p000, true => 0
  | .q_A_8_1_p0000, false => 0
  | .q_A_8_1_p0000, true => 0
  | .q_A_8_1_p00000, false => 0
  | .q_A_8_1_p00000, true => 0
  | .q_A_8_1_p00001, false => 0
  | .q_A_8_1_p00001, true => 0
  | .q_A_9_0_p, false => 0
  | .q_A_9_0_p, true => 0
  | .q_A_9_0_p0, false => 0
  | .q_A_9_0_p0, true => 0
  | .q_A_9_0_p00, false => 0
  | .q_A_9_0_p00, true => 0
  | .q_A_9_0_p000, false => 0
  | .q_A_9_0_p000, true => 0
  | .q_A_9_0_p0000, false => 0
  | .q_A_9_0_p0000, true => 0
  | .q_A_9_0_p00000, false => 0
  | .q_A_9_0_p00000, true => 0
  | .q_A_9_0_p00001, false => 0
  | .q_A_9_0_p00001, true => 0
  | .q_A_9_1_p, false => 0
  | .q_A_9_1_p, true => 0
  | .q_A_9_1_p0, false => 0
  | .q_A_9_1_p0, true => 0
  | .q_A_9_1_p00, false => 0
  | .q_A_9_1_p00, true => 0
  | .q_A_9_1_p000, false => 0
  | .q_A_9_1_p000, true => 0
  | .q_A_9_1_p0000, false => 0
  | .q_A_9_1_p0000, true => 0
  | .q_A_9_1_p00000, false => 0
  | .q_A_9_1_p00000, true => 0
  | .q_A_9_1_p00001, false => 0
  | .q_A_9_1_p00001, true => 0
  | .q_B_1_0_p, false => 0
  | .q_B_1_0_p, true => 0
  | .q_B_1_0_p0, false => 0
  | .q_B_1_0_p0, true => 0
  | .q_B_1_0_p00, false => 0
  | .q_B_1_0_p00, true => 0
  | .q_B_1_0_p000, false => 0
  | .q_B_1_0_p000, true => 0
  | .q_B_1_0_p0000, false => 0
  | .q_B_1_0_p0000, true => 0
  | .q_B_1_0_p00000, false => 0
  | .q_B_1_0_p00000, true => 0
  | .q_B_1_0_p00001, false => 0
  | .q_B_1_0_p00001, true => 0
  | .q_B_1_0_p0001, false => 0
  | .q_B_1_0_p0001, true => 0
  | .q_B_1_0_p00010, false => 0
  | .q_B_1_0_p00010, true => 0
  | .q_B_1_0_p00011, false => 0
  | .q_B_1_0_p00011, true => 0
  | .q_B_10_0_p, false => 0
  | .q_B_10_0_p, true => 0
  | .q_B_10_0_p0, false => 0
  | .q_B_10_0_p0, true => 0
  | .q_B_10_0_p00, false => 0
  | .q_B_10_0_p00, true => 0
  | .q_B_10_0_p000, false => 0
  | .q_B_10_0_p000, true => 0
  | .q_B_10_0_p0000, false => 0
  | .q_B_10_0_p0000, true => 0
  | .q_B_10_0_p00000, false => 0
  | .q_B_10_0_p00000, true => 0
  | .q_B_10_0_p00001, false => 0
  | .q_B_10_0_p00001, true => 0
  | .q_B_10_0_p0001, false => 0
  | .q_B_10_0_p0001, true => 0
  | .q_B_10_0_p00010, false => 0
  | .q_B_10_0_p00010, true => 0
  | .q_B_10_0_p00011, false => 0
  | .q_B_10_0_p00011, true => 0
  | .q_B_11_0_p, false => 0
  | .q_B_11_0_p, true => 0
  | .q_B_11_0_p0, false => 0
  | .q_B_11_0_p0, true => 0
  | .q_B_11_0_p00, false => 0
  | .q_B_11_0_p00, true => 0
  | .q_B_11_0_p000, false => 0
  | .q_B_11_0_p000, true => 0
  | .q_B_11_0_p0000, false => 0
  | .q_B_11_0_p0000, true => 0
  | .q_B_11_0_p00000, false => 0
  | .q_B_11_0_p00000, true => 0
  | .q_B_11_0_p00001, false => 0
  | .q_B_11_0_p00001, true => 0
  | .q_B_11_0_p0001, false => 0
  | .q_B_11_0_p0001, true => 0
  | .q_B_11_0_p00010, false => 0
  | .q_B_11_0_p00010, true => 0
  | .q_B_11_0_p00011, false => 0
  | .q_B_11_0_p00011, true => 0
  | .q_B_12_0_p, false => 0
  | .q_B_12_0_p, true => 0
  | .q_B_12_0_p0, false => 0
  | .q_B_12_0_p0, true => 0
  | .q_B_12_0_p00, false => 0
  | .q_B_12_0_p00, true => 0
  | .q_B_12_0_p000, false => 0
  | .q_B_12_0_p000, true => 0
  | .q_B_12_0_p0000, false => 0
  | .q_B_12_0_p0000, true => 0
  | .q_B_12_0_p00000, false => 0
  | .q_B_12_0_p00000, true => 0
  | .q_B_12_0_p00001, false => 0
  | .q_B_12_0_p00001, true => 0
  | .q_B_12_0_p0001, false => 0
  | .q_B_12_0_p0001, true => 0
  | .q_B_12_0_p00010, false => 0
  | .q_B_12_0_p00010, true => 0
  | .q_B_12_0_p00011, false => 0
  | .q_B_12_0_p00011, true => 0
  | .q_B_13_0_p, false => 0
  | .q_B_13_0_p, true => 0
  | .q_B_13_0_p0, false => 0
  | .q_B_13_0_p0, true => 0
  | .q_B_13_0_p00, false => 0
  | .q_B_13_0_p00, true => 0
  | .q_B_13_0_p000, false => 0
  | .q_B_13_0_p000, true => 0
  | .q_B_13_0_p0000, false => 0
  | .q_B_13_0_p0000, true => 0
  | .q_B_13_0_p00000, false => 0
  | .q_B_13_0_p00000, true => 0
  | .q_B_13_0_p00001, false => 0
  | .q_B_13_0_p00001, true => 0
  | .q_B_13_0_p0001, false => 0
  | .q_B_13_0_p0001, true => 0
  | .q_B_13_0_p00010, false => 0
  | .q_B_13_0_p00010, true => 0
  | .q_B_13_0_p00011, false => 0
  | .q_B_13_0_p00011, true => 0
  | .q_B_14_0_p, false => 0
  | .q_B_14_0_p, true => 0
  | .q_B_14_0_p0, false => 0
  | .q_B_14_0_p0, true => 0
  | .q_B_14_0_p00, false => 0
  | .q_B_14_0_p00, true => 0
  | .q_B_14_0_p000, false => 0
  | .q_B_14_0_p000, true => 0
  | .q_B_14_0_p0000, false => 0
  | .q_B_14_0_p0000, true => 0
  | .q_B_14_0_p00000, false => 0
  | .q_B_14_0_p00000, true => 0
  | .q_B_14_0_p00001, false => 0
  | .q_B_14_0_p00001, true => 0
  | .q_B_14_0_p0001, false => 0
  | .q_B_14_0_p0001, true => 0
  | .q_B_14_0_p00010, false => 0
  | .q_B_14_0_p00010, true => 0
  | .q_B_14_0_p00011, false => 0
  | .q_B_14_0_p00011, true => 0
  | .q_B_15_0_p, false => 0
  | .q_B_15_0_p, true => 0
  | .q_B_15_0_p0, false => 0
  | .q_B_15_0_p0, true => 0
  | .q_B_15_0_p00, false => 0
  | .q_B_15_0_p00, true => 0
  | .q_B_15_0_p000, false => 0
  | .q_B_15_0_p000, true => 0
  | .q_B_15_0_p0000, false => 0
  | .q_B_15_0_p0000, true => 0
  | .q_B_15_0_p00000, false => 0
  | .q_B_15_0_p00000, true => 0
  | .q_B_15_0_p00001, false => 0
  | .q_B_15_0_p00001, true => 0
  | .q_B_15_0_p0001, false => 0
  | .q_B_15_0_p0001, true => 0
  | .q_B_15_0_p00010, false => 0
  | .q_B_15_0_p00010, true => 0
  | .q_B_2_0_p, false => 0
  | .q_B_2_0_p, true => 0
  | .q_B_2_0_p0, false => 0
  | .q_B_2_0_p0, true => 0
  | .q_B_2_0_p00, false => 0
  | .q_B_2_0_p00, true => 0
  | .q_B_2_0_p000, false => 0
  | .q_B_2_0_p000, true => 0
  | .q_B_2_0_p0000, false => 0
  | .q_B_2_0_p0000, true => 0
  | .q_B_2_0_p00000, false => 0
  | .q_B_2_0_p00000, true => 0
  | .q_B_2_0_p00001, false => 0
  | .q_B_2_0_p00001, true => 0
  | .q_B_2_0_p0001, false => 0
  | .q_B_2_0_p0001, true => 0
  | .q_B_2_0_p00010, false => 0
  | .q_B_2_0_p00010, true => 0
  | .q_B_2_0_p00011, false => 0
  | .q_B_2_0_p00011, true => 0
  | .q_B_3_0_p, false => 0
  | .q_B_3_0_p, true => 0
  | .q_B_3_0_p0, false => 0
  | .q_B_3_0_p0, true => 0
  | .q_B_3_0_p00, false => 0
  | .q_B_3_0_p00, true => 0
  | .q_B_3_0_p000, false => 0
  | .q_B_3_0_p000, true => 0
  | .q_B_3_0_p0000, false => 0
  | .q_B_3_0_p0000, true => 0
  | .q_B_3_0_p00000, false => 0
  | .q_B_3_0_p00000, true => 0
  | .q_B_3_0_p00001, false => 0
  | .q_B_3_0_p00001, true => 0
  | .q_B_3_0_p0001, false => 0
  | .q_B_3_0_p0001, true => 0
  | .q_B_3_0_p00010, false => 0
  | .q_B_3_0_p00010, true => 0
  | .q_B_3_0_p00011, false => 0
  | .q_B_3_0_p00011, true => 0
  | .q_B_4_0_p, false => 0
  | .q_B_4_0_p, true => 0
  | .q_B_4_0_p0, false => 0
  | .q_B_4_0_p0, true => 0
  | .q_B_4_0_p00, false => 0
  | .q_B_4_0_p00, true => 0
  | .q_B_4_0_p000, false => 0
  | .q_B_4_0_p000, true => 0
  | .q_B_4_0_p0000, false => 0
  | .q_B_4_0_p0000, true => 0
  | .q_B_4_0_p00000, false => 0
  | .q_B_4_0_p00000, true => 0
  | .q_B_4_0_p00001, false => 0
  | .q_B_4_0_p00001, true => 0
  | .q_B_4_0_p0001, false => 0
  | .q_B_4_0_p0001, true => 0
  | .q_B_4_0_p00010, false => 0
  | .q_B_4_0_p00010, true => 0
  | .q_B_4_0_p00011, false => 0
  | .q_B_4_0_p00011, true => 0
  | .q_B_5_0_p, false => 0
  | .q_B_5_0_p, true => 0
  | .q_B_5_0_p0, false => 0
  | .q_B_5_0_p0, true => 0
  | .q_B_5_0_p00, false => 0
  | .q_B_5_0_p00, true => 0
  | .q_B_5_0_p000, false => 0
  | .q_B_5_0_p000, true => 0
  | .q_B_5_0_p0000, false => 0
  | .q_B_5_0_p0000, true => 0
  | .q_B_5_0_p00000, false => 0
  | .q_B_5_0_p00000, true => 0
  | .q_B_5_0_p00001, false => 0
  | .q_B_5_0_p00001, true => 0
  | .q_B_5_0_p0001, false => 0
  | .q_B_5_0_p0001, true => 0
  | .q_B_5_0_p00010, false => 0
  | .q_B_5_0_p00010, true => 0
  | .q_B_5_0_p00011, false => 0
  | .q_B_5_0_p00011, true => 0
  | .q_B_6_0_p, false => 0
  | .q_B_6_0_p, true => 0
  | .q_B_6_0_p0, false => 0
  | .q_B_6_0_p0, true => 0
  | .q_B_6_0_p00, false => 0
  | .q_B_6_0_p00, true => 0
  | .q_B_6_0_p000, false => 0
  | .q_B_6_0_p000, true => 0
  | .q_B_6_0_p0000, false => 0
  | .q_B_6_0_p0000, true => 0
  | .q_B_6_0_p00000, false => 0
  | .q_B_6_0_p00000, true => 0
  | .q_B_6_0_p00001, false => 0
  | .q_B_6_0_p00001, true => 0
  | .q_B_6_0_p0001, false => 0
  | .q_B_6_0_p0001, true => 0
  | .q_B_6_0_p00010, false => 0
  | .q_B_6_0_p00010, true => 0
  | .q_B_6_0_p00011, false => 0
  | .q_B_6_0_p00011, true => 0
  | .q_B_7_0_p, false => 0
  | .q_B_7_0_p, true => 0
  | .q_B_7_0_p0, false => 0
  | .q_B_7_0_p0, true => 0
  | .q_B_7_0_p00, false => 0
  | .q_B_7_0_p00, true => 0
  | .q_B_7_0_p000, false => 0
  | .q_B_7_0_p000, true => 0
  | .q_B_7_0_p0000, false => 0
  | .q_B_7_0_p0000, true => 0
  | .q_B_7_0_p00000, false => 0
  | .q_B_7_0_p00000, true => 0
  | .q_B_7_0_p00001, false => 0
  | .q_B_7_0_p00001, true => 0
  | .q_B_7_0_p0001, false => 0
  | .q_B_7_0_p0001, true => 0
  | .q_B_7_0_p00010, false => 0
  | .q_B_7_0_p00010, true => 0
  | .q_B_7_0_p00011, false => 0
  | .q_B_7_0_p00011, true => 0
  | .q_B_8_0_p, false => 0
  | .q_B_8_0_p, true => 0
  | .q_B_8_0_p0, false => 0
  | .q_B_8_0_p0, true => 0
  | .q_B_8_0_p00, false => 0
  | .q_B_8_0_p00, true => 0
  | .q_B_8_0_p000, false => 0
  | .q_B_8_0_p000, true => 0
  | .q_B_8_0_p0000, false => 0
  | .q_B_8_0_p0000, true => 0
  | .q_B_8_0_p00000, false => 0
  | .q_B_8_0_p00000, true => 0
  | .q_B_8_0_p00001, false => 0
  | .q_B_8_0_p00001, true => 0
  | .q_B_8_0_p0001, false => 0
  | .q_B_8_0_p0001, true => 0
  | .q_B_8_0_p00010, false => 0
  | .q_B_8_0_p00010, true => 0
  | .q_B_8_0_p00011, false => 0
  | .q_B_8_0_p00011, true => 0
  | .q_B_9_0_p, false => 0
  | .q_B_9_0_p, true => 0
  | .q_B_9_0_p0, false => 0
  | .q_B_9_0_p0, true => 0
  | .q_B_9_0_p00, false => 0
  | .q_B_9_0_p00, true => 0
  | .q_B_9_0_p000, false => 0
  | .q_B_9_0_p000, true => 0
  | .q_B_9_0_p0000, false => 0
  | .q_B_9_0_p0000, true => 0
  | .q_B_9_0_p00000, false => 0
  | .q_B_9_0_p00000, true => 0
  | .q_B_9_0_p00001, false => 0
  | .q_B_9_0_p00001, true => 0
  | .q_B_9_0_p0001, false => 0
  | .q_B_9_0_p0001, true => 0
  | .q_B_9_0_p00010, false => 0
  | .q_B_9_0_p00010, true => 0
  | .q_B_9_0_p00011, false => 0
  | .q_B_9_0_p00011, true => 0
  | .q_BAD, false => 0
  | .q_BAD, true => 0
  | .q_BODY_15_0_p, false => 0
  | .q_BODY_15_0_p, true => 0
  | .q_BODY_15_0_p0, false => 0
  | .q_BODY_15_0_p0, true => 0
  | .q_BODY_15_0_p00, false => 2
  | .q_BODY_15_0_p00, true => 0
  | .q_BODY_15_0_p000, false => 1
  | .q_BODY_15_0_p000, true => 1
  | .q_BODY_15_0_p0001, false => 1
  | .q_BODY_15_0_p0001, true => 1
  | .q_BODY_15_0_p00010, false => 1
  | .q_BODY_15_0_p00010, true => 1
  | .q_BODY_15_0_p001, false => 0
  | .q_BODY_15_0_p001, true => 0
  | .q_BODY_15_0_p0011, false => 0
  | .q_BODY_15_0_p0011, true => 0
  | .q_BODY_15_0_p00110, false => 0
  | .q_BODY_15_0_p00110, true => 0
  | .q_BODY_15_0_p00111, false => 0
  | .q_BODY_15_0_p00111, true => 0
  | .q_BODY_15_0_p01, false => 0
  | .q_BODY_15_0_p01, true => 0
  | .q_BODY_15_0_p010, false => 0
  | .q_BODY_15_0_p010, true => 0
  | .q_BODY_15_0_p0100, false => 0
  | .q_BODY_15_0_p0100, true => 0
  | .q_BODY_15_0_p01000, false => 0
  | .q_BODY_15_0_p01000, true => 0
  | .q_BODY_15_0_p01001, false => 0
  | .q_BODY_15_0_p01001, true => 0
  | .q_BODY_15_0_p0101, false => 0
  | .q_BODY_15_0_p0101, true => 0
  | .q_BODY_15_0_p01010, false => 0
  | .q_BODY_15_0_p01010, true => 0
  | .q_BODY_15_0_p01011, false => 0
  | .q_BODY_15_0_p01011, true => 0
  | .q_BODY_15_0_p1, false => 0
  | .q_BODY_15_0_p1, true => 0
  | .q_BODY_15_0_p10, false => 0
  | .q_BODY_15_0_p10, true => 0
  | .q_BODY_15_0_p100, false => 0
  | .q_BODY_15_0_p100, true => 0
  | .q_BODY_15_0_p1000, false => 0
  | .q_BODY_15_0_p1000, true => 0
  | .q_BODY_15_0_p10000, false => 0
  | .q_BODY_15_0_p10000, true => 0
  | .q_BODY_15_0_p10001, false => 0
  | .q_BODY_15_0_p10001, true => 0
  | .q_BODY_15_0_p1001, false => 0
  | .q_BODY_15_0_p1001, true => 0
  | .q_BODY_15_0_p10010, false => 0
  | .q_BODY_15_0_p10010, true => 0
  | .q_BODY_15_0_p10011, false => 0
  | .q_BODY_15_0_p10011, true => 0
  | .q_BODY_15_0_p101, false => 0
  | .q_BODY_15_0_p101, true => 0
  | .q_BODY_15_0_p1010, false => 0
  | .q_BODY_15_0_p1010, true => 0
  | .q_BODY_15_0_p10100, false => 0
  | .q_BODY_15_0_p10100, true => 0
  | .q_BODY_15_0_p10101, false => 0
  | .q_BODY_15_0_p10101, true => 0
  | .q_BODY_15_0_p1011, false => 0
  | .q_BODY_15_0_p1011, true => 0
  | .q_BODY_15_0_p10110, false => 0
  | .q_BODY_15_0_p10110, true => 0
  | .q_BODY_15_0_p10111, false => 0
  | .q_BODY_15_0_p10111, true => 0
  | .q_BODY_15_0_p11, false => 0
  | .q_BODY_15_0_p11, true => 0
  | .q_BODY_15_0_p110, false => 0
  | .q_BODY_15_0_p110, true => 0
  | .q_BODY_15_0_p1100, false => 0
  | .q_BODY_15_0_p1100, true => 0
  | .q_BODY_15_0_p11000, false => 0
  | .q_BODY_15_0_p11000, true => 0
  | .q_BODY_15_0_p11001, false => 0
  | .q_BODY_15_0_p11001, true => 0
  | .q_BODY_15_0_p1101, false => 0
  | .q_BODY_15_0_p1101, true => 0
  | .q_BODY_15_0_p11010, false => 0
  | .q_BODY_15_0_p11010, true => 0
  | .q_BODY_15_0_p11011, false => 0
  | .q_BODY_15_0_p11011, true => 0
  | .q_BODY_15_0_p111, false => 0
  | .q_BODY_15_0_p111, true => 0
  | .q_BODY_15_0_p1110, false => 0
  | .q_BODY_15_0_p1110, true => 0
  | .q_BODY_15_0_p11100, false => 0
  | .q_BODY_15_0_p11100, true => 0
  | .q_BODY_15_0_p11101, false => 0
  | .q_BODY_15_0_p11101, true => 0
  | .q_BODY_15_0_p1111, false => 0
  | .q_BODY_15_0_p1111, true => 0
  | .q_BODY_15_0_p11110, false => 0
  | .q_BODY_15_0_p11110, true => 0
  | .q_BODY_15_0_p11111, false => 0
  | .q_BODY_15_0_p11111, true => 0
  | .q_D0_0_0_p, false => 0
  | .q_D0_0_0_p, true => 0
  | .q_D0_0_0_p0, false => 0
  | .q_D0_0_0_p0, true => 0
  | .q_D0_0_0_p01, false => 0
  | .q_D0_0_0_p01, true => 0
  | .q_D0_0_0_p010, false => 0
  | .q_D0_0_0_p010, true => 0
  | .q_D0_0_0_p0101, false => 0
  | .q_D0_0_0_p0101, true => 0
  | .q_D0_0_0_p01010, false => 0
  | .q_D0_0_0_p01010, true => 0
  | .q_D0_0_0_p01011, false => 0
  | .q_D0_0_0_p01011, true => 0
  | .q_D1_0_0_p, false => 0
  | .q_D1_0_0_p, true => 0
  | .q_D1_0_0_p0, false => 0
  | .q_D1_0_0_p0, true => 0
  | .q_D1_0_0_p01, false => 0
  | .q_D1_0_0_p01, true => 0
  | .q_D1_0_0_p010, false => 0
  | .q_D1_0_0_p010, true => 0
  | .q_D1_0_0_p0101, false => 0
  | .q_D1_0_0_p0101, true => 0
  | .q_D1_0_0_p01010, false => 0
  | .q_D1_0_0_p01010, true => 0
  | .q_D1_0_0_p01011, false => 0
  | .q_D1_0_0_p01011, true => 0
  | .q_DONE_15_0_p, false => 1
  | .q_DONE_15_0_p, true => 1
  | .q_E_15_0_p, false => 1
  | .q_E_15_0_p, true => 1
  | .q_E_15_0_p0, false => 1
  | .q_E_15_0_p0, true => 1
  | .q_E_15_0_p00, false => 1
  | .q_E_15_0_p00, true => 1
  | .q_E_15_0_p001, false => 1
  | .q_E_15_0_p001, true => 1
  | .q_E_15_0_p0010, false => 1
  | .q_E_15_0_p0010, true => 1
  | .q_E_15_0_p00100, false => 1
  | .q_E_15_0_p00100, true => 1
  | .q_HEAD, false => 0
  | .q_HEAD, true => 0
  | .q_MARK_0_0_p, false => 0
  | .q_MARK_0_0_p, true => 0
  | .q_MARK_0_0_p0, false => 0
  | .q_MARK_0_0_p0, true => 0
  | .q_MARK_0_0_p00, false => 0
  | .q_MARK_0_0_p00, true => 0
  | .q_MARK_0_0_p000, false => 0
  | .q_MARK_0_0_p000, true => 0
  | .q_MARK_0_0_p0001, false => 0
  | .q_MARK_0_0_p0001, true => 0
  | .q_MARK_0_0_p00010, false => 0
  | .q_MARK_0_0_p00010, true => 0
  | .q_MARK_0_0_p00011, false => 0
  | .q_MARK_0_0_p00011, true => 0
  | .q_P_15_0_p, false => 1
  | .q_P_15_0_p, true => 1
  | .q_P_15_0_p0, false => 1
  | .q_P_15_0_p0, true => 1
  | .q_P_15_0_p00, false => 1
  | .q_P_15_0_p00, true => 1
  | .q_P_15_0_p000, false => 1
  | .q_P_15_0_p000, true => 1
  | .q_P_15_0_p0000, false => 1
  | .q_P_15_0_p0000, true => 1
  | .q_P_15_0_p00000, false => 1
  | .q_P_15_0_p00000, true => 1
  | .q_P_15_0_p00001, false => 1
  | .q_P_15_0_p00001, true => 1
  | .q_P_15_0_p0001, false => 1
  | .q_P_15_0_p0001, true => 1
  | .q_P_15_0_p00010, false => 1
  | .q_P_15_0_p00010, true => 1

/-- The state after the separator `S` of counter `i` (`1 ≤ i ≤ 15`): phase `B`. -/
def qB : Nat → QState
  | 1 => .q_B_1_0_p
  | 2 => .q_B_2_0_p
  | 3 => .q_B_3_0_p
  | 4 => .q_B_4_0_p
  | 5 => .q_B_5_0_p
  | 6 => .q_B_6_0_p
  | 7 => .q_B_7_0_p
  | 8 => .q_B_8_0_p
  | 9 => .q_B_9_0_p
  | 10 => .q_B_10_0_p
  | 11 => .q_B_11_0_p
  | 12 => .q_B_12_0_p
  | 13 => .q_B_13_0_p
  | 14 => .q_B_14_0_p
  | 15 => .q_B_15_0_p
  | _ => .q_BAD

/-- The state that reads the first separator of the counter block (phase `MARK`). -/
def qMark : QState := .q_MARK_0_0_p

/-- The state after the counter block (phase `BODY`, the header). -/
def qBody : QState := .q_BODY_15_0_p

/-- The 47 states of the PROBE6 driver. -/
inductive PState where
  | p_BAD
  | p_DONE_b0_seen1_p
  | p_DONE_b1_seen1_p
  | p_E_b0_seen1_p
  | p_E_b0_seen1_p0
  | p_E_b0_seen1_p00
  | p_E_b0_seen1_p001
  | p_E_b0_seen1_p0010
  | p_E_b0_seen1_p00100
  | p_E_b1_seen1_p
  | p_E_b1_seen1_p0
  | p_E_b1_seen1_p00
  | p_E_b1_seen1_p001
  | p_E_b1_seen1_p0010
  | p_E_b1_seen1_p00100
  | p_HEAD
  | p_P_b0_seen1_p
  | p_P_b0_seen1_p0
  | p_P_b0_seen1_p00
  | p_P_b0_seen1_p000
  | p_P_b0_seen1_p0000
  | p_P_b0_seen1_p00000
  | p_P_b0_seen1_p00001
  | p_P_b0_seen1_p0001
  | p_P_b0_seen1_p00010
  | p_P_b1_seen0_p
  | p_P_b1_seen0_p0
  | p_P_b1_seen0_p00
  | p_P_b1_seen0_p000
  | p_P_b1_seen0_p0000
  | p_P_b1_seen0_p00000
  | p_P_b1_seen0_p00001
  | p_P_b1_seen1_p
  | p_P_b1_seen1_p0
  | p_P_b1_seen1_p00
  | p_P_b1_seen1_p000
  | p_P_b1_seen1_p0000
  | p_P_b1_seen1_p00000
  | p_P_b1_seen1_p00001
  | p_P_b1_seen1_p0001
  | p_P_b1_seen1_p00010
  | p_S_b1_seen0_p
  | p_S_b1_seen0_p0
  | p_S_b1_seen0_p00
  | p_S_b1_seen0_p000
  | p_S_b1_seen0_p0001
  | p_S_b1_seen0_p00010
  deriving DecidableEq, Repr

/-- One bit-level PROBE6 step: `(written bit, next state)`. -/
def pdelta : PState → Bool → Bool × PState
  | .p_BAD, false => (false, .p_BAD)
  | .p_BAD, true => (true, .p_BAD)
  | .p_DONE_b0_seen1_p, false => (false, .p_BAD)
  | .p_DONE_b0_seen1_p, true => (true, .p_BAD)
  | .p_DONE_b1_seen1_p, false => (false, .p_BAD)
  | .p_DONE_b1_seen1_p, true => (true, .p_BAD)
  | .p_E_b0_seen1_p, false => (false, .p_E_b0_seen1_p0)
  | .p_E_b0_seen1_p, true => (true, .p_BAD)
  | .p_E_b0_seen1_p0, false => (false, .p_E_b0_seen1_p00)
  | .p_E_b0_seen1_p0, true => (true, .p_BAD)
  | .p_E_b0_seen1_p00, false => (false, .p_BAD)
  | .p_E_b0_seen1_p00, true => (true, .p_E_b0_seen1_p001)
  | .p_E_b0_seen1_p001, false => (false, .p_E_b0_seen1_p0010)
  | .p_E_b0_seen1_p001, true => (true, .p_BAD)
  | .p_E_b0_seen1_p0010, false => (false, .p_E_b0_seen1_p00100)
  | .p_E_b0_seen1_p0010, true => (true, .p_BAD)
  | .p_E_b0_seen1_p00100, false => (false, .p_DONE_b0_seen1_p)
  | .p_E_b0_seen1_p00100, true => (true, .p_BAD)
  | .p_E_b1_seen1_p, false => (false, .p_E_b1_seen1_p0)
  | .p_E_b1_seen1_p, true => (true, .p_BAD)
  | .p_E_b1_seen1_p0, false => (false, .p_E_b1_seen1_p00)
  | .p_E_b1_seen1_p0, true => (true, .p_BAD)
  | .p_E_b1_seen1_p00, false => (false, .p_BAD)
  | .p_E_b1_seen1_p00, true => (true, .p_E_b1_seen1_p001)
  | .p_E_b1_seen1_p001, false => (false, .p_E_b1_seen1_p0010)
  | .p_E_b1_seen1_p001, true => (true, .p_BAD)
  | .p_E_b1_seen1_p0010, false => (false, .p_E_b1_seen1_p00100)
  | .p_E_b1_seen1_p0010, true => (true, .p_BAD)
  | .p_E_b1_seen1_p00100, false => (false, .p_DONE_b1_seen1_p)
  | .p_E_b1_seen1_p00100, true => (true, .p_BAD)
  | .p_HEAD, false => (false, .p_BAD)
  | .p_HEAD, true => (true, .p_S_b1_seen0_p)
  | .p_P_b0_seen1_p, false => (false, .p_P_b0_seen1_p0)
  | .p_P_b0_seen1_p, true => (true, .p_BAD)
  | .p_P_b0_seen1_p0, false => (false, .p_P_b0_seen1_p00)
  | .p_P_b0_seen1_p0, true => (true, .p_BAD)
  | .p_P_b0_seen1_p00, false => (false, .p_P_b0_seen1_p000)
  | .p_P_b0_seen1_p00, true => (true, .p_BAD)
  | .p_P_b0_seen1_p000, false => (false, .p_P_b0_seen1_p0000)
  | .p_P_b0_seen1_p000, true => (true, .p_P_b0_seen1_p0001)
  | .p_P_b0_seen1_p0000, false => (false, .p_P_b0_seen1_p00000)
  | .p_P_b0_seen1_p0000, true => (true, .p_P_b0_seen1_p00001)
  | .p_P_b0_seen1_p00000, false => (false, .p_P_b0_seen1_p)
  | .p_P_b0_seen1_p00000, true => (true, .p_BAD)
  | .p_P_b0_seen1_p00001, false => (false, .p_P_b0_seen1_p)
  | .p_P_b0_seen1_p00001, true => (true, .p_BAD)
  | .p_P_b0_seen1_p0001, false => (false, .p_P_b0_seen1_p00010)
  | .p_P_b0_seen1_p0001, true => (true, .p_BAD)
  | .p_P_b0_seen1_p00010, false => (false, .p_E_b0_seen1_p)
  | .p_P_b0_seen1_p00010, true => (true, .p_BAD)
  | .p_P_b1_seen0_p, false => (false, .p_P_b1_seen0_p0)
  | .p_P_b1_seen0_p, true => (true, .p_BAD)
  | .p_P_b1_seen0_p0, false => (false, .p_P_b1_seen0_p00)
  | .p_P_b1_seen0_p0, true => (true, .p_BAD)
  | .p_P_b1_seen0_p00, false => (false, .p_P_b1_seen0_p000)
  | .p_P_b1_seen0_p00, true => (true, .p_BAD)
  | .p_P_b1_seen0_p000, false => (false, .p_P_b1_seen0_p0000)
  | .p_P_b1_seen0_p000, true => (true, .p_BAD)
  | .p_P_b1_seen0_p0000, false => (true, .p_P_b1_seen0_p00000)
  | .p_P_b1_seen0_p0000, true => (false, .p_P_b1_seen0_p00001)
  | .p_P_b1_seen0_p00000, false => (false, .p_P_b1_seen1_p)
  | .p_P_b1_seen0_p00000, true => (true, .p_BAD)
  | .p_P_b1_seen0_p00001, false => (false, .p_P_b0_seen1_p)
  | .p_P_b1_seen0_p00001, true => (true, .p_BAD)
  | .p_P_b1_seen1_p, false => (false, .p_P_b1_seen1_p0)
  | .p_P_b1_seen1_p, true => (true, .p_BAD)
  | .p_P_b1_seen1_p0, false => (false, .p_P_b1_seen1_p00)
  | .p_P_b1_seen1_p0, true => (true, .p_BAD)
  | .p_P_b1_seen1_p00, false => (false, .p_P_b1_seen1_p000)
  | .p_P_b1_seen1_p00, true => (true, .p_BAD)
  | .p_P_b1_seen1_p000, false => (false, .p_P_b1_seen1_p0000)
  | .p_P_b1_seen1_p000, true => (true, .p_P_b1_seen1_p0001)
  | .p_P_b1_seen1_p0000, false => (true, .p_P_b1_seen1_p00000)
  | .p_P_b1_seen1_p0000, true => (false, .p_P_b1_seen1_p00001)
  | .p_P_b1_seen1_p00000, false => (false, .p_P_b1_seen1_p)
  | .p_P_b1_seen1_p00000, true => (true, .p_BAD)
  | .p_P_b1_seen1_p00001, false => (false, .p_P_b0_seen1_p)
  | .p_P_b1_seen1_p00001, true => (true, .p_BAD)
  | .p_P_b1_seen1_p0001, false => (false, .p_P_b1_seen1_p00010)
  | .p_P_b1_seen1_p0001, true => (true, .p_BAD)
  | .p_P_b1_seen1_p00010, false => (false, .p_E_b1_seen1_p)
  | .p_P_b1_seen1_p00010, true => (true, .p_BAD)
  | .p_S_b1_seen0_p, false => (false, .p_S_b1_seen0_p0)
  | .p_S_b1_seen0_p, true => (true, .p_BAD)
  | .p_S_b1_seen0_p0, false => (false, .p_S_b1_seen0_p00)
  | .p_S_b1_seen0_p0, true => (true, .p_BAD)
  | .p_S_b1_seen0_p00, false => (false, .p_S_b1_seen0_p000)
  | .p_S_b1_seen0_p00, true => (true, .p_BAD)
  | .p_S_b1_seen0_p000, false => (false, .p_BAD)
  | .p_S_b1_seen0_p000, true => (true, .p_S_b1_seen0_p0001)
  | .p_S_b1_seen0_p0001, false => (false, .p_S_b1_seen0_p00010)
  | .p_S_b1_seen0_p0001, true => (true, .p_BAD)
  | .p_S_b1_seen0_p00010, false => (false, .p_P_b1_seen0_p)
  | .p_S_b1_seen0_p00010, true => (true, .p_BAD)

/-- The initial PROBE6 state. -/
def pInitial : PState := .p_HEAD

/-- The value-field state with borrow `b` after `seen` digits (phase `P`);
`p_BAD` for the impossible pair (no borrow before a digit). -/
def pP : Bool → Bool → PState
  | true, false => .p_P_b1_seen0_p
  | true, true => .p_P_b1_seen1_p
  | false, true => .p_P_b0_seen1_p
  | false, false => .p_BAD

/-- The state reading the end symbol with final borrow `b` (phase `E`). -/
def pE : Bool → PState
  | true => .p_E_b1_seen1_p
  | false => .p_E_b0_seen1_p

/-- The final state with final borrow `b` (phase `DONE`). -/
def pDone : Bool → PState
  | true => .p_DONE_b1_seen1_p
  | false => .p_DONE_b0_seen1_p

/-- The reset key after a PROBE6 pass. -/
inductive PKey where
  | cont
  | term
  | none
  deriving DecidableEq, Repr

/-- The reset key exposed after a PROBE6 pass ending in a state. -/
def pkey : PState → PKey
  | .p_BAD => .none
  | .p_DONE_b0_seen1_p => .cont
  | .p_DONE_b1_seen1_p => .term
  | .p_E_b0_seen1_p => .none
  | .p_E_b0_seen1_p0 => .none
  | .p_E_b0_seen1_p00 => .none
  | .p_E_b0_seen1_p001 => .none
  | .p_E_b0_seen1_p0010 => .none
  | .p_E_b0_seen1_p00100 => .none
  | .p_E_b1_seen1_p => .none
  | .p_E_b1_seen1_p0 => .none
  | .p_E_b1_seen1_p00 => .none
  | .p_E_b1_seen1_p001 => .none
  | .p_E_b1_seen1_p0010 => .none
  | .p_E_b1_seen1_p00100 => .none
  | .p_HEAD => .none
  | .p_P_b0_seen1_p => .none
  | .p_P_b0_seen1_p0 => .none
  | .p_P_b0_seen1_p00 => .none
  | .p_P_b0_seen1_p000 => .none
  | .p_P_b0_seen1_p0000 => .none
  | .p_P_b0_seen1_p00000 => .none
  | .p_P_b0_seen1_p00001 => .none
  | .p_P_b0_seen1_p0001 => .none
  | .p_P_b0_seen1_p00010 => .none
  | .p_P_b1_seen0_p => .none
  | .p_P_b1_seen0_p0 => .none
  | .p_P_b1_seen0_p00 => .none
  | .p_P_b1_seen0_p000 => .none
  | .p_P_b1_seen0_p0000 => .none
  | .p_P_b1_seen0_p00000 => .none
  | .p_P_b1_seen0_p00001 => .none
  | .p_P_b1_seen1_p => .none
  | .p_P_b1_seen1_p0 => .none
  | .p_P_b1_seen1_p00 => .none
  | .p_P_b1_seen1_p000 => .none
  | .p_P_b1_seen1_p0000 => .none
  | .p_P_b1_seen1_p00000 => .none
  | .p_P_b1_seen1_p00001 => .none
  | .p_P_b1_seen1_p0001 => .none
  | .p_P_b1_seen1_p00010 => .none
  | .p_S_b1_seen0_p => .none
  | .p_S_b1_seen0_p0 => .none
  | .p_S_b1_seen0_p00 => .none
  | .p_S_b1_seen0_p000 => .none
  | .p_S_b1_seen0_p0001 => .none
  | .p_S_b1_seen0_p00010 => .none

end Tile.Construction.Prefix.Q6serGen


