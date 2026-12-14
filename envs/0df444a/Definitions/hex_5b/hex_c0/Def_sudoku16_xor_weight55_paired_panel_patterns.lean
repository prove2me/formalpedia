-- Prove2me | Definitions.hex_5b.hex_c0.Def_sudoku16_xor_weight55_paired_panel_patterns
-- name    : sudoku16_xor_weight55_paired_panel_patterns
-- status  : Definition
-- author  : @Brian Carpenter
-- created : 2026-12-14T22:11:22.823852+00:00
-- url     : https://prove2.me/theorems/5bc08a90-5bd0-52fd-92f0-b242f6b5c15d
-- title:
--   Twenty-eight candidate words for the paired weight-55 panels
-- statement:
--   The masks list five-cell restrictions to panels with outer coordinates (1,3) and (3,1) in the weight-55 two-cell trace formula. Matches means agreement on all sixteen inner coordinates.
-- source:
--   Weight-55 kernel certificate, https://prove2.me/theorems/47667158-e240-507f-af08-2a0dc800e2ba , submission c3f44e16-276e-4239-afc4-23fb38b9f5ca.

import Mathlib.Data.Nat.Bits
namespace Weight55Panels

/-- Cell index in panel k and inner position j, in the trace formula ordering. -/
def index (k j : Nat) := 64*(k/4) + 16*(j/4) + 4*(j%4) + k%4
def Matches (a : Nat → Bool) (k w : Nat) : Prop :=
  ∀ j : Fin 16, a (index k j.val) = w.testBit j.val
def patterns : List Nat := [0x1492, 0x1682, 0x182c, 0x1834, 0x18a4, 0x1a24, 0x1c82, 0x241c, 0x2498, 0x2618, 0x2c18, 0x3418, 0x3482, 0x3824, 0x412c, 0x41a8, 0x4328, 0x4928, 0x5482, 0x5824, 0x6128, 0x6418, 0x821c, 0x8294, 0x8a14, 0x9214, 0xa214, 0xc214]
end Weight55Panels


