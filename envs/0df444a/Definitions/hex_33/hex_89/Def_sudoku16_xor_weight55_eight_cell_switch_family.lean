-- Prove2me | Definitions.hex_33.hex_89.Def_sudoku16_xor_weight55_eight_cell_switch_family
-- name    : sudoku16_xor_weight55_eight_cell_switch_family
-- status  : Definition
-- author  : @Brian Carpenter
-- created : 2026-12-14T23:44:14.18054+00:00
-- url     : https://prove2.me/theorems/3389094e-1f59-5d60-a31e-d984f97ca5f9
-- title:
--   Three independent switches on the eight-cell branch
-- statement:
--   The branch fixes inner positions 1, 6, 8, 15 on panels 1 and 6 to true. Two switches flip disjoint sets of 16 and 56 cells. Equal panel-word labels admit a third switch on a further 16 cells. The nine base words and the catalogue index for each switch choice use the public 256-cell indexing.
-- source:
--   Weight-55 kernel certificate, https://prove2.me/theorems/47667158-e240-507f-af08-2a0dc800e2ba , submission c3f44e16-276e-4239-afc4-23fb38b9f5ca.

import Definitions.hex_9e.hex_39.Def_sudoku16_xor_weight55_exterior_panel_keys
namespace Weight55Switch
def seed (k : Nat) : Nat :=
  (if k < 4 then (if k < 2 then (if k < 1 then 0x5 else 0x19) else (if k < 3 then 0x21 else 0x3d)) else (if k < 6 then (if k < 5 then 0x46 else 0x5a) else (if k < 7 then 0x62 else 0x7e)))
def Anchored (a : Nat → Bool) := ∀ j : Fin 8, a (seed j.val) = true
def base (k : Nat) : Nat :=
  (if k < 4 then (if k < 2 then (if k < 1 then 0x8234434888433481248558221258852851800885450880502818811222811821 else 0x8434432818433488218558824258852250800845850880512918811222811820) else (if k < 3 then 0x8234434818433488288558124258852254800805850880512118819222811820 else 0x8434431828433488218558428258852250800885450880512918812212811820)) else (if k < 6 then (if k < 5 then 0x8234438848433481248558122258852851800845850880502818812212811821 else 0x8234431848433488288558421258852254800885050880512118812292811820) else (if k < 7 then 0x8134434828433488248558128258852258800805450880512218819212811820 else (if k < 8 then 0x8134432848433488248558821258852258800845050880512218811292811820 else 0x8834432848433481218558422258852854800815850880502218818212811821))))
def extra (k : Nat) : Nat :=
  (if k < 1 then 0x600006000000000060000600000000009000090000000000900009000000000 else (if k < 2 then 0x600000060000000060000006000000009000000900000000900000090000000 else 0x6060000000000000606000000000000090900000000000009090000000))
def flipA : Nat := 0x4444000044440000000000000000000011110000111100
def flipB : Nat := 0x77770000777700009999000099990000888800008888000088880000888800
def choices (i j : Fin 3) : Nat := if i=j then 8 else 4
def layoutMask (i j : Fin 3) (s : Fin (choices i j)) : Nat :=
  base (3*i.val+j.val) ^^^ (if s.val.testBit 0 then flipA else 0) ^^^
  (if s.val.testBit 1 then flipB else 0) ^^^ (if s.val.testBit 2 then extra i.val else 0)
def offset (k : Nat) : Nat :=
  (if k < 4 then (if k < 2 then (if k < 1 then 0x0 else 0x8) else (if k < 3 then 0xc else 0x10)) else (if k < 6 then (if k < 5 then 0x14 else 0x1c) else (if k < 7 then 0x20 else (if k < 8 then 0x24 else 0x28))))
def catalogueIndex (k : Nat) : Nat :=
  (if k < 24 then (if k < 12 then (if k < 6 then (if k < 3 then (if k < 1 then 0xe3 else (if k < 2 then 0xe5 else 0xf0)) else (if k < 4 then 0xf1 else (if k < 5 then 0x100 else 0x102))) else (if k < 9 then (if k < 7 then 0x112 else (if k < 8 then 0x113 else 0xfa)) else (if k < 10 then 0xfb else (if k < 11 then 0x10e else 0x110)))) else (if k < 18 then (if k < 15 then (if k < 13 then 0xdf else (if k < 14 then 0xe0 else 0xed)) else (if k < 16 then 0xee else (if k < 17 then 0xf7 else 0xf8))) else (if k < 21 then (if k < 19 then 0x109 else (if k < 20 then 0x10b else 0xe7)) else (if k < 22 then 0xe8 else (if k < 23 then 0xf3 else 0xf4))))) else (if k < 36 then (if k < 30 then (if k < 27 then (if k < 25 then 0x104 else (if k < 26 then 0x105 else 0x116)) else (if k < 28 then 0x117 else (if k < 29 then 0xda else 0xdd))) else (if k < 33 then (if k < 31 then 0xea else (if k < 32 then 0xeb else 0xcd)) else (if k < 34 then 0xce else (if k < 35 then 0xd4 else 0xd5)))) else (if k < 42 then (if k < 39 then (if k < 37 then 0xc9 else (if k < 38 then 0xcb else 0xd0)) else (if k < 40 then 0xd1 else (if k < 41 then 0x11a else 0x11b))) else (if k < 45 then (if k < 43 then 0x123 else (if k < 44 then 0x125 else 0x11e)) else (if k < 46 then 0x11f else (if k < 47 then 0x128 else 0x12a))))))
def entry (i j : Fin 3) (s : Fin (choices i j)) : Fin 397 :=
  ⟨catalogueIndex (offset (3*i.val+j.val) + s.val) % 397, Nat.mod_lt _ (by decide)⟩
end Weight55Switch


