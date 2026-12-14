-- Prove2me | Definitions.hex_82.hex_4e.Def_sudoku16_xor_weight55_input_recipe
-- name    : sudoku16_xor_weight55_input_recipe
-- status  : Definition
-- author  : @Brian Carpenter
-- created : 2026-12-14T21:53:21.006191+00:00
-- url     : https://prove2.me/theorems/824e9432-2036-5f9a-b38b-4a4bc648d930
-- title:
--   Geometric input checks for the weight-55 XOR Sudoku refutation
-- statement:
--   Any assignment satisfying the weight-55 trace CNF satisfies each bitmask clause whose geometric recipe passes the public checker. The three recipes certify translated hits, panel-capacity exclusions, and exclusions from all admissible five-cell panel shapes.
-- source:
--   Weight-55 kernel certificate, https://prove2.me/theorems/47667158-e240-507f-af08-2a0dc800e2ba , submission c3f44e16-276e-4239-afc4-23fb38b9f5ca.

import Definitions.hex_51.hex_5b.Def_sudoku16_xor_weight55_trace_cnf
import Mathlib.Data.Nat.Bits
open Xor84PublicCases.Sudoku81 Weight55CNF Xor84PublicCases.Xor84ShortPanel Xor84PublicCases.Xor84Incidence

namespace ReplayGeom
def selectedBit (a : Nat → Bool) (p : Cell) :=
  if outer p = anchor then canonical.testBit (pairIndex (inner p)) else a (idx p)
def rows (a : Nat → Bool) (k : Pair) := Finset.univ.filter fun j : Pair => selectedBit a (slot true k j)


end ReplayGeom
open Xor84PublicCases.Sudoku81 Weight55CNF
namespace ReplayPanel
def trades : List Nat := [0x33,0xcc,0x505,0x660,0x990,0xa0a,0x3300,0x5050,0x6006,0x7deb,0x7ebd,0x9009,0xa0a0,0xbd7e,0xbed7,0xcc00,0xd7be,0xdbe7,0xe7db,0xeb7d]
def shapes : List Nat := [0x1483,0x1486,0x148a,0x1492,0x14a2,0x14c2,0x1582,0x1682,0x1825,0x1826,0x182c,0x1834,0x1864,0x18a4,0x1924,0x1a24,0x1c24,0x1c82,0x2419,0x241a,0x241c,0x2438,0x2458,0x2498,0x2518,0x2618,0x2843,0x2845,0x2849,0x2851,0x2861,0x28c1,0x2941,0x2a41,0x2c18,0x2c41,0x3418,0x3482,0x3824,0x3841,0x4129,0x412a,0x412c,0x4138,0x4168,0x41a8,0x4283,0x4285,0x4289,0x4291,0x42a1,0x42c1,0x4328,0x4381,0x4528,0x4681,0x4928,0x4a81,0x5128,0x5281,0x5482,0x5824,0x6128,0x6281,0x6418,0x6841,0x8143,0x8146,0x814a,0x8152,0x8162,0x81c2,0x8215,0x8216,0x821c,0x8234,0x8254,0x8294,0x8314,0x8342,0x8542,0x8614,0x8942,0x8a14,0x9142,0x9214,0x9482,0x9824,0xa142,0xa214,0xa418,0xa841,0xc128,0xc142,0xc214,0xc281]
def word : List Pair → Nat
  | [] => 0
  | j::js => (2^pairIndex j) ||| word js
def legal (w : Nat) := trades.all fun e => (w &&& e) != 0
def catalogue := ((pairs.sublistsLen 5).map word).filter legal
end ReplayPanel

namespace FastRUP
def holds (a : Nat → Bool) (i : Nat) : Bool := if i % 2 = 0 then a (i / 2) else !(a (i / 2))
def Sat (a : Nat → Bool) (c : Nat) : Prop := ∃ i, c.testBit i = true ∧ holds a i = true
end FastRUP
open ReplayGeom ReplayPanel
namespace Input55
def pattern (u : Nat) := Finset.univ.filter fun j : Pair => u.testBit (pairIndex j) = true
def missingFor (u : Nat) (s : Finset Pair) := ¬ pattern u ⊆ s

def excluded (u : Nat) := shapes.all fun s => (u &&& s) != u
def key (n : Nat) := Xor84PublicCases.Xor84Global.pair n
private def digit (n : Nat) : Q := ⟨n%4, Nat.mod_lt _ (by decide)⟩
def cell (n : Nat) : Cell := (digit (n/64),digit (n/16),digit (n/4),digit n)
abbrev forPos (c : Nat) (p : Cell) := if outer p = anchor then
  canonical.testBit (pairIndex (inner p)) = false else c.testBit (2*idx p) = true
def negCheck (k u c : Nat) := decide (∀ j : Pair, u.testBit (pairIndex j) = true →
      c.testBit (2*idx (slot true (key k) j)+1) = true)
def isExcess (k u : Nat) := decide (cap (key k) < (pattern u).card)
def keyFree (k : Nat) := decide (key k ≠ anchor)

end Input55
namespace Xor55Public
open Input55 ReplayGeom ReplayPanel
def mask : Nat → Nat
  | 0 => 0x30000000000000003
  | 1 => 0x500000000000000000000000000000005
  | 2 => 0x9000000000000000000000000000000000000000000000009
  | 3 => 0x110011
  | 4 => 0x10100000101
  | 5 => 0x1001000000001001
  | 6 => 0x2100120000000000120021
  | 7 => 0x41001400000000000000000000000000140041
  | 8 => 0x810018000000000000000000000000000000000000000000180081
  | 9 => 0x201000001020000010200000201
  | 10 => 0x4010000010400000000000000000000010400000401
  | 11 => 0x80100000108000000000000000000000000000000000000010800000801
  | 12 => 0x20010000000010021002000000002001
  | 13 => 0x400100000000100400000000000000001004000000004001
  | 14 => 0x8001000000001008000000000000000000000000000000001008000000008001
  | 15 => 0xb000000000000000e000000000000000d0000000000000007
  | 16 => 0xd000000000000000b000000000000000e0000000000000007
  | 17 => 0x3100320000000000230013
  | 18 => 0x301000003020000020300000103
  | 19 => 0x30010000000030022003000000001003
  | 20 => 0x51005400000000000000000000000000450015
  | 21 => 0x5010000050400000000000000000000040500000105
  | 22 => 0x500100000000500400000000000000004005000000001005
  | 23 => 0x910098000000000000000000000000000000000000000000890019
  | 24 => 0x90100000908000000000000000000000000000000000000080900000109
  | 25 => 0x9001000000009008000000000000000000000000000000008009000000001009
  | 26 => 0x1011111011010111
  | 27 => 0x1101101111100111
  | _ => 0
def zs : Nat → List Nat
  | 0 => [0, 1, 64, 65]
  | 1 => [0, 2, 128, 130]
  | 2 => [0, 3, 192, 195]
  | 3 => [0, 4, 16, 20]
  | 4 => [0, 8, 32, 40]
  | 5 => [0, 12, 48, 60]
  | 6 => [0, 5, 17, 20, 65, 68, 80, 85]
  | 7 => [0, 6, 18, 20, 130, 132, 144, 150]
  | 8 => [0, 7, 19, 20, 195, 196, 208, 215]
  | 9 => [0, 9, 33, 40, 65, 72, 96, 105]
  | 10 => [0, 10, 34, 40, 130, 136, 160, 170]
  | 11 => [0, 11, 35, 40, 195, 200, 224, 235]
  | 12 => [0, 13, 49, 60, 65, 76, 112, 125]
  | 13 => [0, 14, 50, 60, 130, 140, 176, 190]
  | 14 => [0, 15, 51, 60, 195, 204, 240, 255]
  | 15 => [0, 1, 2, 64, 66, 67, 129, 130, 131, 192, 193, 195]
  | 16 => [0, 1, 2, 65, 66, 67, 128, 129, 131, 192, 194, 195]
  | 17 => [0, 1, 4, 16, 17, 21, 65, 68, 69, 80, 84, 85]
  | 18 => [0, 1, 8, 32, 33, 41, 65, 72, 73, 96, 104, 105]
  | 19 => [0, 1, 12, 48, 49, 61, 65, 76, 77, 112, 124, 125]
  | 20 => [0, 2, 4, 16, 18, 22, 130, 132, 134, 144, 148, 150]
  | 21 => [0, 2, 8, 32, 34, 42, 130, 136, 138, 160, 168, 170]
  | 22 => [0, 2, 12, 48, 50, 62, 130, 140, 142, 176, 188, 190]
  | 23 => [0, 3, 4, 16, 19, 23, 195, 196, 199, 208, 212, 215]
  | 24 => [0, 3, 8, 32, 35, 43, 195, 200, 203, 224, 232, 235]
  | 25 => [0, 3, 12, 48, 51, 63, 195, 204, 207, 240, 252, 255]
  | 26 => [0, 4, 8, 16, 24, 28, 36, 40, 44, 48, 52, 60]
  | 27 => [0, 4, 8, 20, 24, 28, 32, 36, 44, 48, 56, 60]
  | _ => []
def valid (kind k u c : Nat) : Bool :=
  if kind = 0 then decide (k < 28) && retained (mask k) (cell u) &&
    (zs k).all (fun i => decide (forPos c (shift (cell i) (cell u))))
  else if kind = 1 then keyFree k && isExcess k u && negCheck k u c
  else decide (0 < k ∧ k < 16 ∧ k ≠ 2 ∧ k ≠ 5) && keyFree k && decide (u < 65536) && excluded u && negCheck k u c
end Xor55Public


