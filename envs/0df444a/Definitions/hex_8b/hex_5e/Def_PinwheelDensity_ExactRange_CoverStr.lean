-- Prove2me | Definitions.hex_8b.hex_5e.Def_PinwheelDensity_ExactRange_CoverStr
-- name    : PinwheelDensity_ExactRange_CoverStr
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T11:24:39.700259+00:00
-- url     : https://prove2.me/theorems/8b5e6b2c-3a0b-5b50-9a3e-a4c42cfb27f9
-- title:
--   Compact numeric code for coverage trees
-- statement:
--   A decoder for coverage trees (`CTree`) stored as one natural number. The number is read as a stream of 7-bit symbols, least significant first. Numbers are written in base 32 with digit symbols $48+d$ (more digits follow) and $80+d$ (last digit). Tree nodes are written in prefix order: $112$ empty, $113$ box, $114$ hole, and $115$/$116$ a split with a non-strict/strict left bound. `natTree N` returns the decoded tree. Coverage proofs evaluate `checkTree` on it with `decide +kernel`, so the decoder itself needs no correctness proof: the check is made on whatever tree it produces.
-- source:
--   Pinwheel coverage certificates (paper 387, Appendix C)

import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck

namespace PinwheelDensity.ExactRange.Cover

/-- Read one base-32 number from the 7-bit symbol stream `N` (least significant symbol first):
symbol `48 + d` is a non-final digit `d`, symbol `80 + d` the final digit `d`. -/
def nNum : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, N, acc => (acc, N)
  | f + 1, N, acc =>
    if N % 128 < 80 then nNum f (N / 128) (acc * 32 + (N % 128 - 48))
    else (acc * 32 + (N % 128 - 80), N / 128)

/-- Decode a coverage tree in prefix code from the symbol stream `N` (`112` empty, `113 k` box,
`114 k` hole, `115 i a b L R` / `116 i a b L R` split with non-strict / strict left bound).
The first argument bounds the depth. -/
def nTree : ℕ → ℕ → CTree × ℕ
  | 0, N => (CTree.empty, N)
  | n + 1, N =>
    if N % 128 = 112 then (CTree.empty, N / 128)
    else if N % 128 = 113 then
      match nNum 16 (N / 128) 0 with
      | (k, r) => (CTree.box k, r)
    else if N % 128 = 114 then
      match nNum 16 (N / 128) 0 with
      | (k, r) => (CTree.hole k, r)
    else
      match nNum 16 (N / 128) 0 with
      | (i, r1) =>
        match nNum 16 r1 0 with
        | (a, r2) =>
          match nNum 16 r2 0 with
          | (b, r3) =>
            match nTree n r3 with
            | (l, r4) =>
              match nTree n r4 with
              | (rr, r5) => (CTree.split i a b (decide (N % 128 = 116)) l rr, r5)

/-- The tree coded by the natural number `N`. -/
def natTree (N : ℕ) : CTree := (nTree 100000 N).1

end PinwheelDensity.ExactRange.Cover


