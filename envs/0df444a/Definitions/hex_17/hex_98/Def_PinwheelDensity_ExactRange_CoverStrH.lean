-- Prove2me | Definitions.hex_17.hex_98.Def_PinwheelDensity_ExactRange_CoverStrH
-- name    : PinwheelDensity_ExactRange_CoverStrH
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T11:34:33.176484+00:00
-- url     : https://prove2.me/theorems/17984500-044d-4fd2-bc52-7b7ba629c7c9
-- title:
--   Numeric decoder for coverage hole lists
-- statement:
--   Decoders for coverage-certificate hole lists stored as natural-number codes. A code is read as a sequence of base-$128$ symbols, least significant first. A rational bound $a/b$ is stored as a flag symbol ($117$ means strict), followed by $a$ and $b$ in the base-$32$ digit code of `nNum`. A region is a list of (lower, upper) bound pairs ended by symbol $122$. A hole list is a list of (region, coverage tree) pairs, with trees in the `nTree` code, ended by symbol $122$.
--
--   `natHoles N` decodes such a list. It is used only to store certificate data compactly; its correctness is irrelevant to soundness, since every decoded list is re-checked by `checkTree` in the proofs that use it.
-- source:
--   Fujiwara–Gutowski–Ouchi–Wolff (mission resource 885), Section 3; certificate data encoding

import Definitions.hex_8b.hex_5e.Def_PinwheelDensity_ExactRange_CoverStr

namespace PinwheelDensity.ExactRange.Cover

/-- Decode a rational bound: flag symbol (117 = strict), numerator, denominator. -/
def nQB (N : ℕ) : QB × ℕ :=
  match nNum 16 (N / 128) 0 with
  | (a, r) => match nNum 16 r 0 with
    | (b, r2) => (⟨a, b, decide (N % 128 = 117)⟩, r2)

/-- Decode a region: a list of (lower, upper) bound pairs terminated by symbol 122. -/
def nReg : ℕ → ℕ → Region × ℕ
  | 0, N => ([], N)
  | f + 1, N =>
    if N % 128 = 122 then ([], N / 128)
    else match nQB N with
      | (lo, r) => match nQB r with
        | (hi, r2) => match nReg f r2 with
          | (rest, r3) => ((lo, hi) :: rest, r3)

/-- Decode a list of (region, coverage tree) pairs terminated by symbol 122. -/
def nHoles : ℕ → ℕ → List (Region × CTree)
  | 0, _ => []
  | f + 1, N =>
    if N % 128 = 122 then []
    else match nReg 64 N with
      | (R, r) => match nTree 100000 r with
        | (t, r2) => (R, t) :: nHoles f r2

/-- Decode a hole list from its numeric code. -/
def natHoles (N : ℕ) : List (Region × CTree) := nHoles 100000 N

end PinwheelDensity.ExactRange.Cover


