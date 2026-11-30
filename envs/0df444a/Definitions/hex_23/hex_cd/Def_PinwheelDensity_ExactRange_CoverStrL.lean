-- Prove2me | Definitions.hex_23.hex_cd.Def_PinwheelDensity_ExactRange_CoverStrL
-- name    : PinwheelDensity_ExactRange_CoverStrL
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T11:46:43.255131+00:00
-- url     : https://prove2.me/theorems/23cdd468-3b28-5468-8a0d-a214890178f6
-- title:
--   Chunked numeric decoder for coverage certificates
-- statement:
--   Stream decoders for coverage-certificate data stored as lists of natural-number chunks. Each chunk is read as a sequence of base-$128$ symbols, least significant first. Symbols are nonzero, so a chunk is exhausted exactly when it reaches $0$, and reading then continues with the next chunk. Numbers use base-$32$ digits: non-final digits are stored as $48+d$, the final digit as $80+d$.
--
--   A coverage tree is stored in prefix code. Symbol $112$ is an empty leaf, $113\,k$ is box $k$, and $114\,k$ is hole $k$. Symbol $115$ or $116$, followed by $i, a, b$ and two subtrees, is a split on coordinate $i$ at threshold $a/b$, non-strict or strict respectively. A hole list is a sequence of (region, tree) pairs ended by symbol $122$. A region is a sequence of (lower, upper) rational bounds ended by symbol $122$, each bound being a flag ($117$ = strict) followed by its numerator and denominator.
--
--   `lTree` and `lHoles` decode such data. They only store certificate data compactly; soundness never depends on them, because every decoded object is re-checked by `checkTree` in the proofs that use it.
-- source:
--   Fujiwara–Gutowski–Ouchi–Wolff (mission resource 885), Section 3; certificate data encoding

import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck

namespace PinwheelDensity.ExactRange.Cover

/-- A symbol stream: the current chunk (base-128 symbols, least significant first) and the
remaining chunks. Symbols are nonzero, so a chunk is exhausted exactly when it is `0`. -/
abbrev SS := ℕ × List ℕ

/-- Read the next base-128 symbol of a stream. -/
def lx (s : SS) : ℕ × SS :=
  if s.1 = 0 then
    match s.2 with
    | [] => (0, (0, []))
    | n :: r => (n % 128, (n / 128, r))
  else (s.1 % 128, (s.1 / 128, s.2))

/-- Read a number in base-32 digits (non-final digits `48 + d`, final digit `80 + d`). -/
def lNum : ℕ → SS → ℕ → ℕ × SS
  | 0, s, acc => (acc, s)
  | f + 1, s, acc =>
    match lx s with
    | (c, s') => if c < 80 then lNum f s' (acc * 32 + (c - 48)) else (acc * 32 + (c - 80), s')

/-- Read a coverage tree in prefix code. -/
def lTreeF : ℕ → SS → CTree × SS
  | 0, s => (CTree.empty, s)
  | n + 1, s =>
    match lx s with
    | (c, s0) =>
      if c = 112 then (CTree.empty, s0)
      else if c = 113 then match lNum 16 s0 0 with | (k, r) => (CTree.box k, r)
      else if c = 114 then match lNum 16 s0 0 with | (k, r) => (CTree.hole k, r)
      else match lNum 16 s0 0 with
        | (i, r1) => match lNum 16 r1 0 with
          | (a, r2) => match lNum 16 r2 0 with
            | (b, r3) => match lTreeF n r3 with
              | (l, r4) => match lTreeF n r4 with
                | (rr, r5) => (CTree.split i a b (decide (c = 116)) l rr, r5)

/-- Read a rational bound: flag symbol (`117` = strict), numerator, denominator. -/
def lQB (s : SS) : QB × SS :=
  match lx s with
  | (c, s0) => match lNum 16 s0 0 with
    | (a, r) => match lNum 16 r 0 with
      | (b, r2) => (⟨a, b, decide (c = 117)⟩, r2)

/-- Read a region: (lower, upper) bound pairs, terminated by symbol `122`. -/
def lReg : ℕ → SS → Region × SS
  | 0, s => ([], s)
  | f + 1, s =>
    if (lx s).1 = 122 then ([], (lx s).2)
    else match lQB s with
      | (lo, r) => match lQB r with
        | (hi, r2) => match lReg f r2 with
          | (rest, r3) => ((lo, hi) :: rest, r3)

/-- Read a list of (region, tree) pairs, terminated by symbol `122`. -/
def lHolesF : ℕ → SS → List (Region × CTree)
  | 0, _ => []
  | f + 1, s =>
    if (lx s).1 = 122 then []
    else match lReg 64 s with
      | (R, r) => match lTreeF 100000 r with
        | (t, r2) => (R, t) :: lHolesF f r2

/-- Decode a coverage tree from a list of numeric chunks. -/
def lTree (l : List ℕ) : CTree := (lTreeF 100000 (0, l)).1

/-- Decode a hole list from a list of numeric chunks. -/
def lHoles (l : List ℕ) : List (Region × CTree) := lHolesF 100000 (0, l)

end PinwheelDensity.ExactRange.Cover


