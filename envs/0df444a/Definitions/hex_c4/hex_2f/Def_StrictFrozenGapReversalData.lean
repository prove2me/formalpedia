-- Prove2me | Definitions.hex_c4.hex_2f.Def_StrictFrozenGapReversalData
-- name    : StrictFrozenGapReversalData
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-30T04:51:47.799169+00:00
-- url     : https://prove2.me/theorems/c42ff1b1-96f5-46c6-ab84-c15e0ba22c6b
-- title:
--   Affine data for strict frozen-gap reversals
-- statement:
--   The two affine letters are F₁(x) = (2187x + 189)/2048 and F₂(x) = (59049x + 5103)/65536. This bundle defines the chronological numerator, the positive-defect convention, the framed word 1u2, and cyclic rotation.
-- source:
--   https://github.com/xiangyazi24/collatz-frontier/blob/7b1849cd2f5680d026c611f2fe30ef510c27e886/research/dot/collatz-lean-elementary/r1/StrictReversal.lean

import Lean

namespace StrictReversal

abbrev Word := List Bool

def k : Bool → Nat | false => 11 | true => 16

def p : Bool → Nat | false => 7 | true => 10

def c : Bool → Nat | false => 189 | true => 5103

def clockK : Word → Nat | [] => 0 | a :: u => k a + clockK u

def clockP : Word → Nat | [] => 0 | a :: u => p a + clockP u

def numerator : Word → Nat
  | [] => 0
  | a :: u => 3 ^ clockP u * c a + 2 ^ k a * numerator u

def framed (u : Word) : Word := false :: (u ++ [true])

def defect (w : Word) : Nat := 2 ^ clockK w - 3 ^ clockP w

def Rot (w z : Word) : Prop := ∃ a b : Word, w = a ++ b ∧ z = b ++ a

end StrictReversal


