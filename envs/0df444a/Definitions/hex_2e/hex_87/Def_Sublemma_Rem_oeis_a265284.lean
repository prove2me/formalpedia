-- Prove2me | Definitions.hex_2e.hex_87.Def_Sublemma_Rem_oeis_a265284
-- name    : Sublemma_Rem_oeis_a265284
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:19:25.345061+00:00
-- url     : https://prove2.me/theorems/2e87cca8-9581-503c-acd6-d6571265571a
-- title:
--   Helpers for oeis:a265284
-- statement:
--   Lean definitions for OEIS A265284.
--
--   Source: https://oeis.org/A265284
-- source:
--   https://oeis.org/A265284

import Mathlib.Algebra.Ring.Parity

set_option autoImplicit false

namespace Problem

/-- Rule 94 (binary 01011110) turns on precisely 001, 010, 011, 100 and 110. -/
def rule94 (left center right : Bool) : Bool :=
  (left != right) || (!left && center && !right)

def scan (left center : Bool) : List Bool → List Bool
  | [] => []
  | right :: tail => rule94 left center right :: scan center right tail

/-- One update of the finite row; the infinite exterior is off. -/
def next (row : List Bool) : List Bool := scan false false (row ++ [false,false])

def row : Nat → List Bool
  | 0 => [true]
  | n+1 => next (row n)

def ones : List Bool → Int
  | [] => 0
  | b :: tail => (if b then 1 else 0) + ones tail

def a : Nat → Int
  | 0 => ones (row 0)
  | n+1 => a n + ones (row (n+1))

/-- Coefficients after multiplying by (1−x)³(1+x) = 1−2x+2x³−x⁴. -/
def productCoeff : Nat → Int
  | 0 => a 0
  | 1 => a 1 - 2*a 0
  | 2 => a 2 - 2*a 1
  | 3 => a 3 - 2*a 2 + 2*a 0
  | n+4 => a (n+4) - 2*a (n+3) + 2*a (n+1) - a n

def numeratorCoeff : Nat → Int
  | 0 => 1
  | 1 => 2
  | 4 => -1
  | _ => 0

end Problem


