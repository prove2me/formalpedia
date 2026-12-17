-- Prove2me | Definitions.hex_4c.hex_19.Def_Sublemma_Rem_mo_424040
-- name    : Sublemma_Rem_mo_424040
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:53:39.64942+00:00
-- url     : https://prove2.me/theorems/4c198c0b-cf91-594b-8fe1-43b6687c3abf
-- title:
--   Helpers for mo:424040
-- statement:
--   Lean definitions for 321-avoiding parity-alternating permutations.
--
--   Source: https://mathoverflow.net/questions/424040
-- source:
--   https://mathoverflow.net/questions/424040

import Mathlib

set_option autoImplicit false

namespace Problem

/-- All ways to insert `x` into a list (in every position). -/
def insertEverywhere (x : ℕ) : List ℕ → List (List ℕ)
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: (insertEverywhere x ys).map (y :: ·)

/-- All permutations (orderings) of a list. -/
def perms : List ℕ → List (List ℕ)
  | [] => [[]]
  | x :: xs => (perms xs).flatMap (insertEverywhere x)

/-- `l` (a list of positive integers, positions `1, ..., n`) is parity-alternating. -/
def ParityAlt (l : List ℕ) : Bool :=
  (List.range l.length).all fun k => l.getD k 0 % 2 == (k + 1) % 2

/-- `l` avoids the pattern `321`. -/
def Avoids321 (l : List ℕ) : Bool :=
  (List.range l.length).all fun i => (List.range l.length).all fun j => (List.range l.length).all fun k =>
    !(decide (i < j) && decide (j < k) && decide (l.getD i 0 > l.getD j 0) && decide (l.getD j 0 > l.getD k 0))

/-- Number of 321-avoiding parity-alternating permutations of `{1, ..., n}`. -/
def count (n : ℕ) : ℕ :=
  ((perms (List.range' 1 n)).filter fun l => ParityAlt l && Avoids321 l).length

end Problem


