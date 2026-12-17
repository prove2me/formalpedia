-- Prove2me | Definitions.hex_7a.hex_34.Def_Sublemma_Rem_mo_352095
-- name    : Sublemma_Rem_mo_352095
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:24:23.098407+00:00
-- url     : https://prove2.me/theorems/7a3487bd-cc0d-5432-8d7d-e9c019bdce3c
-- title:
--   Helpers for mo:352095
-- statement:
--   Lean definitions for Axis-parallel and slope-1 rectangles in an n-by-n grid of points.
--
--   Source: https://mathoverflow.net/questions/352095
-- source:
--   https://mathoverflow.net/questions/352095

import Mathlib

set_option autoImplicit false

namespace Problem

/-- `(p, q, r, s)` is a labelling of the vertices of a non-degenerate rectangle. -/
def isRect (p q r s : ℕ × ℕ) : Bool :=
  (p.1 + r.1 == q.1 + s.1) && (p.2 + r.2 == q.2 + s.2) &&
  (((p.1 : ℤ) - r.1) ^ 2 + ((p.2 : ℤ) - r.2) ^ 2 == ((q.1 : ℤ) - s.1) ^ 2 + ((q.2 : ℤ) - s.2) ^ 2) &&
  (p != q) && (q != r) && (r != s) && (s != p) && (p != r) && (q != s)

/-- The side `pq` is horizontal or vertical. -/
def axisSide (p q : ℕ × ℕ) : Bool := (p.1 == q.1) || (p.2 == q.2)

/-- The side `pq` has direction `(1,1)` or `(1,-1)`. -/
def diagSide (p q : ℕ × ℕ) : Bool :=
  ((p.1 : ℤ) - q.1 == (p.2 : ℤ) - q.2) || ((p.1 : ℤ) - q.1 == -((p.2 : ℤ) - q.2))

/-- Number of labelled rectangles in the `n × n` grid whose side `pq` satisfies `side`. -/
def labelled (n : ℕ) (side : ℕ × ℕ → ℕ × ℕ → Bool) : ℕ :=
  ((((Finset.range n ×ˢ Finset.range n) ×ˢ (Finset.range n ×ˢ Finset.range n)) ×ˢ
    ((Finset.range n ×ˢ Finset.range n) ×ˢ (Finset.range n ×ˢ Finset.range n))).filter
      fun t => isRect t.1.1 t.1.2 t.2.1 t.2.2 && side t.1.1 t.1.2).card

end Problem


