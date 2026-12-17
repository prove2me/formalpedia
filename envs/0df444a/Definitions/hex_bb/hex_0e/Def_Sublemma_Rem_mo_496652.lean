-- Prove2me | Definitions.hex_bb.hex_0e.Def_Sublemma_Rem_mo_496652
-- name    : Sublemma_Rem_mo_496652
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:55:00.976276+00:00
-- url     : https://prove2.me/theorems/bb0e1265-66c1-5aa8-8bb7-61f9179412ee
-- title:
--   Helpers for mo:496652
-- statement:
--   Lean definitions for Sublemma.MO.mo_496652.
--
--   Source: https://mathoverflow.net/questions/496652
-- source:
--   https://mathoverflow.net/questions/496652

import Mathlib

set_option autoImplicit false

namespace Problem

def scan (limit : ℕ) : List ℕ → List ℕ → ℕ × ℕ
  | [], _ => (0, 0)
  | _ :: _, [] => (0, 0)
  | x :: xs, y :: ys =>
    if x*y ≤ limit then
      let r := scan limit xs (y :: ys)
      (max (x*y) r.1, r.2+1)
    else
      let r := scan limit (x :: xs) ys
      (r.1, r.2+1)
termination_by xs ys => xs.length + ys.length

end Problem


