-- Prove2me | Definitions.hex_74.hex_0c.Def_Sublemma_Rem_oeis_a212837
-- name    : Sublemma_Rem_oeis_a212837
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:01:44.925168+00:00
-- url     : https://prove2.me/theorems/740ce538-fdce-5901-8fc9-59d20a23c26f
-- title:
--   Helpers for oeis:a212837
-- statement:
--   Lean definitions for OEIS A212837: Barker's g.f. and recurrence for 0..n arrays of length 4 with 0 never adjacent to n.
--
--   Source: https://oeis.org/A212837 (OEIS Foundation, CC BY-SA 4.0).
-- source:
--   https://oeis.org/A212837 (OEIS Foundation, CC BY-SA 4.0).

import Mathlib

set_option autoImplicit false

namespace Problem

open PowerSeries Finset

/-- The values x and y of 0..n are 0 and n, in either order. -/
def zn (n : ℕ) (x y : Fin (n + 1)) : Prop := (x.val = 0 ∧ y.val = n) ∨ (x.val = n ∧ y.val = 0)

instance (n : ℕ) : DecidableRel (zn n) := fun x y => by unfold zn; infer_instance

/-- A212837(n): the number of arrays f of length 4 with entries 0..n in which 0 is never adjacent
to n: no two consecutive positions hold 0 and n, in either order. -/
def a (n : ℕ) : ℕ :=
  ((univ : Finset (Fin 4 → Fin (n + 1))).filter
    (fun f => ∀ i j : Fin 4, j.val = i.val + 1 → ¬ zn n (f i) (f j))).card

end Problem


