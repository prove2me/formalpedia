-- Prove2me | Definitions.hex_4d.hex_90.Def_Sublemma_Rem_mo_478498
-- name    : Sublemma_Rem_mo_478498
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:54:49.427519+00:00
-- url     : https://prove2.me/theorems/4d908d30-c79d-5c3e-a22e-1f0f34dcb319
-- title:
--   Helpers for mo:478498
-- statement:
--   Lean definitions for Bounding distance to an intersection of semialgebraic sets.
--
--   Source: https://mathoverflow.net/questions/478498
-- source:
--   https://mathoverflow.net/questions/478498

import Mathlib

set_option autoImplicit false

namespace Problem

/-- A subset of ℝⁿ is semialgebraic if it is a finite union of sets each cut out by
finitely many polynomial equations `f = 0` and strict polynomial inequalities `g > 0`. -/
def IsSemialgebraic {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ (k : ℕ) (eqs pos : Fin k → List (MvPolynomial (Fin n) ℝ)),
    S = ⋃ i : Fin k, {x : EuclideanSpace ℝ (Fin n) |
      (∀ f ∈ eqs i, MvPolynomial.eval x.ofLp f = 0) ∧
        ∀ g ∈ pos i, 0 < MvPolynomial.eval x.ofLp g}

end Problem


