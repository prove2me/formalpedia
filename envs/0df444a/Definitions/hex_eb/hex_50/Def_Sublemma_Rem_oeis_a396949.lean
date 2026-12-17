-- Prove2me | Definitions.hex_eb.hex_50.Def_Sublemma_Rem_oeis_a396949
-- name    : Sublemma_Rem_oeis_a396949
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T12:34:40.730179+00:00
-- url     : https://prove2.me/theorems/eb508917-99ff-5800-865a-72cae0571e30
-- title:
--   Helpers for oeis:a396949
-- statement:
--   Lean definitions for Sublemma.OEIS.oeis_a396949.
--
--   Source: https://oeis.org/A396949
-- source:
--   https://oeis.org/A396949

import Mathlib

set_option autoImplicit false

namespace Problem

def member (n : ℕ) : Prop :=
  n.factorization.support.card +
    (∑ p ∈ n.factorization.support, n.factorization p) =
    ∑ p ∈ n.factorization.support, p

noncomputable def count (N : ℕ) : ℕ := by
  classical
  exact ((Finset.range (N + 1)).filter fun n => 0 < n ∧ member n).card

def conjecture : Prop :=
  Asymptotics.IsTheta Filter.atTop (fun N : ℕ => (count N : ℝ))
    (fun N : ℕ => (Real.log N) ^ 3)

end Problem


