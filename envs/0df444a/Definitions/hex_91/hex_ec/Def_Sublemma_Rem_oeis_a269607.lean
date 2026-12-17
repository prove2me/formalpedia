-- Prove2me | Definitions.hex_91.hex_ec.Def_Sublemma_Rem_oeis_a269607
-- name    : Sublemma_Rem_oeis_a269607
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:20:07.52959+00:00
-- url     : https://prove2.me/theorems/91ecbadf-430b-534e-bced-4f570037dc0b
-- title:
--   Helpers for oeis:a269607
-- statement:
--   Lean definitions for Sublemma.OEIS.oeis_a269607.
--
--   Source: https://oeis.org/A269607
-- source:
--   https://oeis.org/A269607

import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.SetTheory.Cardinal.Finite

set_option autoImplicit false

namespace Problem

/-- The equal adjacent pair starting at `i`. -/
def pair {n : ℕ} (w : Fin 4 → Fin (n + 1)) (i : Fin 3) : Prop :=
  w i.castSucc = w i.succ

/-- The prescribed condition on the values of two successive equal pairs. -/
def allowed {n : ℕ} (w : Fin 4 → Fin (n + 1)) (i j : Fin 3) : Prop :=
  (w i.castSucc).val + 2 ≤ (w j.castSucc).val ∨ (w j.castSucc).val + 2 ≤ (w i.castSucc).val

/-- Every successive pair of repetitions has the required difference. -/
def valid {n : ℕ} (w : Fin 4 → Fin (n + 1)) : Prop :=
  ∀ i j : Fin 3, i < j → pair w i → pair w j →
    (∀ k : Fin 3, i < k → k < j → ¬ pair w k) → allowed w i j

/-- The count starts at one and the power series has zero constant term. -/
noncomputable def a (n : ℕ) : ℤ :=
  if n = 0 then 0 else (Nat.card {w : Fin 4 → Fin (n + 1) // valid w} : ℤ)

end Problem


