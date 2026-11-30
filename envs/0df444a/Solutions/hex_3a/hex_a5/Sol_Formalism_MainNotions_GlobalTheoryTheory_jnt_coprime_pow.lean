-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.jnt_coprime_pow
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-11-29T14:41:28.183245+00:00
-- url     : https://prove2.me/submissions/d677d7d8-aca8-4095-95d8-2ff9d30e2e0f

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity


set_option autoImplicit false

theorem solution {q : ℕ} (hq : q % 8 = 3) (e : ℕ) : Nat.Coprime q (2 ^ e) := by
  have h₂ : q % 2 = 1 := by
    rw [← Nat.mod_mod_of_dvd q (by decide : 2 ∣ 8), hq] <;> decide
  apply Nat.Coprime.pow_right
  change Nat.gcd q 2 = 1
  rw [Nat.gcd_comm, Nat.gcd_rec, h₂] <;> decide
