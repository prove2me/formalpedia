-- Prove2me | solution 1 for ModPHammingCapacity.zwPow_one_minus_mod6
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T22:27:32.085907+00:00
-- url     : https://prove2.me/submissions/60a8c7aa-c6d1-41b5-b27d-8f32232250d2

import Mathlib
import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH
open ModPHammingCapacity

theorem solution (q r : Nat) :
    zwPow (1, -1) (6 * q + r) =
    ((-27 : Int) ^ q * (zwPow (1, -1) r).1, (-27 : Int) ^ q * (zwPow (1, -1) r).2) := by
  have step : ∀ k : Nat, zwPow (1, -1) (k + 6) =
      ((-27 : Int) * (zwPow (1, -1) k).1, (-27 : Int) * (zwPow (1, -1) k).2) := by
    intro k
    simp only [zwPow, zwMul]
    generalize zwPow (1, -1) k = z
    obtain ⟨a, b⟩ := z
    ext <;> simp <;> ring
  induction q with
  | zero => simp
  | succ q ih =>
    have : 6 * (q + 1) + r = (6 * q + r) + 6 := by omega
    rw [this, step, ih]
    ext <;> simp [pow_succ] <;> ring
