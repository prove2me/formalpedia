-- Prove2me | solution 1 for PvsNP.nonlinear_register_update_and_variable_clock_linearize
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T20:42:48.10981+00:00
-- url     : https://prove2.me/submissions/ff9a399e-c0c2-4a03-9c8e-ce156a98c8a0

import Mathlib

set_option autoImplicit false

open Function

namespace PvsNP.TimedObservableBlocks

open Function


abbrev TimedRegisters := ℕ × ℕ × ℕ × ℕ

def timedShear (offset rate : ℕ) (c : TimedRegisters) : TimedRegisters :=
  (c.1 + 1, c.2.1 + 1, c.2.2.1 + c.1*c.2.1, c.2.2.2 + offset + rate*c.2.2.1)

def timedObs (c : TimedRegisters) : Fin 6 → ℚ :=
  ![1, (c.1 : ℚ), (c.2.1 : ℚ), (c.1 : ℚ)*(c.2.1 : ℚ), (c.2.2.1 : ℚ), (c.2.2.2 : ℚ)]

def timedLinear (offset rate : ℕ) : Module.End ℚ (Fin 6 → ℚ) where
  toFun v := ![v 0, v 1 + v 0, v 2 + v 0, v 3 + v 1 + v 2 + v 0,
    v 4 + v 3, v 5 + (offset : ℚ)*v 0 + (rate : ℚ)*v 4]
  map_add' v w := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' k v := by
    ext i
    fin_cases i <;> simp <;> ring

theorem timed_shear_lift (offset rate : ℕ) (c : TimedRegisters) :
    timedObs (timedShear offset rate c) = timedLinear offset rate (timedObs c) := by
  ext i
  fin_cases i <;> simp [timedObs, timedShear, timedLinear, Nat.cast_add, Nat.cast_mul]
  all_goals ring

theorem timed_shear_readout (offset rate count : ℕ) (c : TimedRegisters) :
    timedObs (((timedShear offset rate)^[count]) c) =
      ((timedLinear offset rate)^count) (timedObs c) := by
  induction count with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', timed_shear_lift, ih, pow_succ', Module.End.mul_apply]

end PvsNP.TimedObservableBlocks

theorem solution (offset rate count : ℕ) (c : ℕ × ℕ × ℕ × ℕ) :
    let step := fun (x : ℕ × ℕ × ℕ × ℕ) =>
      (x.1+1, x.2.1+1, x.2.2.1+x.1*x.2.1, x.2.2.2+offset+rate*x.2.2.1)
    let observe := fun (x : ℕ × ℕ × ℕ × ℕ) =>
      (![1, (x.1 : ℚ), (x.2.1 : ℚ), (x.1 : ℚ)*(x.2.1 : ℚ),
        (x.2.2.1 : ℚ), (x.2.2.2 : ℚ)] : Fin 6 → ℚ)
    ∃ linear : Module.End ℚ (Fin 6 → ℚ),
      (∀ v, linear v = ![v 0, v 1 + v 0, v 2 + v 0, v 3 + v 1 + v 2 + v 0,
          v 4 + v 3, v 5 + (offset : ℚ)*v 0 + (rate : ℚ)*v 4]) ∧
      observe ((step^[count]) c) = (linear^count) (observe c) := by
  exact ⟨PvsNP.TimedObservableBlocks.timedLinear offset rate, fun _ => rfl,
    PvsNP.TimedObservableBlocks.timed_shear_readout offset rate count c⟩
