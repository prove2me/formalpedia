-- Prove2me | solution 2 for ActuarialValuation.msStep_scale
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-12T17:16:57.871316+00:00
-- url     : https://prove2.me/submissions/2270dcdf-0c37-491b-a3b8-7f2abbfe1540

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_4f.hex_17.Def_actuarial_msStep

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open ActuarialValuation

theorem solution (p : Fin 3 → ℝ) (T : Fin 3 → Fin 3 → ℝ) (j : Fin 3) (c : ℝ) : msStep (fun i => c*p i) T j = c*msStep p T j := by
  unfold msStep
  calc
    (∑ i : Fin 3, (c * p i) * T i j) =
        ∑ i : Fin 3, c * (p i * T i j) := by
          apply Finset.sum_congr rfl
          intro i hi
          ring
    _ = c * (∑ i : Fin 3, p i * T i j) := by
          rw [Finset.mul_sum]
