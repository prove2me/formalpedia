-- Prove2me | solution 2 for ActuarialValuation.decrementFiniteExposure_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:25:07.824241+00:00
-- url     : https://prove2.me/submissions/66cb00c1-35a9-4fe9-8bfa-ac8ec4f27c08

import Mathlib
import Definitions.hex_39.hex_92.Def_actuarial_decrementFiniteExposure
open ActuarialValuation
theorem solution {C : Type*} [Fintype C]
  (w rho : ℕ → C → ℝ) (k : ℕ) (d : C) :
  decrementFiniteExposure w rho 0 k d = 0 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold decrementFiniteExposure; try unfold rho; first | rfl | simp_all | ring | omega | grind | aesop)
