-- Prove2me | solution 1 for LieLindbladMilnorSpinParity.sun_fund_isotropic_cauchy_schwarz
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:11:24.482605+00:00
-- url     : https://prove2.me/submissions/34e52325-2057-4090-bcdc-8e5aaeb55bc1

import Definitions.hex_95.hex_03.Def_LieLindbladMilnorSpinParity_83BB30

open LieLindbladMilnorSpinParity

theorem solution (N A B : Int) (hN : 2 ≤ N)
    (hCS : A ≤ (N * N - 1) * B) :
    (N * N * (A + 3 * B) - (N * N + 2) * (A + B) = 2 * ((N * N - 1) * B - A)) ∧
    (0 ≤ N * N * (A + 3 * B) - (N * N + 2) * (A + B)) ∧
    (N * N < 2 * (N * N + 2)) := by
  have hN2 : 4 ≤ N * N := by
    have hprod : 0 ≤ (N - 2) * (N + 2) := Int.mul_nonneg (by omega) (by omega)
    have heq : (N - 2) * (N + 2) = N * N - 4 := by grind
    omega
  refine ⟨by grind, ?_, by omega⟩
  have heq : N * N * (A + 3 * B) - (N * N + 2) * (A + B) = 2 * ((N * N - 1) * B - A) := by grind
  omega
