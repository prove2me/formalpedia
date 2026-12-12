-- Prove2me | solution 1 for Airr_801954.SignedHermitianBN.exact_golden_regime_E0_ge_two_fifths
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:10:00.68133+00:00
-- url     : https://prove2.me/submissions/b11877c5-f9d5-492b-a87e-6eabb6ab7f73

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

theorem solution (k : Int) (hk : 0 ≤ k) (hk_ub : k ≤ 1000) :
    let E0 : Int := 4000 + k
    let Phi : Int := 5237
    let D : Int := 10000
    E0 * (D - 2 * E0) ^ 2 < 2 * Phi * (Phi - E0) ^ 2 := by
  intro E0 Phi D
  simp only [E0, Phi, D]
  nlinarith [mul_nonneg hk (sub_nonneg.2 hk_ub), mul_nonneg (mul_nonneg hk hk) (sub_nonneg.2 hk_ub), mul_nonneg hk hk]
