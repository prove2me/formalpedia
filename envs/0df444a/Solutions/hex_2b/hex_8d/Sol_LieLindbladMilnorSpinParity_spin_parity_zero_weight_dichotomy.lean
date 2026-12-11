-- Prove2me | solution 1 for LieLindbladMilnorSpinParity.spin_parity_zero_weight_dichotomy
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:08:59.647943+00:00
-- url     : https://prove2.me/submissions/1c746595-6f21-48c3-9409-e3ba110164b2

import Definitions.hex_95.hex_03.Def_LieLindbladMilnorSpinParity_83BB30

open LieLindbladMilnorSpinParity

theorem solution (two_j k : Int) :
    (two_j % 2 = 0 → two_j - 2 * (two_j / 2) = 0) ∧
    (two_j % 2 = 1 → (two_j - 2 * k) ≠ 0 ∧ 1 ≤ (two_j - 2 * k) * (two_j - 2 * k)) := by
  constructor
  · intro heven; omega
  · intro hodd
    have hne : two_j - 2 * k ≠ 0 := by omega
    refine ⟨hne, ?_⟩
    cases Int.le_total 0 (two_j - 2 * k) with
    | inl hge =>
      have hprod : 0 ≤ ((two_j - 2 * k) - 1) * ((two_j - 2 * k) + 1) :=
        Int.mul_nonneg (by omega) (by omega)
      have hsq : ((two_j - 2 * k) - 1) * ((two_j - 2 * k) + 1) = (two_j - 2 * k) * (two_j - 2 * k) - 1 := by grind
      omega
    | inr hle =>
      have hprod : 0 ≤ (-(two_j - 2 * k) - 1) * (-(two_j - 2 * k) + 1) :=
        Int.mul_nonneg (by omega) (by omega)
      have hsq : (-(two_j - 2 * k) - 1) * (-(two_j - 2 * k) + 1) = (two_j - 2 * k) * (two_j - 2 * k) - 1 := by grind
      omega
