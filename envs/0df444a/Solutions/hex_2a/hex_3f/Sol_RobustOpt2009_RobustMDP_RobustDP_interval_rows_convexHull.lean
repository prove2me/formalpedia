-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.interval_rows_convexHull
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:47:37.700484+00:00
-- url     : https://prove2.me/submissions/07068159-619e-44e9-92f6-36ca85b77767

import Mathlib

theorem solution (pn δ : ℝ) (hδ0 : 0 ≤ δ) :
    {p : Fin 2 → ℝ | |p 0 - pn| ≤ δ ∧ p 1 = 1 - p 0} =
      convexHull ℝ {![pn - δ, 1 - (pn - δ)], ![pn + δ, 1 - (pn + δ)]} := by
  rw [convexHull_pair]
  ext p
  simp only [Set.mem_ofPred_eq, segment]
  constructor
  · rintro ⟨hp, hp1⟩
    rw [abs_le] at hp
    rcases eq_or_lt_of_le hδ0 with h0 | hpos
    · refine ⟨1, 0, zero_le_one, le_refl 0, by ring, ?_⟩
      funext j; fin_cases j
      · simp; linarith [hp.1, hp.2, h0]
      · simp [hp1]; linarith [hp.1, hp.2, h0]
    · refine ⟨(pn + δ - p 0) / (2 * δ), (p 0 - (pn - δ)) / (2 * δ),
        div_nonneg (by linarith) (by linarith), div_nonneg (by linarith) (by linarith),
        by field_simp; ring, ?_⟩
      funext j; fin_cases j
      · simp; field_simp; ring
      · simp [hp1]; field_simp; ring
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    refine ⟨?_, by linear_combination hab⟩
    have e : a * (pn - δ) + b * (pn + δ) - pn = δ * (b - a) := by linear_combination pn * hab
    rw [e, abs_le]
    constructor <;> nlinarith [mul_nonneg hδ0 ha, mul_nonneg hδ0 hb]
