-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.weather_box_worst_case
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:37:48.762131+00:00
-- url     : https://prove2.me/submissions/a00043b7-dbec-43d6-a511-57549565d2de

import Mathlib

theorem solution (png pnb δg δb : ℝ) (hδg0 : 0 ≤ δg) (hδg1 : δg ≤ png)
    (hδg2 : δg ≤ 1 - png) (hδb0 : 0 ≤ δb) (hδb1 : δb ≤ pnb) (hδb2 : δb ≤ 1 - pnb)
    (v : Fin 2 → ℝ) (hv : v 0 ≤ v 1) :
    let Ug : Set (Fin 2 → ℝ) := {p | |p 0 - png| ≤ δg ∧ p 1 = 1 - p 0}
    let Ub : Set (Fin 2 → ℝ) := {p | |p 1 - pnb| ≤ δb ∧ p 0 = 1 - p 1}
    (![png - δg, 1 - (png - δg)] ∈ Ug ∧
      IsGreatest ((fun p : Fin 2 → ℝ => ∑ j, p j * v j) '' Ug)
        ((png - δg) * v 0 + (1 - (png - δg)) * v 1)) ∧
    (![1 - (pnb + δb), pnb + δb] ∈ Ub ∧
      IsGreatest ((fun p : Fin 2 → ℝ => ∑ j, p j * v j) '' Ub)
        ((1 - (pnb + δb)) * v 0 + (pnb + δb) * v 1)) ∧
    ((png = 0.9 ∧ pnb = 0.9 ∧ δg = 0.075 ∧ δb = 0.075) →
      png - δg = 0.825 ∧ pnb + δb = 0.975) := by
  intro Ug Ub
  have hg : ![png - δg, 1 - (png - δg)] ∈ Ug := by
    refine ⟨?_, ?_⟩
    · simp only [Matrix.cons_val_zero]
      rw [show png - δg - png = -δg by ring, abs_neg, abs_of_nonneg hδg0]
    · simp
  have hb : ![1 - (pnb + δb), pnb + δb] ∈ Ub := by
    refine ⟨?_, ?_⟩
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [show pnb + δb - pnb = δb by ring, abs_of_nonneg hδb0]
    · simp
  refine ⟨⟨hg, ?_, ?_⟩, ⟨hb, ?_, ?_⟩, ?_⟩
  · refine ⟨_, hg, ?_⟩
    simp [Fin.sum_univ_two]
  · rintro _ ⟨p, ⟨hp0, hp1⟩, rfl⟩
    simp only [Fin.sum_univ_two, hp1]
    have := (abs_le.mp hp0).1
    nlinarith
  · refine ⟨_, hb, ?_⟩
    simp [Fin.sum_univ_two]
  · rintro _ ⟨p, ⟨hp0, hp1⟩, rfl⟩
    simp only [Fin.sum_univ_two, hp1]
    have := (abs_le.mp hp0).2
    nlinarith
  · rintro ⟨h1, h2, h3, h4⟩
    subst h1 h2 h3 h4
    constructor <;> norm_num
