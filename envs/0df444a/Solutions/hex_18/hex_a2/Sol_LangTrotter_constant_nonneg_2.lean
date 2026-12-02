-- Prove2me | solution 2 for LangTrotter.constant_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T11:44:48.390091+00:00
-- url     : https://prove2.me/submissions/e147e405-1c6b-4c11-bea2-7f0b7c1739a7

import Definitions.hex_d7.hex_cf.Def_LangTrotter

open Filter LangTrotter
open scoped Topology

private lemma limit_nonneg {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) : 0 ≤ realLimit f := by
  classical
  by_cases hex : ∃ a, Tendsto f atTop (𝓝 a)
  · obtain ⟨a, ha⟩ := hex
    have singleton : {L : ℝ | Tendsto f atTop (𝓝 L)} = {a} := by
      ext b
      constructor
      · exact fun hb => tendsto_nhds_unique hb ha
      · rintro rfl
        exact ha
    simpa [realLimit, singleton] using ge_of_tendsto' ha hf
  · have empty : {L : ℝ | Tendsto f atTop (𝓝 L)} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      exact fun a ha => hex ⟨a, ha⟩
    simp [realLimit, empty, Real.sSup_empty]

theorem solution (A B a : ℤ) (_hΔ : discriminant A B ≠ 0) (_hNC : NonCM A B) :
    0 ≤ langTrotterConstant A B a := by
  apply mul_nonneg (div_nonneg (by norm_num) Real.pi_pos.le)
  apply limit_nonneg
  intro n
  apply mul_nonneg (Nat.cast_nonneg _)
  apply limit_nonneg
  intro N
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
