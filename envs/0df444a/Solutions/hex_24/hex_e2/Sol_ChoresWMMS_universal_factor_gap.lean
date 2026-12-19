-- Prove2me | solution 1 for ChoresWMMS.universal_factor_gap
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:25:02.992341+00:00
-- url     : https://prove2.me/submissions/d4162a15-9f2b-4e0e-8fd2-6038ba606047

import Theorems.hex_5f.hex_73.Thm_ChoresWMMS_universal_factor_bracket
import Theorems.hex_5a.hex_6b.Thm_ChoresWMMS_alpha_star_value

open ChoresWMMS

theorem solution :
    Real.exp 1 ≤ sInf {α : ℝ | ∀ (n m : ℕ) [NeZero n] (I : Instance (Fin n) (Fin m)), I.Valid →
        ∃ A : Fin m → Fin n, IsApproxWMMS I α A} ∧
    sInf {α : ℝ | ∀ (n m : ℕ) [NeZero n] (I : Instance (Fin n) (Fin m)), I.Valid →
        ∃ A : Fin m → Fin n, IsApproxWMMS I α A} < 4.124234528 := by
  obtain ⟨h1, h2⟩ := universal_factor_bracket
  exact ⟨h1, lt_of_le_of_lt h2 alpha_star_value.2⟩
