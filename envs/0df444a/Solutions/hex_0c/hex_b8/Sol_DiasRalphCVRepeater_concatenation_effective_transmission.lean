-- Prove2me | solution 1 for DiasRalphCVRepeater.concatenation_effective_transmission
-- status  : ACCEPTED   (prove)
-- author  : @entmoot
-- created : 2026-12-13T04:48:21.124847+00:00
-- url     : https://prove2.me/submissions/7568dee0-02fd-41a6-9e47-aa8972bf417c

import Mathlib
import Definitions.hex_85.hex_46.Def_DiasRalphCVRepeater_RepeaterModel
open DiasRalphCVRepeater

/-- arXiv:1611.02794v1, pp. 2-3 (Fig. 2): in the ideal-box model, for a segment transmission
`η ∈ (0,1]`, entanglement strength `χ ∈ (0,1)` and the gain condition (3) `g = 1/(η^{1/4}χ)` at
every box, the level-`k` repeater (`M = 2^k` links) has physical transmission `η^{2^k}` and
effective transmission `√η`, for every `k`. -/
theorem solution (η χ g : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hχ0 : 0 < χ) (hχ1 : χ < 1) (hg : g = 1 / (η ^ ((1 : ℝ) / 4) * χ)) (k : ℕ) :
    physTrans η k = η ^ (2 ^ k) ∧ effTrans g χ η k = Real.sqrt η := by
  have hs0 : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη0
  have hss : Real.sqrt η * Real.sqrt η = η := Real.mul_self_sqrt hη0.le
  have ha : (η ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt η := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hη0.le, Real.sqrt_eq_rpow]
    norm_num
  have ha0 : η ^ ((1 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hη0 _).ne'
  have hχne : χ ≠ 0 := hχ0.ne'
  have hc : g ^ 2 * χ ^ 2 = 1 / Real.sqrt η := by
    rw [hg, div_pow, mul_pow, ← ha]
    field_simp
  have hphys : ∀ j : ℕ, physTrans η j = η ^ (2 ^ j) := by
    intro j
    induction j with
    | zero => simp [physTrans]
    | succ j ih =>
      simp only [physTrans, series, ih]
      rw [← pow_add]
      congr 1
      ring
  have heff : ∀ j : ℕ, effTrans g χ η j = Real.sqrt η := by
    intro j
    induction j with
    | zero =>
      simp only [effTrans, idealBox]
      rw [hc]
      field_simp
      linarith [hss]
    | succ j ih =>
      simp only [effTrans, idealBox, series, ih]
      rw [hc]
      field_simp
  exact ⟨hphys k, heff k⟩
