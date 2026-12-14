-- Prove2me | solution 1 for MindUpload.RecallNoiseCorner.exactUniqueNoReboundNoiseAudit
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-14T03:17:37.453523+00:00
-- url     : https://prove2.me/submissions/24ae9d1a-ae23-452d-8f8b-1fb42ecb5614

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


def fits (d z : ℝ) (x : ℝ × ℝ) : Prop :=
  let e := x.1
  let g := x.2
  0 ≤ e ∧ e < 1/2 ∧ 0 ≤ g ∧ g ≤ 1 ∧
    d = (1-2*e)*g ∧ z = e*(1-e)*(1-g)+e^2*g

theorem solution (d z : ℝ) :
    (∃! x, fits d z x) ↔
    0 ≤ d ∧ d ≤ 1 ∧ 0 ≤ z ∧ 4*z ≤ (1-d)^2 ∧ (0 < d ∨ 4*z < 1) := by
  constructor
  · rintro ⟨⟨e, g⟩, hf, -⟩
    simp only [fits] at hf
    obtain ⟨he0, he1, hg0, hg1, hd, hz⟩ := hf
    subst hd hz
    have h2e : 0 ≤ 1 - 2*e := by linarith
    refine ⟨mul_nonneg h2e hg0, by nlinarith [mul_le_mul_of_nonneg_left hg1 h2e], ?_, ?_, ?_⟩
    · nlinarith [mul_nonneg (mul_nonneg he0 (show 0 ≤ 1 - e by linarith)) (show 0 ≤ 1 - g by linarith),
        mul_nonneg (sq_nonneg e) hg0]
    · nlinarith [sq_nonneg ((1-2*e)*(1-g))]
    · rcases eq_or_lt_of_le hg0 with h | h
      · right; subst h; nlinarith
      · left; exact mul_pos (by linarith) h
  · rintro ⟨hd0, hd1, hz0, hz4, hor⟩
    have hw0 : 0 ≤ Real.sqrt ((1-d)^2 - 4*z) := Real.sqrt_nonneg _
    have hw2 : Real.sqrt ((1-d)^2 - 4*z) ^ 2 = (1-d)^2 - 4*z := Real.sq_sqrt (by linarith)
    set w := Real.sqrt ((1-d)^2 - 4*z) with hw
    have hdw : 0 < d + w := by
      rcases hor with h | h
      · linarith
      · rcases eq_or_lt_of_le hd0 with h0 | h0
        · have : 0 < w := Real.sqrt_pos.2 (by rw [← h0]; linarith)
          linarith
        · linarith
    have hwle : w ≤ 1 - d := by nlinarith
    have hG : d / (d + w) * (d + w) = d := div_mul_cancel₀ d hdw.ne'
    refine ⟨((1-d-w)/2, d/(d+w)), ?_, ?_⟩
    · simp only [fits]
      refine ⟨by linarith, by linarith, div_nonneg hd0 hdw.le, (div_le_one hdw).2 (by linarith), ?_, ?_⟩
      · rw [show 1 - 2*((1-d-w)/2) = d + w by ring, mul_comm]; exact hG.symm
      · nlinarith [hG, hw2]
    · rintro ⟨e', g'⟩ hf
      simp only [fits] at hf
      obtain ⟨he0, he1, hg0, hg1, hd', hz'⟩ := hf
      have hW : w = (1-2*e')*(1-g') := by
        rw [hw, show (1-d)^2 - 4*z = ((1-2*e')*(1-g'))^2 by rw [hd', hz']; ring]
        exact Real.sqrt_sq (mul_nonneg (by linarith) (by linarith))
      refine Prod.ext ?_ ?_
      · simp only; rw [hW, hd']; ring
      · simp only; rw [eq_div_iff hdw.ne', hW, hd']; ring


