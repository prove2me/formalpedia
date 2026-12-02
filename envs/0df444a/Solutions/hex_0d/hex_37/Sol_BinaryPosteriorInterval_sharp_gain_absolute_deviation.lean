-- Prove2me | solution 1 for BinaryPosteriorInterval.sharp_gain_absolute_deviation
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-02T14:51:44.589602+00:00
-- url     : https://prove2.me/submissions/caf711b8-61eb-4b7b-b79f-6652a6b715bc

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open MeasureTheory

private lemma chord {l p q : ℝ} (h : l < 1/2) (hp : 1/2 ≤ p) (hq : l ≤ q) :
    max (1-2*q) 0 ≤ (1-2*l)/(2*(p-l)) * (|q-p|-(q-p)) := by
  have hden : 0 < 2*(p-l) := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hden]
  by_cases qh : q ≤ 1/2
  · rw [max_eq_left (by linarith),abs_of_nonpos (by linarith)]
    nlinarith [mul_nonneg (show 0 ≤ 2*p-1 by linarith) (sub_nonneg.mpr hq)]
  · rw [max_eq_right (by linarith),zero_mul]
    exact mul_nonneg (by linarith) (sub_nonneg.mpr (le_abs_self _))

theorem solution :
  ∀ (l p u : ℝ), 0 ≤ l → l ≤ p → 1/2 ≤ p → p ≤ u → u ≤ 1 →
    (let C := (1-2*l)/(2*(p-l));
     (l < 1/2 → p < u →
       (∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
          (Q : Ω → ℝ), Integrable Q μ → (∀ᵐ x ∂μ, l ≤ Q x ∧ Q x ≤ u) →
          (∫ x, Q x ∂μ) = p →
          (∫ x, max (1-2*Q x) 0 ∂μ) ≤ C * ∫ x, |Q x - p| ∂μ) ∧
       (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a+b=1 ∧ a*l+b*u=p ∧
          0 < a*|l-p|+b*|u-p| ∧
          a*max (1-2*l) 0+b*max (1-2*u) 0 = C*(a*|l-p|+b*|u-p|))) ∧
     ((1/2 ≤ l ∨ u = p) → ∀ {Ω : Type} [MeasurableSpace Ω]
        (μ : Measure Ω) [IsProbabilityMeasure μ] (Q : Ω → ℝ), Integrable Q μ →
        (∀ᵐ x ∂μ, l ≤ Q x ∧ Q x ≤ u) → (∫ x, Q x ∂μ) = p →
        (∫ x, max (1-2*Q x) 0 ∂μ) = 0)) := by
  intro l p u _ _ hp hpu _
  dsimp only
  constructor
  · intro hl hu
    have hlp : l < p := by linarith
    have hlu : l < u := lt_trans hlp hu
    have hden : 0 < 2*(p-l) := by linarith
    constructor
    · intro Ω _ μ _ Q hQ hI hm
      let C := (1-2*l)/(2*(p-l))
      have hd : Integrable (fun x => Q x-p) μ := hQ.sub (integrable_const p)
      have hg : Integrable (fun x => max (1-2*Q x) 0) μ :=
        ((integrable_const (1:ℝ)).sub (hQ.const_mul 2)).pos_part
      have j : Integrable (fun x => |Q x-p|-(Q x-p)) μ := hd.abs.sub hd
      have rel := integral_mono_ae hg (j.const_mul C) (hI.mono (fun x hx => chord hl hp hx.1))
      have center : (∫ x, Q x-p ∂μ) = 0 := by rw [integral_sub hQ (integrable_const p),hm]; simp
      rw [integral_const_mul,integral_sub hd.abs hd,center,sub_zero] at rel
      exact rel
    · let a := (u-p)/(u-l)
      let b := (p-l)/(u-l)
      have ha : 0 < a := div_pos (sub_pos.mpr hu) (sub_pos.mpr hlu)
      have hb : 0 < b := div_pos (sub_pos.mpr hlp) (sub_pos.mpr hlu)
      have hn : u-l ≠ 0 := ne_of_gt (sub_pos.mpr hlu)
      have hn' : p-l ≠ 0 := ne_of_gt (sub_pos.mpr hlp)
      refine ⟨a,b,ha,hb,?_,?_,?_,?_⟩
      · dsimp [a,b]; field_simp; ring
      · dsimp [a,b]; field_simp; ring
      · exact add_pos (mul_pos ha (abs_pos.mpr (sub_ne_zero.mpr hlp.ne)))
          (mul_pos hb (abs_pos.mpr (sub_ne_zero.mpr hu.ne')))
      · rw [max_eq_left (by linarith : 0 ≤ 1-2*l),max_eq_right (by linarith : 1-2*u ≤ 0),
            abs_of_neg (sub_neg.mpr hlp),abs_of_pos (sub_pos.mpr hu)]
        dsimp [a,b]; field_simp; ring
  · intro he Ω _ μ _ Q hQ hI hm
    have above : ∀ᵐ x ∂μ, 1/2 ≤ Q x := by
      rcases he with h | hu
      · exact hI.mono fun _ hx => h.trans hx.1
      · have hi : Integrable (fun x => p-Q x) μ := (integrable_const p).sub hQ
        have hz : (∫ x, p-Q x ∂μ) = 0 := by rw [integral_sub (integrable_const p) hQ,hm]; simp
        have eq := (integral_eq_zero_iff_of_nonneg_ae (hI.mono fun x hx => sub_nonneg.mpr (hx.2.trans_eq hu)) hi).mp hz
        filter_upwards [eq] with x hx
        change p-Q x=0 at hx
        linarith
    calc (∫ x, max (1-2*Q x) 0 ∂μ) = ∫ _ : Ω, (0:ℝ) ∂μ :=
           integral_congr_ae (above.mono (fun x hx => max_eq_right (by linarith)))
         _ = 0 := by simp
