-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_band_generic_secant_envelope
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T07:38:54.927582+00:00
-- url     : https://prove2.me/submissions/1f44977b-1e22-462f-93d4-2b770343c19b

import Mathlib
import Theorems.hex_4e.hex_36.Thm_AvramDividend_Classical_avram_locmoll_band_secant_mean_value
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
theorem solution
    (μ : Measure ℝ) [IsFiniteMeasure μ] (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
    (a b c : ℕ → ℝ → ℝ) (E : ℝ → ℝ) (L : ℝ)
    (hmeas : ∀ n, Measurable (a n) ∧ Measurable (b n) ∧ Measurable (c n))
    (hE : Measurable E)
    (hdom : ∀ n, ∀ᵐ t ∂μ, a n t ∈ Icc (-L) L ∧ b n t ∈ Icc (-L) L ∧
      b n t ≤ a n t ∧ |c n t| ≤ 1 ∧ |E t| ≤ 1) :
    let Q : ℝ → ℝ → ℝ := fun a b => if a = b then deriv g a else (g a - g b) / (a - b)
    let F : ℕ → ℝ → ℝ := fun n t => E t - c n t * Q (a n t) (b n t)
    ∃ K : ℝ, (∀ n, AEStronglyMeasurable (F n) μ) ∧
      Integrable (fun _ : ℝ => K) μ ∧ (∀ n, ∀ᵐ t ∂μ, ‖F n t‖ ≤ K) := by 
  dsimp only
  have hd : Continuous (deriv g) := hg.continuous_deriv (by norm_num)
  have hc : IsCompact (Icc (-L) L) := isCompact_Icc
  obtain ⟨K,hK⟩ := (hc.image hd.norm).bddAbove
  refine ⟨1 + max K 0,?_,integrable_const _,?_⟩
  · intro n
    obtain ⟨ha,hb,hc⟩ := hmeas n
    have hQ : Measurable (fun t => if a n t = b n t then deriv g (a n t)
        else (g (a n t) - g (b n t)) / (a n t - b n t)) :=
      Measurable.ite (measurableSet_eq_fun ha hb) (hd.measurable.comp ha)
        (((hg.continuous.measurable.comp ha).sub (hg.continuous.measurable.comp hb)).div (ha.sub hb))
    exact (hE.sub (hc.mul hQ)).aestronglyMeasurable
  · intro n
    filter_upwards [hdom n] with t ht
    obtain ⟨ha,hb,ho,hc,hE⟩ := ht
    obtain ⟨z,hz,hzQ⟩ := avram_locmoll_band_secant_mean_value g hg (a n t) (b n t) ho
    have hzL : z ∈ Icc (-L) L := ⟨hb.1.trans hz.1,hz.2.trans ha.2⟩
    have hn : |deriv g z| ≤ max K 0 := (hK ⟨z,hzL,rfl⟩).trans (le_max_left _ _)
    dsimp only at hzQ
    rw [← hzQ,Real.norm_eq_abs]
    calc
      _ ≤ |E t| + |c n t * deriv g z| := by
        simpa using abs_sub_le (E t) 0 (c n t * deriv g z)
      _ ≤ 1 + max K 0 := by
        rw [abs_mul]
        have h := mul_le_mul hc hn (abs_nonneg _) (by norm_num)
        linarith
