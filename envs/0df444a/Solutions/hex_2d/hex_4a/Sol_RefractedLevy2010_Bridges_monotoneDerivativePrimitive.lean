-- Prove2me | solution 1 for RefractedLevy2010.Bridges.monotoneDerivativePrimitive
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:04:19.969186+00:00
-- url     : https://prove2.me/submissions/b4f6cd01-56f8-4643-9f40-83cf69dd73e9

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal Topology
noncomputable section

theorem solution (f : ℝ → ℝ) (hf : Monotone f)
    (hc : ContinuousWithinAt f (Ici 0) 0)
    (hlip : ∀ a b : ℝ, 0 < a → a ≤ b → ∃ K : ℝ≥0, LipschitzOnWith K f (Icc a b))
    (b : ℝ) (hb : 0 ≤ b) :
    IntegrableOn (deriv f) (Ioc 0 b) ∧
      (∫ x in Ioc (0 : ℝ) b, deriv f x) = f b-f 0 := by
  rcases hb.eq_or_lt with hb|hb
  · simp [← hb]
  let a (n : ℕ) := b * (1 / ((n : ℝ)+1))
  have ha (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  have hab (n : ℕ) : a n ≤ b := by
    have hn : (0 : ℝ) ≤ n := by positivity
    have hden : (0 : ℝ) < (n : ℝ)+1 := by positivity
    have h1 : 1 / ((n : ℝ)+1) ≤ 1 := (div_le_one hden).2 (by linarith)
    dsimp [a]
    simpa only [mul_one] using (mul_le_mul_of_nonneg_left h1 hb.le)
  have hat : Tendsto a atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul b
  have hfw : Tendsto a atTop (𝓝[Ici 0] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hat, Eventually.of_forall fun n => (ha n).le⟩
  have hi (n : ℕ) : IntegrableOn (deriv f) (Ioc (a n) b) ∧
      (∫ x in Ioc (a n) b, deriv f x) = f b-f (a n) := by
    obtain ⟨K,hK⟩ := hlip (a n) b (ha n) (hab n)
    have hKu : LipschitzOnWith K f (uIcc (a n) b) := by rwa [uIcc_of_le (hab n)]
    have hAC := hKu.absolutelyContinuousOnInterval
    exact ⟨hAC.intervalIntegrable_deriv.1,
      by rw [← intervalIntegral.integral_of_le (hab n),hAC.integral_deriv_eq_sub]⟩
  have hInt : IntegrableOn (deriv f) (Ioc 0 b) :=
    integrableOn_Ioc_of_intervalIntegral_norm_bounded_left (fun n => (hi n).1) hat
      (Eventually.of_forall fun n => by
        simp only [Real.norm_eq_abs, abs_of_nonneg hf.deriv_nonneg]
        rw [(hi n).2]
        exact sub_le_sub_left (hf (ha n).le) _)
  refine ⟨hInt,?_⟩
  have hcover := aecover_Ioc_of_Ioc (μ := volume) hat
    (tendsto_const_nhds (x := b) (f := atTop))
  have ht := hcover.integral_tendsto_of_countably_generated hInt
  have ht' : Tendsto (fun n => ∫ x in Ioc (a n) b, deriv f x) atTop
      (𝓝 (∫ x in Ioc (0 : ℝ) b, deriv f x)) := by
    apply ht.congr
    intro n
    rw [Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr]
    exact Ioc_subset_Ioc_left (ha n).le
  exact tendsto_nhds_unique ht' ((tendsto_const_nhds.sub (show Tendsto (f ∘ a) atTop (𝓝 (f 0)) from Filter.Tendsto.comp hc hfw)).congr
    (fun n => (hi n).2.symm))
