-- Prove2me | solution 1 for FiniteEnergyPlane.enorm_sub_le_halfBall_of_contDiffOn
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-03T11:29:18.065087+00:00
-- url     : https://prove2.me/submissions/73b83856-c69a-46b4-9367-1079a86f5bbb

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting
import Theorems.hex_65.hex_bf.Thm_JHolomorphic_enorm_sub_le_of_contDiffOn_ball
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Order.Filter.Basic



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

theorem halfBallOsc_im_ge (c w : ℂ) : c.im - dist w c ≤ w.im := by
  have h := Complex.abs_im_le_norm (w - c)
  rw [Complex.sub_im, ← dist_eq_norm] at h
  linarith [neg_abs_le (w.im - c.im)]

theorem halfBallOsc_dist_lt (z c : ℂ) (a : ℝ) (h : |z.re - c.re| < a) (h' : |z.im - c.im| ≤ a) :
    dist z c < 2 * a := by
  have ha : 0 < a := lt_of_le_of_lt (abs_nonneg _) h
  rw [dist_eq_norm]
  have h1 := Complex.norm_le_abs_re_add_abs_im (z - c)
  rw [Complex.sub_re, Complex.sub_im] at h1
  linarith

theorem enorm_sub_le_halfBall_of_contDiffOn_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (p : ℝ) (hp : 2 < p) :
    ∃ C : ℝ, ∀ (x₀ r : ℝ), 0 < r → ∀ g : ℂ → E,
      ContinuousOn g (ball (x₀ : ℂ) (4 * r) ∩ {z : ℂ | 0 ≤ z.im}) →
      ContDiffOn ℝ 1 g (ball (x₀ : ℂ) (4 * r) ∩ {z : ℂ | 0 < z.im}) →
      ∀ z ∈ ball (x₀ : ℂ) r ∩ {z : ℂ | 0 < z.im}, ‖g z - g x₀‖ₑ ≤
        ENNReal.ofReal (C * r ^ (1 - 2 / p)) * eLpNorm (fderiv ℝ g) (ENNReal.ofReal p)
          (volume.restrict (ball (x₀ : ℂ) (4 * r) ∩ {z : ℂ | 0 < z.im})) := by
  obtain ⟨C0, hC0⟩ := JHolomorphic.enorm_sub_le_of_contDiffOn_ball (E := E) p hp
  set C1 := max C0 0 with hC1def
  have hC1 : 0 ≤ C1 := le_max_right _ _
  refine ⟨C1 * (1 + 2 ^ (1 - 2 / p)), fun x₀ r hr g hgc hgd z hz => ?_⟩
  set U := ball (x₀ : ℂ) (4 * r) ∩ {z : ℂ | 0 < z.im} with hUdef
  set M := eLpNorm (fderiv ℝ g) (ENNReal.ofReal p) (volume.restrict U) with hMdef
  have hz1 : dist z x₀ < r := hz.1
  have hz2 : 0 < z.im := hz.2
  have hre : |z.re - x₀| < r := by
    have h := Complex.abs_re_le_norm (z - x₀)
    rw [Complex.sub_re, Complex.ofReal_re, ← dist_eq_norm] at h
    linarith
  have him : z.im < r := by
    have h := Complex.abs_im_le_norm (z - x₀)
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero, ← dist_eq_norm] at h
    linarith [le_abs_self z.im]
  -- the two discs
  set w₁ : ℂ := (z.re : ℂ) + (r : ℂ) * Complex.I with hw₁
  set c₂ : ℂ := (x₀ : ℂ) + ((2 * r : ℝ) : ℂ) * Complex.I with hc₂
  have hw₁re : w₁.re = z.re := by simp [hw₁]
  have hw₁im : w₁.im = r := by simp [hw₁]
  have hc₂re : c₂.re = x₀ := by simp [hc₂]
  have hc₂im : c₂.im = 2 * r := by simp [hc₂]
  have hB1U : ball w₁ r ⊆ U := by
    intro w hw
    have hw' : dist w w₁ < r := hw
    refine ⟨?_, ?_⟩
    · have h1 : dist w₁ (x₀ : ℂ) < 2 * r := halfBallOsc_dist_lt _ _ r
        (by rw [hw₁re, Complex.ofReal_re]; exact hre)
        (by rw [hw₁im, Complex.ofReal_im, sub_zero, abs_of_pos hr])
      show dist w x₀ < 4 * r
      linarith [dist_triangle w w₁ x₀]
    · show 0 < w.im
      have := halfBallOsc_im_ge w₁ w
      rw [hw₁im] at this; linarith
  have hB2U : ball c₂ (2 * r) ⊆ U := by
    intro w hw
    have hw' : dist w c₂ < 2 * r := hw
    refine ⟨?_, ?_⟩
    · have h1 : dist c₂ (x₀ : ℂ) = 2 * r := by
        rw [Complex.dist_of_re_eq (by rw [hc₂re, Complex.ofReal_re]), hc₂im,
          Complex.ofReal_im, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
      show dist w x₀ < 4 * r
      linarith [dist_triangle w c₂ x₀]
    · show 0 < w.im
      have := halfBallOsc_im_ge c₂ w
      rw [hc₂im] at this; linarith
  have hzB1 : z ∈ ball w₁ r := by
    rw [mem_ball, Complex.dist_of_re_eq hw₁re.symm, hw₁im, Real.dist_eq,
      abs_sub_lt_iff]
    constructor <;> linarith
  have hw₁B1 : w₁ ∈ ball w₁ r := mem_ball_self hr
  have hw₁B2 : w₁ ∈ ball c₂ (2 * r) := by
    rw [mem_ball]
    exact halfBallOsc_dist_lt _ _ r (by rw [hw₁re, hc₂re]; exact hre)
      (by rw [hw₁im, hc₂im, show r - 2 * r = -r by ring, abs_neg, abs_of_pos hr])
  have hg1 : ContDiffOn ℝ 1 g (ball w₁ r) := hgd.mono hB1U
  have hg2 : ContDiffOn ℝ 1 g (ball c₂ (2 * r)) := hgd.mono hB2U
  have hM1 : eLpNorm (fderiv ℝ g) (ENNReal.ofReal p) (volume.restrict (ball w₁ r)) ≤ M :=
    eLpNorm_mono_measure _ (Measure.restrict_mono hB1U le_rfl)
  have hM2 : eLpNorm (fderiv ℝ g) (ENNReal.ofReal p) (volume.restrict (ball c₂ (2 * r))) ≤ M :=
    eLpNorm_mono_measure _ (Measure.restrict_mono hB2U le_rfl)
  have hra : 0 ≤ r ^ (1 - 2 / p) := Real.rpow_nonneg hr.le _
  have h2ra : (2 * r) ^ (1 - 2 / p) = 2 ^ (1 - 2 / p) * r ^ (1 - 2 / p) :=
    Real.mul_rpow (by norm_num) hr.le
  have h2a : 0 ≤ (2 : ℝ) ^ (1 - 2 / p) := Real.rpow_nonneg (by norm_num) _
  set B : ℝ≥0∞ := ENNReal.ofReal (C1 * r ^ (1 - 2 / p)) * M +
    ENNReal.ofReal (C1 * (2 * r) ^ (1 - 2 / p)) * M with hBdef
  have hwε : ∀ ε ∈ Ioo (0 : ℝ) (4 * r), (x₀ : ℂ) + (ε : ℂ) * Complex.I ∈ ball c₂ (2 * r) := by
    intro ε hε
    rw [mem_ball, Complex.dist_of_re_eq (by simp [hc₂re]), hc₂im, Real.dist_eq]
    have : ((x₀ : ℂ) + (ε : ℂ) * Complex.I).im = ε := by simp
    rw [this, abs_sub_lt_iff]; constructor <;> linarith [hε.1, hε.2]
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      ‖g z - g ((x₀ : ℂ) + (ε : ℂ) * Complex.I)‖ₑ ≤ B := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 4 * r by linarith)] with ε hε
    calc ‖g z - g ((x₀ : ℂ) + (ε : ℂ) * Complex.I)‖ₑ
        = ‖(g z - g w₁) + (g w₁ - g ((x₀ : ℂ) + (ε : ℂ) * Complex.I))‖ₑ := by
          rw [sub_add_sub_cancel]
      _ ≤ ‖g z - g w₁‖ₑ + ‖g w₁ - g ((x₀ : ℂ) + (ε : ℂ) * Complex.I)‖ₑ := enorm_add_le _ _
      _ ≤ B := add_le_add
          ((hC0 w₁ r hr g hg1 z hzB1 w₁ hw₁B1).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right (le_max_left _ _) hra)) hM1))
          ((hC0 c₂ (2 * r) (by positivity) g hg2 w₁ hw₁B2 _ (hwε ε hε)).trans
            (mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _)
              (Real.rpow_nonneg (by positivity) _))) hM2))
  have hx₀mem : (x₀ : ℂ) ∈ ball (x₀ : ℂ) (4 * r) ∩ {z : ℂ | 0 ≤ z.im} :=
    ⟨mem_ball_self (by linarith), by simp⟩
  have hpath : Tendsto (fun ε : ℝ => (x₀ : ℂ) + (ε : ℂ) * Complex.I) (𝓝[>] 0)
      (𝓝[ball (x₀ : ℂ) (4 * r) ∩ {z : ℂ | 0 ≤ z.im}] (x₀ : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hc : Continuous (fun ε : ℝ => (x₀ : ℂ) + (ε : ℂ) * Complex.I) := by fun_prop
      have h := hc.tendsto 0
      simp only [Complex.ofReal_zero, zero_mul, add_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 4 * r by linarith)] with ε hε
      have h := hB2U (hwε ε hε)
      exact ⟨h.1, (show (0:ℝ) < _ from h.2).le⟩
  have htend : Tendsto (fun ε : ℝ => ‖g z - g ((x₀ : ℂ) + (ε : ℂ) * Complex.I)‖ₑ) (𝓝[>] 0)
      (𝓝 ‖g z - g x₀‖ₑ) :=
    (continuous_enorm.tendsto _).comp
      (tendsto_const_nhds.sub ((hgc (x₀ : ℂ) hx₀mem).tendsto.comp hpath))
  have hB : ‖g z - g x₀‖ₑ ≤ B := le_of_tendsto htend hev
  refine hB.trans (le_of_eq ?_)
  rw [hBdef, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), h2ra]
  congr 2
  ring

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

theorem solution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (p : ℝ) (hp : 2 < p) :
    ∃ C : ℝ, ∀ (x₀ r : ℝ), 0 < r → ∀ g : ℂ → E,
      ContinuousOn g (ball (x₀ : ℂ) (4 * r) ∩ {z : ℂ | 0 ≤ z.im}) →
      ContDiffOn ℝ 1 g (ball (x₀ : ℂ) (4 * r) ∩ {z : ℂ | 0 < z.im}) →
      ∀ z ∈ ball (x₀ : ℂ) r ∩ {z : ℂ | 0 < z.im}, ‖g z - g x₀‖ₑ ≤
        ENNReal.ofReal (C * r ^ (1 - 2 / p)) * eLpNorm (fderiv ℝ g) (ENNReal.ofReal p)
          (volume.restrict (ball (x₀ : ℂ) (4 * r) ∩ {z : ℂ | 0 < z.im})) :=
  enorm_sub_le_halfBall_of_contDiffOn_aux p hp
