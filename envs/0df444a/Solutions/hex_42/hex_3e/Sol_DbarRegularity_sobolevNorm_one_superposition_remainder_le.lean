-- Prove2me | solution 1 for DbarRegularity.sobolevNorm_one_superposition_remainder_le
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-06T10:51:34.903297+00:00
-- url     : https://prove2.me/submissions/847e56e4-3a39-4986-83c4-1e097e2e10d3

import Definitions.hex_7d.hex_77.Def_DbarRegularity_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib
import Theorems.hex_f1.hex_7c.Thm_DbarRegularity_norm_superposition_remainder_and_fderiv_le
import Theorems.hex_2b.hex_fc.Thm_DbarRegularity_eLpNorm_le_of_norm_le_const_add_mul_norm



namespace DbarRegularity

open MeasureTheory Metric
open scoped ENNReal NNReal

theorem sobolevNorm_one_superposition_remainder_le_aux {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] (p : ℝ≥0∞) (hp : 1 ≤ p)
    (hp' : p < ⊤) (ρ M : ℝ) :
    ∃ C : ℝ≥0, ∀ (f f₀ : ℂ × X → Y) (ε : ℝ),
      ContDiffOn ℝ 3 f (ball (0 : ℂ) 1 ×ˢ ball (0 : X) ρ) →
      ContDiffOn ℝ 2 f₀ (ball (0 : ℂ) 1 ×ˢ ball (0 : X) ρ) →
      (∀ x ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : X) ρ, ∀ m ≤ 3, ‖iteratedFDeriv ℝ m f x‖ ≤ M) →
      (∀ x ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : X) ρ, ∀ m ≤ 2,
        ‖iteratedFDeriv ℝ m (fun y => f y - f₀ y) x‖ ≤ ε) →
      ∀ (a b : ℂ → X) (α β : ℝ≥0∞), ContDiffOn ℝ 1 a (ball 0 1) → ContDiffOn ℝ 1 b (ball 0 1) →
        (∀ z ∈ ball (0 : ℂ) 1, ENNReal.ofReal ‖a z‖ ≤ α) →
        (∀ z ∈ ball (0 : ℂ) 1, ENNReal.ofReal ‖b z‖ ≤ β) → α + β < ENNReal.ofReal ρ →
        sobolevNorm 1 p (ball 0 1)
            (fun z => f (z, a z + b z) - f (z, a z) - fderiv ℝ (fun x => f₀ (z, x)) 0 (b z)) ≤
          C * (ENNReal.ofReal ε + α + β) *
              (β + eLpNorm (fun z => fderiv ℝ b z) p (volume.restrict (ball 0 1))) +
            C * β * eLpNorm (fun z => fderiv ℝ a z) p (volume.restrict (ball 0 1)) := by
  set V : ℝ≥0∞ := volume (ball (0 : ℂ) 1) ^ (1 / p.toReal) with hVdef
  have hV : V ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) measure_ball_lt_top.ne
  set K : ℝ≥0 := max M.toNNReal 1 with hKdef
  have hKM : M ≤ (K : ℝ) := (Real.le_coe_toNNReal M).trans (by simp [hKdef])
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by simp [hKdef]
  refine ⟨K * (2 * V.toNNReal + 1), ?_⟩
  intro f f₀ ε hf hf₀ hM hε a b α β ha hb hαa hβb hαβ
  have hαβt : α + β < ⊤ := hαβ.trans ENNReal.ofReal_lt_top
  have hα : α ≠ ⊤ := (le_self_add.trans_lt hαβt).ne
  have hβ : β ≠ ⊤ := (le_add_self.trans_lt hαβt).ne
  set r := α.toReal with hrdef
  set s := β.toReal with hsdef
  have hr0 : 0 ≤ r := ENNReal.toReal_nonneg
  have hs0 : 0 ≤ s := ENNReal.toReal_nonneg
  have har : ∀ z ∈ ball (0 : ℂ) 1, ‖a z‖ ≤ r := fun z hz =>
    (ENNReal.ofReal_le_iff_le_toReal hα).1 (hαa z hz)
  have hbs : ∀ z ∈ ball (0 : ℂ) 1, ‖b z‖ ≤ s := fun z hz =>
    (ENNReal.ofReal_le_iff_le_toReal hβ).1 (hβb z hz)
  have hrs : r + s < ρ := by
    have : ENNReal.ofReal (r + s) = α + β := by
      rw [ENNReal.ofReal_add hr0 hs0, ENNReal.ofReal_toReal hα, ENNReal.ofReal_toReal hβ]
    rw [← this] at hαβ
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).1 hαβ
  have hρ : 0 < ρ := by linarith
  have hz0 : ((0 : ℂ), (0 : X)) ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : X) ρ :=
    ⟨mem_ball_self one_pos, mem_ball_self hρ⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM _ hz0 0 (by norm_num))
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hε _ hz0 0 (by norm_num))
  set c := M * (r + s) + ε with hcdef
  have hc0 : 0 ≤ c := by positivity
  set N := fun z => f (z, a z + b z) - f (z, a z) - fderiv ℝ (fun x => f₀ (z, x)) 0 (b z)
    with hNdef
  have hpt : ∀ z ∈ ball (0 : ℂ) 1, ‖N z‖ ≤ c * s ∧
      ‖fderiv ℝ N z‖ ≤ c * s + (M * s) * ‖fderiv ℝ a z‖ + c * ‖fderiv ℝ b z‖ := by
    intro z hz
    have hda : DifferentiableAt ℝ a z :=
      (ha.differentiableOn (by norm_num) z hz).differentiableAt (isOpen_ball.mem_nhds hz)
    have hdb : DifferentiableAt ℝ b z :=
      (hb.differentiableOn (by norm_num) z hz).differentiableAt (isOpen_ball.mem_nhds hz)
    have hab : ‖a z‖ + ‖b z‖ < ρ := by linarith [har z hz, hbs z hz]
    obtain ⟨h1, h2⟩ := norm_superposition_remainder_and_fderiv_le (ball (0 : ℂ) 1) isOpen_ball
      ρ M ε f f₀ hf hf₀ hM hε a b z hz hda hdb hab
    have hcz : M * (‖a z‖ + ‖b z‖) + ε ≤ c := by
      have := add_le_add (har z hz) (hbs z hz)
      rw [hcdef]; gcongr
    constructor
    · calc ‖N z‖ ≤ (M * (‖a z‖ + ‖b z‖) + ε) * ‖b z‖ := h1
        _ ≤ c * s := mul_le_mul hcz (hbs z hz) (norm_nonneg _) hc0
    · calc ‖fderiv ℝ N z‖ ≤ (M * (‖a z‖ + ‖b z‖) + ε) * (‖b z‖ + ‖fderiv ℝ b z‖) +
            M * ‖b z‖ * ‖fderiv ℝ a z‖ := h2
        _ ≤ c * (s + ‖fderiv ℝ b z‖) + M * s * ‖fderiv ℝ a z‖ := by
            gcongr
            · exact hbs z hz
            · exact hbs z hz
        _ = c * s + (M * s) * ‖fderiv ℝ a z‖ + c * ‖fderiv ℝ b z‖ := by ring
  have hDa : AEStronglyMeasurable (fun z => fderiv ℝ a z) (volume.restrict (ball (0 : ℂ) 1)) :=
    (ha.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).aestronglyMeasurable measurableSet_ball
  have hDb : AEStronglyMeasurable (fun z => fderiv ℝ b z) (volume.restrict (ball (0 : ℂ) 1)) :=
    (hb.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).aestronglyMeasurable measurableSet_ball
  have hp'' : p ≠ ⊤ := hp'.ne
  have L0 := eLpNorm_le_of_norm_le_const_add_mul_norm (μ := volume.restrict (ball (0 : ℂ) 1)) p hp
    hp'' (iteratedFDeriv ℝ 0 N) _ _ hDa hDb (c * s) 0 0 (by positivity) le_rfl le_rfl
    ((ae_restrict_iff' measurableSet_ball).2 (Filter.Eventually.of_forall fun z hz => by
      rw [norm_iteratedFDeriv_zero]; simpa using (hpt z hz).1))
  have L1 := eLpNorm_le_of_norm_le_const_add_mul_norm (μ := volume.restrict (ball (0 : ℂ) 1)) p hp
    hp'' (iteratedFDeriv ℝ 1 N) _ _ hDa hDb (c * s) (M * s) c (by positivity) (by positivity) hc0
    ((ae_restrict_iff' measurableSet_ball).2 (Filter.Eventually.of_forall fun z hz => by
      rw [norm_iteratedFDeriv_one]; exact (hpt z hz).2))
  rw [Measure.restrict_apply_univ, ← hVdef] at L0 L1
  have hsob : sobolevNorm 1 p (ball 0 1) N = eLpNorm (iteratedFDeriv ℝ 0 N) p
      (volume.restrict (ball 0 1)) + eLpNorm (iteratedFDeriv ℝ 1 N) p (volume.restrict (ball 0 1)) := by
    simp [sobolevNorm, Finset.sum_range_succ]
  rw [hsob]
  set P := eLpNorm (fun z => fderiv ℝ a z) p (volume.restrict (ball (0 : ℂ) 1))
  set Q := eLpNorm (fun z => fderiv ℝ b z) p (volume.restrict (ball (0 : ℂ) 1))
  set E := ENNReal.ofReal ε + α + β with hEdef
  have hE : ENNReal.ofReal (ε + r + s) = E := by
    rw [ENNReal.ofReal_add (by positivity) hs0, ENNReal.ofReal_add hε0 hr0,
      ENNReal.ofReal_toReal hα, ENNReal.ofReal_toReal hβ]
  have hc : ENNReal.ofReal c ≤ K * E := by
    have h1 : c ≤ (K : ℝ) * (ε + r + s) := by
      rw [hcdef]; nlinarith
    calc ENNReal.ofReal c ≤ ENNReal.ofReal ((K : ℝ) * (ε + r + s)) := ENNReal.ofReal_le_ofReal h1
      _ = K * E := by rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal, hE]
  have hcs : ENNReal.ofReal (c * s) ≤ K * E * β := by
    rw [ENNReal.ofReal_mul hc0, ENNReal.ofReal_toReal hβ]
    gcongr
  have hMs : ENNReal.ofReal (M * s) ≤ K * β := by
    rw [ENNReal.ofReal_mul hM0, ENNReal.ofReal_toReal hβ]
    gcongr
    exact ENNReal.coe_le_coe.2 (le_max_left _ _)
  have hC : ((K * (2 * V.toNNReal + 1) : ℝ≥0) : ℝ≥0∞) = K * (2 * V + 1) := by
    push_cast
    rw [ENNReal.coe_toNNReal hV]
  rw [hC]
  calc _ ≤ (ENNReal.ofReal (c * s) * V + ENNReal.ofReal 0 * P + ENNReal.ofReal 0 * Q) +
        (ENNReal.ofReal (c * s) * V + ENNReal.ofReal (M * s) * P + ENNReal.ofReal c * Q) :=
        add_le_add L0 L1
    _ ≤ (K * E * β * V + 0 + 0) + (K * E * β * V + K * β * P + K * E * Q) := by
        simp only [ENNReal.ofReal_zero, zero_mul]
        gcongr
    _ ≤ (K * E * β * V + 0 + 0) + (K * E * β * V + K * β * P + K * E * Q) +
          (K * E * β + 2 * K * V * E * Q + 2 * K * V * β * P) := le_self_add
    _ = K * (2 * V + 1) * E * (β + Q) + K * (2 * V + 1) * β * P := by ring

end DbarRegularity

open DbarRegularity

open MeasureTheory Metric
open scoped ENNReal NNReal

theorem solution {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] (p : ℝ≥0∞) (hp : 1 ≤ p)
    (hp' : p < ⊤) (ρ M : ℝ) :
    ∃ C : ℝ≥0, ∀ (f f₀ : ℂ × X → Y) (ε : ℝ),
      ContDiffOn ℝ 3 f (ball (0 : ℂ) 1 ×ˢ ball (0 : X) ρ) →
      ContDiffOn ℝ 2 f₀ (ball (0 : ℂ) 1 ×ˢ ball (0 : X) ρ) →
      (∀ x ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : X) ρ, ∀ m ≤ 3, ‖iteratedFDeriv ℝ m f x‖ ≤ M) →
      (∀ x ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : X) ρ, ∀ m ≤ 2,
        ‖iteratedFDeriv ℝ m (fun y => f y - f₀ y) x‖ ≤ ε) →
      ∀ (a b : ℂ → X) (α β : ℝ≥0∞), ContDiffOn ℝ 1 a (ball 0 1) → ContDiffOn ℝ 1 b (ball 0 1) →
        (∀ z ∈ ball (0 : ℂ) 1, ENNReal.ofReal ‖a z‖ ≤ α) →
        (∀ z ∈ ball (0 : ℂ) 1, ENNReal.ofReal ‖b z‖ ≤ β) → α + β < ENNReal.ofReal ρ →
        sobolevNorm 1 p (ball 0 1)
            (fun z => f (z, a z + b z) - f (z, a z) - fderiv ℝ (fun x => f₀ (z, x)) 0 (b z)) ≤
          C * (ENNReal.ofReal ε + α + β) *
              (β + eLpNorm (fun z => fderiv ℝ b z) p (volume.restrict (ball 0 1))) +
            C * β * eLpNorm (fun z => fderiv ℝ a z) p (volume.restrict (ball 0 1)) :=
  sobolevNorm_one_superposition_remainder_le_aux p hp hp' ρ M
