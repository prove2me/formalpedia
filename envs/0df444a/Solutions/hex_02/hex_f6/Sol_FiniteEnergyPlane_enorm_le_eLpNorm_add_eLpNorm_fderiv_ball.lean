-- Prove2me | solution 1 for FiniteEnergyPlane.enorm_le_eLpNorm_add_eLpNorm_fderiv_ball
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-05T23:51:18.381298+00:00
-- url     : https://prove2.me/submissions/8b681ac0-a88f-4e40-8be6-a39dfe9cf765

import Theorems.hex_65.hex_bf.Thm_JHolomorphic_enorm_sub_le_of_contDiffOn_ball
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

theorem enorm_le_eLpNorm_add_eLpNorm_fderiv_ball_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (p : ℝ≥0∞) (hp : 2 < p) (hp' : p < ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : ℂ → E, ContDiffOn ℝ 1 g (ball 0 1) → ∀ z ∈ ball (0 : ℂ) 1,
      ‖g z‖ₑ ≤ ENNReal.ofReal C * (eLpNorm g p (volume.restrict (ball 0 1)) +
        eLpNorm (fderiv ℝ g) p (volume.restrict (ball 0 1))) := by
  have hp1 : 1 ≤ p := le_trans (by norm_num) hp.le
  have hp0 : p ≠ 0 := by positivity
  have hpT : p ≠ ⊤ := hp'.ne
  have hpr : 2 < p.toReal := by
    have := (ENNReal.toReal_lt_toReal (by norm_num) hpT).2 hp
    simpa using this
  have hpofr : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal hpT
  obtain ⟨CM, hCM⟩ := JHolomorphic.enorm_sub_le_of_contDiffOn_ball (E := E) p.toReal hpr
  set μ : Measure ℂ := volume.restrict (ball (0 : ℂ) 1) with hμ
  set m : ℝ≥0∞ := ENNReal.ofReal 1 ^ 2 * NNReal.pi with hm
  have hμuniv : μ univ = m := by
    rw [hμ, Measure.restrict_apply_univ, Complex.volume_ball]
  have hm0 : m ≠ 0 := by
    rw [hm]; refine mul_ne_zero (pow_ne_zero _ ?_) ?_
    · simp
    · simp [NNReal.pi_ne_zero]
  have hmT : m ≠ ⊤ := by rw [hm]; exact ENNReal.mul_ne_top (by simp) (by simp)
  set a : ℝ≥0∞ := m ^ p.toReal⁻¹ with ha
  have hpinv : 0 < p.toReal⁻¹ := inv_pos.2 (by linarith)
  have ha0 : a ≠ 0 := by
    rw [ha]; exact (ENNReal.rpow_pos (pos_iff_ne_zero.2 hm0) hmT).ne'
  have haT : a ≠ ⊤ := by rw [ha]; exact ENNReal.rpow_ne_top_of_nonneg hpinv.le hmT
  set K0 : ℝ≥0∞ := ENNReal.ofReal (CM * (1 : ℝ) ^ (1 - 2 / p.toReal)) with hK0
  set Cen : ℝ≥0∞ := a⁻¹ + K0 with hCen
  have hCenT : Cen ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.inv_ne_top.2 ha0, ENNReal.ofReal_ne_top⟩
  refine ⟨Cen.toReal, ENNReal.toReal_nonneg, ?_⟩
  intro g hg z hz
  rw [ENNReal.ofReal_toReal hCenT]
  have hμ0 : μ ≠ 0 := by
    intro h; apply hm0; rw [← hμuniv, h]; rfl
  have hgm : AEStronglyMeasurable g μ :=
    hg.continuousOn.aestronglyMeasurable measurableSet_ball
  set K : ℝ≥0∞ := K0 * eLpNorm (fderiv ℝ g) p μ with hK
  have hosc : ∀ᵐ y ∂μ, ‖g z - g y‖ₑ ≤ K := by
    refine ae_restrict_of_forall_mem measurableSet_ball fun y hy => ?_
    have := hCM 0 1 (by norm_num) g hg z hz y hy
    rwa [hpofr] at this
  have hsplit : (fun _ : ℂ => g z) = g + fun y => g z - g y := by
    funext y; simp
  have hconst : eLpNorm (fun _ : ℂ => g z) p μ = ‖g z‖ₑ * a := by
    rw [eLpNorm_const _ hp0 hμ0, hμuniv, ha, one_div]
  have hmain : ‖g z‖ₑ * a ≤ eLpNorm g p μ + K * a := by
    rw [← hconst, hsplit]
    refine (eLpNorm_add_le hgm (aestronglyMeasurable_const.sub hgm) hp1).trans ?_
    gcongr
    refine (eLpNorm_le_of_ae_enorm_bound hosc).trans_eq ?_
    rw [hμuniv, smul_eq_mul, ha]
  have hpt : ‖g z‖ₑ ≤ a⁻¹ * eLpNorm g p μ + K := by
    have h1 : ‖g z‖ₑ = ‖g z‖ₑ * a * a⁻¹ := by
      rw [mul_assoc, ENNReal.mul_inv_cancel ha0 haT, mul_one]
    rw [h1]
    calc ‖g z‖ₑ * a * a⁻¹ ≤ (eLpNorm g p μ + K * a) * a⁻¹ := by gcongr
      _ = a⁻¹ * eLpNorm g p μ + K := by
        rw [add_mul, mul_assoc, ENNReal.mul_inv_cancel ha0 haT, mul_one, mul_comm]
  refine hpt.trans ?_
  set A := eLpNorm g p μ
  set D := eLpNorm (fderiv ℝ g) p μ
  calc a⁻¹ * A + K = a⁻¹ * A + K0 * D := by rw [hK]
    _ ≤ (a⁻¹ + K0) * A + (a⁻¹ + K0) * D := by
        gcongr
        · exact le_self_add
        · exact le_add_self
    _ = (a⁻¹ + K0) * (A + D) := by rw [← mul_add]

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

theorem solution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (p : ℝ≥0∞) (hp : 2 < p) (hp' : p < ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : ℂ → E, ContDiffOn ℝ 1 g (ball 0 1) → ∀ z ∈ ball (0 : ℂ) 1,
      ‖g z‖ₑ ≤ ENNReal.ofReal C * (eLpNorm g p (volume.restrict (ball 0 1)) +
        eLpNorm (fderiv ℝ g) p (volume.restrict (ball 0 1))) :=
  enorm_le_eLpNorm_add_eLpNorm_fderiv_ball_aux p hp hp'
