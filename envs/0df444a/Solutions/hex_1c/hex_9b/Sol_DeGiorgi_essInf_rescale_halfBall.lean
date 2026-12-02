-- Prove2me | solution 1 for DeGiorgi.essInf_rescale_halfBall
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:32:34.246247+00:00
-- url     : https://prove2.me/submissions/7821574d-a8ee-4f9a-bd3d-1cefd11660f7

import Definitions.hex_57.hex_90.Def_DeGiorgi_BallScaling
import Definitions.hex_ce.hex_77.Def_DeGiorgi_BallExtension
import Definitions.hex_9f.hex_67.Def_DeGiorgi_PositivePart
import Definitions.hex_19.hex_f3.Def_DeGiorgi_Localization
import Theorems.hex_3a.hex_d5.Thm_DeGiorgi_affine_preimage_ball_mul
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827


section
noncomputable section
open MeasureTheory
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace EllipticCoeff
end EllipticCoeff
namespace NormalizedEllipticCoeff
end NormalizedEllipticCoeff
omit [NeZero d] in
private theorem affine_map_restrict_ball_mul
    {x₀ : E} {R ρ : ℝ} (hR : 0 < R) :
    Measure.map (fun z : E => x₀ + R • z) (volume.restrict (Metric.ball (0 : E) ρ)) =
      ENNReal.ofReal (|R ^ Module.finrank ℝ E|⁻¹) •
        (volume.restrict (Metric.ball x₀ (R * ρ))) := by
  have hmeas : Measurable (fun z : E => x₀ + R • z) :=
    (measurable_const_add x₀).comp (measurable_const_smul R)
  calc
    Measure.map (fun z : E => x₀ + R • z) (volume.restrict (Metric.ball (0 : E) ρ))
        = Measure.map (fun z : E => x₀ + R • z)
            (volume.restrict ((fun z : E => x₀ + R • z) ⁻¹' Metric.ball x₀ (R * ρ))) := by
              rw [affine_preimage_ball_mul (d := d) (x₀ := x₀) (R := R) (ρ := ρ) hR]
    _ = (Measure.map (fun z : E => x₀ + R • z) volume).restrict (Metric.ball x₀ (R * ρ)) := by
          rw [Measure.restrict_map hmeas measurableSet_ball]
    _ = (ENNReal.ofReal (|R ^ Module.finrank ℝ E|⁻¹) • (volume : Measure E)).restrict
          (Metric.ball x₀ (R * ρ)) := by
            rw [show (fun z : E => x₀ + R • z) = (fun z => x₀ + z) ∘ (fun z => R • z) from rfl]
            rw [← Measure.map_map (measurable_const_add x₀) (measurable_const_smul R)]
            rw [Measure.map_addHaar_smul volume hR.ne']
            rw [Measure.map_smul, (measurePreserving_add_left volume x₀).map_eq, abs_inv]
    _ = ENNReal.ofReal (|R ^ Module.finrank ℝ E|⁻¹) •
          (volume.restrict (Metric.ball x₀ (R * ρ))) := by
            rw [Measure.restrict_smul]
omit [NeZero d] in
private theorem affine_scale_measure_ne_zero
    {R : ℝ} (hR : 0 < R) :
    ENNReal.ofReal (|R ^ Module.finrank ℝ E|⁻¹) ≠ 0 := by
  rw [ENNReal.ofReal_ne_zero_iff]
  have hpow_ne : R ^ Module.finrank ℝ E ≠ 0 := by
    exact pow_ne_zero _ hR.ne'
  have habs_pos : 0 < |R ^ Module.finrank ℝ E| := by
    exact abs_pos.mpr hpow_ne
  exact inv_pos.mpr habs_pos
end DeGiorgi
end
end

set_option autoImplicit false
noncomputable section
open MeasureTheory
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d]
set_option maxHeartbeats 5000000
namespace DeGiorgi
theorem _root_.solution
    {x₀ : E} {R : ℝ} (hR : 0 < R) {u : E → ℝ} :
    essInf (fun z : E => u (x₀ + R • z))
        (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))) =
      essInf u (volume.restrict (Metric.ball x₀ (R / 2 : ℝ))) := by
  let μsrc : Measure E := volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))
  let μdst : Measure E := volume.restrict (Metric.ball x₀ (R / 2 : ℝ))
  let T : E → E := fun z => x₀ + R • z
  have hmap :
      Measure.map T μsrc =
        ENNReal.ofReal (|R ^ Module.finrank ℝ E|⁻¹) • μdst := by
    simpa [μsrc, μdst, T, div_eq_mul_inv] using
      affine_map_restrict_ball_mul (d := d) (x₀ := x₀) (R := R) (ρ := (1 / 2 : ℝ)) hR
  have hiff :
      ∀ a : ℝ,
        (∀ᵐ z ∂μsrc, a ≤ u (T z)) ↔ ∀ᵐ x ∂μdst, a ≤ u x := by
    intro a
    constructor
    · intro h
      have hmap_ae : ∀ᵐ x ∂ Measure.map T μsrc, a ≤ u x :=
        (affineMeasurableEmbedding (d := d) (x₀ := x₀) (R := R) hR).ae_map_iff.2 h
      rw [hmap, Measure.ae_ennreal_smul_measure_eq
        (affine_scale_measure_ne_zero (d := d) hR)] at hmap_ae
      exact hmap_ae
    · intro h
      have hmap_ae : ∀ᵐ x ∂ Measure.map T μsrc, a ≤ u x := by
        rw [hmap]
        rw [Measure.ae_ennreal_smul_measure_eq
          (affine_scale_measure_ne_zero (d := d) hR)]
        exact h
      exact (affineMeasurableEmbedding (d := d) (x₀ := x₀) (R := R) hR).ae_map_iff.1 hmap_ae
  rw [essInf_eq_sSup, essInf_eq_sSup]
  congr 1
  ext a
  simpa [μsrc, μdst, T, ae_iff, not_le] using hiff a
end DeGiorgi
