-- Prove2me | solution 1 for DeGiorgi.ae_posPart_le_localMoserBound_on_quarterBall
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:55:12.992676+00:00
-- url     : https://prove2.me/submissions/1f79434e-707c-4c97-b52b-d36b314c4d5c

import Definitions.hex_03.hex_b3.Def_DeGiorgi_Harnack
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
import Definitions.hex_0f.hex_d3.Def_DeGiorgi_Support_IterationConstants
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Algebra.Order.Group.OrderIso
import Mathlib.Topology.Order.Lattice
import Definitions.hex_2c.hex_e2.Def_DeGiorgi_Holder_LocalBounds
import Theorems.hex_a8.hex_36.Thm_DeGiorgi_moserHolderNorm_nonneg
import Theorems.hex_1a.hex_20.Thm_DeGiorgi_closedBall_half_subset_unitBall
import Theorems.hex_66.hex_a7.Thm_DeGiorgi_solution_aestronglyMeasurable_on
import Theorems.hex_fc.hex_ec.Thm_DeGiorgi_integrableOn_posPart_pow_of_integrableOn_abs_pow
import Theorems.hex_7d.hex_a6.Thm_DeGiorgi_halfBallVolumeFactor_eq
import Theorems.hex_c9.hex_5e.Thm_DeGiorgi_localMoserBoundPow_eq
import Theorems.hex_c3.hex_8c.Thm_DeGiorgi_posPartIntegral_le_absIntegral
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5d.hex_3a.Thm_DeGiorgi_IsSolution_restrict_ball
import Theorems.hex_77.hex_f6.Thm_DeGiorgi_IsSubsolution_restrict_ball
import Theorems.hex_71.hex_cb.Thm_DeGiorgi_IsSupersolution_restrict_ball
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_fd.hex_82.Thm_DeGiorgi_linfty_subsolution_Moser_on_ball
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_ff.hex_e5.Thm_DeGiorgi_one_le_C_Moser
import Theorems.hex_f0.hex_72.Thm_P2M_DeGiorgi_EllipticCoeff___nonneg_8b14a882e426
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827



set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μ1" => volume.restrict (Metric.ball (0 : E) 1)
local notation "μhalf" => volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))
namespace DeGiorgi
theorem _root_.solution
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ} {p₀ : ℝ} (hp₀ : 1 < p₀)
    (hsol : IsSolution A.1 u)
    (hInt : IntegrableOn (fun z => |u z| ^ p₀) (Metric.ball (0 : E) 1) volume)
    {x : E} (hx : x ∈ Metric.ball (0 : E) (1 / 2 : ℝ)) :
    ∀ᵐ z ∂ ballMeasure x (1 / 4 : ℝ),
      max (u z) 0 ≤ localMoserPrefactor (d := d) p₀ * moserHolderNorm A u p₀ := by
  have hhalf_closed : Metric.closedBall x (1 / 2 : ℝ) ⊆ Metric.ball (0 : E) 1 :=
    closedBall_half_subset_unitBall (d := d) hx
  have hhalf_ball : Metric.ball x (1 / 2 : ℝ) ⊆ Metric.ball (0 : E) 1 :=
    Metric.ball_subset_closedBall.trans hhalf_closed
  let Ahalf : NormalizedEllipticCoeff d (Metric.ball x (1 / 2 : ℝ)) :=
    NormalizedEllipticCoeff.restrict A hhalf_ball
  have hsubHalf : IsSubsolution Ahalf.1 u := by
    change IsSubsolution ((A.1).restrict (Metric.ball_subset_closedBall.trans hhalf_closed)) u
    exact hsol.1.restrict_ball (d := d) Metric.isOpen_ball (by norm_num) hhalf_closed
  have hu_aesm_half :
      AEStronglyMeasurable u (volume.restrict (Metric.ball x (1 / 2 : ℝ))) := by
    exact solution_aestronglyMeasurable_on (d := d) A hsol hhalf_ball
  have hInt_half_abs :
      IntegrableOn (fun z => |u z| ^ p₀) (Metric.ball x (1 / 2 : ℝ)) volume := by
    exact hInt.mono_set hhalf_ball
  have hInt_half_pos :
      IntegrableOn (fun z => |max (u z) 0| ^ p₀) (Metric.ball x (1 / 2 : ℝ)) volume := by
    exact integrableOn_posPart_pow_of_integrableOn_abs_pow
      (u := u) (s := Metric.ball x (1 / 2 : ℝ))
      (p₀ := p₀) (lt_trans zero_lt_one hp₀) hu_aesm_half hInt_half_abs
  have hlinfty_raw :=
    linfty_subsolution_Moser_on_ball (d := d) hd
      (x₀ := x) (R := (1 / 2 : ℝ)) (by norm_num)
      Ahalf (p₀ := p₀) hp₀ hsubHalf hInt_half_pos
  have hlinfty :
      ∀ᵐ z ∂ ballMeasure x (1 / 4 : ℝ),
        |max (u z) 0| ^ p₀ ≤
          C_Moser d * A.1.Λ ^ ((d : ℝ) / 2) *
            (p₀ / (p₀ - 1)) ^ (d : ℝ) *
            (((1 / 2 : ℝ) ^ Module.finrank ℝ E)⁻¹ *
              ∫ z in Metric.ball x (1 / 2 : ℝ), |max (u z) 0| ^ p₀ ∂volume) := by
    rw [show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num] at hlinfty_raw
    exact hlinfty_raw
  have hhalf_pos_le_abs :
      ∫ z in Metric.ball x (1 / 2 : ℝ), |max (u z) 0| ^ p₀ ∂volume ≤
        ∫ z in Metric.ball x (1 / 2 : ℝ), |u z| ^ p₀ ∂volume := by
    exact posPartIntegral_le_absIntegral
      (u := u) (s := Metric.ball x (1 / 2 : ℝ)) (p₀ := p₀) hp₀ hu_aesm_half hInt_half_abs
  have hhalf_abs_le :
      ∫ z in Metric.ball x (1 / 2 : ℝ), |u z| ^ p₀ ∂volume ≤
        ∫ z in Metric.ball (0 : E) 1, |u z| ^ p₀ ∂volume := by
    exact setIntegral_mono_set hInt
      (ae_of_all _ (by intro z; exact Real.rpow_nonneg (abs_nonneg _) _))
      (ae_of_all _ hhalf_ball)
  have hcoeff_nonneg :
      0 ≤ C_Moser d * A.1.Λ ^ ((d : ℝ) / 2) * (p₀ / (p₀ - 1)) ^ (d : ℝ) := by
    refine mul_nonneg (mul_nonneg ?_ ?_) ?_
    · exact le_trans (by norm_num : (0 : ℝ) ≤ 1) (one_le_C_Moser (d := d))
    · exact Real.rpow_nonneg A.1.Λ_nonneg _
    · have hp₀_pos : 0 < p₀ := lt_trans zero_lt_one hp₀
      have hden_pos : 0 < p₀ - 1 := by
        linarith
      have hratio_nonneg : 0 ≤ p₀ / (p₀ - 1) := by
        exact div_nonneg hp₀_pos.le hden_pos.le
      exact Real.rpow_nonneg hratio_nonneg _
  have hscale_nonneg : 0 ≤ (2 : ℝ) ^ (d : ℝ) := by
    exact Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _
  have hrhs_le :
      C_Moser d * A.1.Λ ^ ((d : ℝ) / 2) *
          (p₀ / (p₀ - 1)) ^ (d : ℝ) *
          (((1 / 2 : ℝ) ^ Module.finrank ℝ E)⁻¹ *
            ∫ z in Metric.ball x (1 / 2 : ℝ), |max (u z) 0| ^ p₀ ∂volume) ≤
        (localMoserPrefactor (d := d) p₀ * moserHolderNorm A u p₀) ^ p₀ := by
    rw [halfBallVolumeFactor_eq, localMoserBoundPow_eq (d := d) (A := A) (u := u) hp₀]
    have hint_le :
        (2 : ℝ) ^ (d : ℝ) *
            ∫ z in Metric.ball x (1 / 2 : ℝ), |max (u z) 0| ^ p₀ ∂volume ≤
          (2 : ℝ) ^ (d : ℝ) *
            ∫ z in Metric.ball (0 : E) 1, |u z| ^ p₀ ∂volume := by
      exact mul_le_mul_of_nonneg_left (le_trans hhalf_pos_le_abs hhalf_abs_le) hscale_nonneg
    exact
      by
        simpa [mul_assoc, mul_left_comm, mul_comm] using
          (mul_le_mul_of_nonneg_left hint_le hcoeff_nonneg)
  filter_upwards [hlinfty] with z hz
  have hz_nonneg : 0 ≤ max (u z) 0 := le_max_right _ _
  have hp₀_pos : 0 < p₀ := lt_trans zero_lt_one hp₀
  have hpref_nonneg : 0 ≤ localMoserPrefactor (d := d) p₀ := by
    unfold localMoserPrefactor
    refine Real.rpow_nonneg ?_ _
    refine mul_nonneg ?_ ?_
    · exact le_trans (by norm_num : (0 : ℝ) ≤ 1) (one_le_C_Moser (d := d))
    · exact Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _
  have hbound_nonneg :
      0 ≤ localMoserPrefactor (d := d) p₀ * moserHolderNorm A u p₀ := by
    exact mul_nonneg hpref_nonneg (moserHolderNorm_nonneg (d := d) A hp₀)
  have hpow_le :
      (max (u z) 0) ^ p₀ ≤
        (localMoserPrefactor (d := d) p₀ * moserHolderNorm A u p₀) ^ p₀ := by
    simpa [abs_of_nonneg hz_nonneg] using le_trans hz hrhs_le
  exact (Real.rpow_le_rpow_iff hz_nonneg hbound_nonneg hp₀_pos).1 hpow_le
end DeGiorgi
