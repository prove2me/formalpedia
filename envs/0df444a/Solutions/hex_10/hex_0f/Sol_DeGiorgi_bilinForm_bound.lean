-- Prove2me | solution 1 for DeGiorgi.bilinForm_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:51:41.66998+00:00
-- url     : https://prove2.me/submissions/40c8b1b1-6bd1-4030-97d0-a2a3d872b49c

import Definitions.hex_5e.hex_1c.Def_DeGiorgi_SobolevSpace
import Definitions.hex_14.hex_4f.Def_DeGiorgi_Poincare
import Definitions.hex_40.hex_94.Def_DeGiorgi_EllipticCoefficients
import Definitions.hex_18.hex_7b.Def_DeGiorgi_WeakFormulation_BilinearForm
import Theorems.hex_3c.hex_fa.Thm_DeGiorgi_integrable_bilinFormIntegrandOfCoeff
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_25.hex_8b.Thm_DeGiorgi_EllipticCoeff_mixed_bound
import Theorems.hex_5b.hex_79.Thm_DeGiorgi_MemW1pWitness_weakGrad_memLp
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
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
open scoped InnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution
    {Ω : Set E} {u v : E → ℝ}
    (A : EllipticCoeff d Ω)
    (hu : MemW1pWitness 2 u Ω) (hv : MemW1pWitness 2 v Ω) :
    |bilinFormOfCoeff A hu hv| ≤
      A.Λ * (∫ x, ‖hu.weakGrad x‖ ^ (2 : ℝ) ∂(volume.restrict Ω)) ^ (1 / (2 : ℝ)) *
        (∫ x, ‖hv.weakGrad x‖ ^ (2 : ℝ) ∂(volume.restrict Ω)) ^ (1 / (2 : ℝ)) := by
  let μ : Measure E := volume.restrict Ω
  have hint_int := integrable_bilinFormIntegrandOfCoeff A hu hv
  have hdom_int :
      Integrable (fun x => A.Λ * (‖hu.weakGrad x‖ * ‖hv.weakGrad x‖)) μ := by
    rw [← memLp_one_iff_integrable]
    have hprod_memLp :
        MemLp (fun x => ‖hu.weakGrad x‖ * ‖hv.weakGrad x‖) 1 μ := by
      simpa [Pi.mul_def, mul_comm] using (hv.weakGrad_memLp.norm.mul hu.weakGrad_memLp.norm)
    exact hprod_memLp.const_mul A.Λ
  have hpointwise :
      ∀ᵐ x ∂μ, ‖bilinFormIntegrandOfCoeff A hu hv x‖ ≤
        A.Λ * (‖hu.weakGrad x‖ * ‖hv.weakGrad x‖) := by
    filter_upwards [A.mixed_bound] with x hx
    simpa [bilinFormIntegrandOfCoeff, real_inner_comm, mul_assoc, mul_comm, mul_left_comm] using
      hx (hu.weakGrad x) (hv.weakGrad x)
  have hnorm_le :
      ∫ x, ‖bilinFormIntegrandOfCoeff A hu hv x‖ ∂μ ≤
        ∫ x, A.Λ * (‖hu.weakGrad x‖ * ‖hv.weakGrad x‖) ∂μ := by
    exact integral_mono_ae hint_int.norm hdom_int hpointwise
  have hholder :
      ∫ x, ‖hu.weakGrad x‖ * ‖hv.weakGrad x‖ ∂μ ≤
        (∫ x, ‖hu.weakGrad x‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) *
          (∫ x, ‖hv.weakGrad x‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := by
    have hhu_memLp : MemLp hu.weakGrad (ENNReal.ofReal (2 : ℝ)) μ := by
      simpa using hu.weakGrad_memLp
    have hhv_memLp : MemLp hv.weakGrad (ENNReal.ofReal (2 : ℝ)) μ := by
      simpa using hv.weakGrad_memLp
    exact
      integral_mul_norm_le_Lp_mul_Lq (μ := μ) (f := hu.weakGrad) (g := hv.weakGrad)
        Real.HolderConjugate.two_two hhu_memLp hhv_memLp
  simpa [μ, mul_assoc] using
    (calc
      |bilinFormOfCoeff A hu hv| = ‖∫ x, bilinFormIntegrandOfCoeff A hu hv x ∂μ‖ := by
        simp [bilinFormOfCoeff, μ]
      _ ≤ ∫ x, ‖bilinFormIntegrandOfCoeff A hu hv x‖ ∂μ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ x, A.Λ * (‖hu.weakGrad x‖ * ‖hv.weakGrad x‖) ∂μ := hnorm_le
      _ = A.Λ * ∫ x, ‖hu.weakGrad x‖ * ‖hv.weakGrad x‖ ∂μ := by
        rw [integral_const_mul]
      _ ≤ A.Λ *
          ((∫ x, ‖hu.weakGrad x‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) *
            (∫ x, ‖hv.weakGrad x‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))) := by
        exact mul_le_mul_of_nonneg_left hholder A.Λ_nonneg
      _ = A.Λ * (∫ x, ‖hu.weakGrad x‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) *
          (∫ x, ‖hv.weakGrad x‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := by
        ring)
end DeGiorgi
