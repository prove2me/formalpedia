-- Prove2me | solution 1 for DeGiorgi.linfty_subsolution_DeGiorgi_exists_threshold
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T19:42:39.885151+00:00
-- url     : https://prove2.me/submissions/6e2e9d01-ba76-40a2-8b77-5b759a99da76

import Definitions.hex_99.hex_de.Def_DeGiorgi_DeGiorgiIteration_Recurrence
import Definitions.hex_ee.hex_c1.Def_DeGiorgi_DeGiorgiIteration_Linfty
import Theorems.hex_df.hex_4a.Thm_DeGiorgi_deGiorgi_exact_height_threshold_on_unitBall
import Theorems.hex_f5.hex_44.Thm_DeGiorgi_K_DeGiorgi_subsolution_pos
import Theorems.hex_8a.hex_2c.Thm_DeGiorgi_linfty_subsolution_DeGiorgi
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



set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution
    (hd : 2 < (d : ℝ))
    (A : EllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ}
    (hsub : IsSubsolution A u)
    (hposInt :
      IntegrableOn (fun x => |max (u x) 0| ^ 2)
        (Metric.ball (0 : E) 1) volume) :
    ∃ lamStar : ℝ,
      0 < lamStar ∧
      C_DeGiorgi_subsolution d A *
        Real.sqrt (∫ x in Metric.ball (0 : E) 1, |max (u x) 0| ^ 2 ∂volume) ≤
          lamStar ∧
      ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))),
        max (u x) 0 ≤ lamStar := by
  let I₀ : ℝ := ∫ x in Metric.ball (0 : E) 1, |max (u x) 0| ^ 2 ∂volume
  have hI₀_nonneg : 0 ≤ I₀ := by
    dsimp [I₀]
    refine integral_nonneg ?_
    intro x
    positivity
  have hbound := linfty_subsolution_DeGiorgi (d := d) hd A hsub hposInt
  by_cases hI₀_zero : I₀ = 0
  · refine ⟨1, by norm_num, ?_, ?_⟩
    · have hsmall_zero :
          C_DeGiorgi_subsolution d A * Real.sqrt I₀ = 0 := by
        simp [I₀, hI₀_zero]
      rw [hsmall_zero]
      norm_num
    · filter_upwards [hbound] with x hx
      have hsqrt_zero :
          Real.sqrt (∫ x in Metric.ball (0 : E) 1, |max (u x) 0| ^ 2 ∂volume) = 0 := by
        rw [show (∫ x in Metric.ball (0 : E) 1, |max (u x) 0| ^ 2 ∂volume) = I₀ by rfl, hI₀_zero]
        simp
      have hsmall_zero' :
          C_DeGiorgi_subsolution d A *
              Real.sqrt (∫ x in Metric.ball (0 : E) 1, |max (u x) 0| ^ 2 ∂volume) = 0 := by
        rw [hsqrt_zero]
        ring
      have hx_pair :
          u x ≤
              C_DeGiorgi_subsolution d A *
                Real.sqrt (∫ x in Metric.ball (0 : E) 1, |max (u x) 0| ^ 2 ∂volume) ∧
            0 ≤
              C_DeGiorgi_subsolution d A *
                Real.sqrt (∫ x in Metric.ball (0 : E) 1, |max (u x) 0| ^ 2 ∂volume) := by
        simpa using hx
      rw [hsmall_zero'] at hx_pair
      have hx_zero : max (u x) 0 ≤ 0 := by
        exact max_le_iff.mpr ⟨hx_pair.1, le_rfl⟩
      linarith
  · let lamStar : ℝ := C_DeGiorgi_subsolution d A * Real.sqrt I₀
    have hLamStar : 0 < lamStar := by
      have hI₀_pos : 0 < I₀ := lt_of_le_of_ne hI₀_nonneg (by simpa [eq_comm] using hI₀_zero)
      dsimp [lamStar, I₀]
      exact deGiorgi_exact_height_threshold_on_unitBall
        (d := d) (K := K_DeGiorgi_subsolution d A)
        (K_DeGiorgi_subsolution_pos (d := d) A) hI₀_pos
    refine ⟨lamStar, hLamStar, le_rfl, ?_⟩
    simpa [lamStar, I₀] using hbound
end DeGiorgi
