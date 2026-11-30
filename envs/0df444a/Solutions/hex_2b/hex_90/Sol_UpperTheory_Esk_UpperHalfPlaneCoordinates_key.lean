-- Prove2me | solution 1 for UpperTheory.Esk.UpperHalfPlaneCoordinates.key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T00:14:40.792825+00:00
-- url     : https://prove2.me/submissions/02e6a35f-34ad-4f94-82fc-e27c07e0dfac

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_e5.hex_52.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_UpperHalfPlaneCoordinatesProof
import Theorems.hex_97.hex_d1.Thm_P2M_UpperTheory_Esk_UpperHalfPlaneCoordinates_cont___06104be5de52

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal
open UpperTheory UpperTheory.Esk UpperTheory.Esk.UpperHalfPlaneCoordinates
namespace UpperTheory.Esk.UpperHalfPlaneCoordinates
theorem _root_.solution (G : ℂ → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ x, ∫⁻ y, ENNReal.ofReal (1 / |y|) * G (Ψ x y)
      = ∫⁻ z, ENNReal.ofReal (1 / z.im ^ 2) * G z := by
  have hm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (1 / |p.2|) * G (Ψ p.1 p.2)) := by
    refine Measurable.mul ?_ (hG.comp cont_Ψ.measurable)
    exact ENNReal.measurable_ofReal.comp (by fun_prop)
  rw [lintegral_lintegral_swap hm.aemeasurable]
  have hF : Measurable (fun z : ℂ => ENNReal.ofReal (1 / z.im ^ 2) * G z) := by
    refine Measurable.mul ?_ hG
    exact ENNReal.measurable_ofReal.comp (by fun_prop)
  have hR : ∫⁻ z, ENNReal.ofReal (1 / z.im ^ 2) * G z
      = ∫⁻ y : ℝ, ∫⁻ u : ℝ, ENNReal.ofReal (1 / y ^ 2) * G ((u : ℂ) + y * Complex.I) := by
    rw [← (Complex.volume_preserving_equiv_real_prod.symm).lintegral_comp_emb
      (MeasurableEquiv.measurableEmbedding _)]
    rw [Measure.volume_eq_prod, lintegral_prod_symm]
    · congr 1; funext y; congr 1; funext u
      simp only [Complex.measurableEquivRealProd]
      congr 2
      exact Complex.mk_eq_add_mul_I u y
    · exact (hF.comp (MeasurableEquiv.measurable _)).aemeasurable
  rw [hR]
  congr 1; funext y
  have hmx : Measurable (fun x : ℝ => G (Ψ x y)) :=
    hG.comp (cont_Ψ.comp (Continuous.prodMk continuous_id continuous_const)).measurable
  rw [lintegral_const_mul _ hmx]
  have hmu : Measurable (fun u : ℝ => G ((u : ℂ) + y * Complex.I)) :=
    hG.comp (by fun_prop : Continuous (fun u : ℝ => (u : ℂ) + y * Complex.I)).measurable
  rw [lintegral_const_mul _ hmu]
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · have hsc : ∫⁻ x, G (Ψ x y) = ENNReal.ofReal |y⁻¹| * ∫⁻ u : ℝ, G ((u : ℂ) + y * Complex.I) := by
      calc ∫⁻ x, G (Ψ x y) = ∫⁻ x : ℝ, G (((y * x : ℝ) : ℂ) + y * Complex.I) := by
            congr 1; funext x; congr 1; simp only [Ψ]; push_cast; ring
        _ = ∫⁻ u : ℝ, G ((u : ℂ) + y * Complex.I) ∂(Measure.map (fun x => y * x) volume) :=
            (lintegral_map hmu (measurable_const_mul y)).symm
        _ = _ := by rw [Real.map_volume_mul_left hy, lintegral_smul_measure, smul_eq_mul]
    rw [hsc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    rw [show 1 / |y| * |y⁻¹| = 1 / y ^ 2 by
      rw [abs_inv, one_div, one_div, ← mul_inv, ← pow_two, sq_abs]]
end UpperTheory.Esk.UpperHalfPlaneCoordinates
