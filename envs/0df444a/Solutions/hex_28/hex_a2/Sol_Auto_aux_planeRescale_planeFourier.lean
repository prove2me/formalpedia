-- Prove2me | solution 1 for Auto.aux_planeRescale_planeFourier
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:14:51.126622+00:00
-- url     : https://prove2.me/submissions/9f20a4c2-fc5f-4068-bb37-d43ed2ac76dd

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution (t : ℝ) (ht : 0 < t)
    (Psi : RealPlane → ℝ) (xi : EuclideanSpace ℝ (Fin 2)) :
    aux_planeFourier (aux_planeRescale t Psi) xi =
      aux_planeFourier Psi (t • xi) := by
  change FourierTransform.fourier
      (fun v : EuclideanSpace ℝ (Fin 2) =>
        (aux_planeRescale t Psi (v 0, v 1) : ℂ)) xi =
    FourierTransform.fourier
      (fun v : EuclideanSpace ℝ (Fin 2) => (Psi (v 0, v 1) : ℂ)) (t • xi)
  rw [Real.fourier_eq', Real.fourier_eq']
  let g : EuclideanSpace ℝ (Fin 2) → ℂ := fun q =>
    Complex.exp (↑(-2 * Real.pi * ⟪q, t • xi⟫) * Complex.I) •
      (Psi (q 0, q 1) : ℂ)
  calc
    (∫ v : EuclideanSpace ℝ (Fin 2),
        Complex.exp (↑(-2 * Real.pi * ⟪v, xi⟫) * Complex.I) •
          (aux_planeRescale t Psi (v 0, v 1) : ℂ)) =
        ∫ v : EuclideanSpace ℝ (Fin 2), (t⁻¹ ^ 2 : ℂ) * g (t⁻¹ • v) := by
      apply integral_congr_ae
      filter_upwards [] with v
      dsimp [aux_planeRescale, g]
      have hinner : ⟪t⁻¹ • v, t • xi⟫ = ⟪v, xi⟫ := by
        rw [inner_smul_left, inner_smul_right]
        rw [starRingEnd_apply, star_trivial]
        field_simp [ne_of_gt ht]
      rw [hinner]
      push_cast
      ring
    _ = (t⁻¹ ^ 2 : ℂ) * ∫ v : EuclideanSpace ℝ (Fin 2), g (t⁻¹ • v) := by
      rw [integral_const_mul]
    _ = (t⁻¹ ^ 2 : ℂ) *
        (t ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) •
          ∫ q : EuclideanSpace ℝ (Fin 2), g q) := by
      rw [Measure.integral_comp_inv_smul_of_nonneg (μ := volume) g ht.le]
    _ = ∫ q : EuclideanSpace ℝ (Fin 2), g q := by
      norm_num
      field_simp [ne_of_gt ht]
    _ = _ := by
      simp only [g]
end Auto
