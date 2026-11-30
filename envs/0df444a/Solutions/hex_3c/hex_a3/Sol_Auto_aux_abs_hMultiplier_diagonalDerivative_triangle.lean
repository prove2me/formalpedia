-- Prove2me | solution 1 for Auto.aux_abs_hMultiplier_diagonalDerivative_triangle
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:09:38.008902+00:00
-- url     : https://prove2.me/submissions/c41bdf27-78e9-44d5-a12e-54e8d015bfc8

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_81.hex_6e.Thm_Auto_aux_hMultiplier_diagonalDerivative_decomposition

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution
    {n : ℕ} (γ : GeometricParameters n) (i : Fin γ.k) (j : ℤ) (v : RealPlane)
    (hs₀ : DifferentiableAt ℝ (sMultiplier γ i j) v.1)
    (hs₁ : DifferentiableAt ℝ (sMultiplier γ i j) v.2)
    (htensor : DifferentiableAt ℝ (fun t : ℝ =>
      sMultiplier γ i j (v.1 + t) * sMultiplier γ i j (v.2 + t)) 0)
    (hprev : DifferentiableAt ℝ (fun t : ℝ =>
      gammaGaussian γ i (j - 1) (v.1 + t, v.2 + t)) 0)
    (hcurr : DifferentiableAt ℝ (fun t : ℝ =>
      gammaGaussian γ i j (v.1 + t, v.2 + t)) 0) :
    |aux_diagonalDerivative (hMultiplier γ i j) v| ≤
      |deriv (sMultiplier γ i j) v.1 * sMultiplier γ i j v.2 +
        sMultiplier γ i j v.1 * deriv (sMultiplier γ i j) v.2| +
      |aux_diagonalDerivative (gammaGaussian γ i (j - 1)) v| +
        |aux_diagonalDerivative (gammaGaussian γ i j) v| := by
  rw [aux_hMultiplier_diagonalDerivative_decomposition γ i j v hs₀ hs₁ htensor hprev hcurr]
  calc
    |(deriv (sMultiplier γ i j) v.1 * sMultiplier γ i j v.2 +
        sMultiplier γ i j v.1 * deriv (sMultiplier γ i j) v.2) -
        (aux_diagonalDerivative (gammaGaussian γ i (j - 1)) v -
          aux_diagonalDerivative (gammaGaussian γ i j) v)| ≤
        |deriv (sMultiplier γ i j) v.1 * sMultiplier γ i j v.2 +
          sMultiplier γ i j v.1 * deriv (sMultiplier γ i j) v.2| +
          |aux_diagonalDerivative (gammaGaussian γ i (j - 1)) v -
          aux_diagonalDerivative (gammaGaussian γ i j) v| := by
      calc
        |(deriv (sMultiplier γ i j) v.1 * sMultiplier γ i j v.2 +
            sMultiplier γ i j v.1 * deriv (sMultiplier γ i j) v.2) -
            (aux_diagonalDerivative (gammaGaussian γ i (j - 1)) v -
              aux_diagonalDerivative (gammaGaussian γ i j) v)| ≤
            |deriv (sMultiplier γ i j) v.1 * sMultiplier γ i j v.2 +
              sMultiplier γ i j v.1 * deriv (sMultiplier γ i j) v.2| +
              |0 - (aux_diagonalDerivative (gammaGaussian γ i (j - 1)) v -
                aux_diagonalDerivative (gammaGaussian γ i j) v)| :=
          by simpa using (abs_sub_le
            (deriv (sMultiplier γ i j) v.1 * sMultiplier γ i j v.2 +
              sMultiplier γ i j v.1 * deriv (sMultiplier γ i j) v.2)
            0
            (aux_diagonalDerivative (gammaGaussian γ i (j - 1)) v -
              aux_diagonalDerivative (gammaGaussian γ i j) v))
        _ = _ := by
          congr 1
          rw [← abs_neg]
          congr 1
          ring
    _ ≤ |deriv (sMultiplier γ i j) v.1 * sMultiplier γ i j v.2 +
          sMultiplier γ i j v.1 * deriv (sMultiplier γ i j) v.2| +
        (|aux_diagonalDerivative (gammaGaussian γ i (j - 1)) v| +
          |aux_diagonalDerivative (gammaGaussian γ i j) v|) := by
      apply add_le_add_right
      simpa using (abs_sub_le
        (aux_diagonalDerivative (gammaGaussian γ i (j - 1)) v) 0
        (aux_diagonalDerivative (gammaGaussian γ i j) v))
    _ = _ := by ring
end Auto
