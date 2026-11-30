-- Prove2me | solution 1 for Auto.aux_nMultiplier_caseOne_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:02:31.080129+00:00
-- url     : https://prove2.me/submissions/0dc6b292-1090-41f7-ae8c-01894cc4fd25

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_27.hex_d2.Thm_Auto_nMultiplierRho_memW0
public import Theorems.hex_8d.hex_b5.Thm_Auto_aux_hMultiplier_diagonal_convolution_cancellation

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (γ : GeometricParameters n)
    (hkn : γ.k ≤ n - 1) (ι : MultiplierIndex γ) (i : Fin γ.k) (j : ℤ)
    (w₀ w₁ : ℝ) :
    nMultiplier γ hkn ι i j (w₀ - w₁, w₀ + w₁) =
      ∫ p : ℝ, (nMultiplierRho γ hkn ι i j (w₀ + p) -
        nMultiplierRho γ hkn ι i j w₀) * hMultiplier γ i j (-w₁ - p, w₁ - p) := by
  rw [show (w₀ - w₁, w₀ + w₁) = aux_diagonalShear (-2 * w₁, w₀ + w₁) by
    ext <;> dsimp [aux_diagonalShear]; ring]
  calc
    nMultiplier γ hkn ι i j (aux_diagonalShear (-2 * w₁, w₀ + w₁)) =
      ∫ q : ℝ, hMultiplier γ i j (-2 * w₁ + q, q) *
          (nMultiplierRho γ hkn ι i j (w₀ + w₁ - q) -
            nMultiplierRho γ hkn ι i j w₀) :=
      by
        simpa [nMultiplier, aux_diagonalShear] using
          aux_hMultiplier_diagonal_convolution_cancellation
            (nMultiplierRho_memW0 γ hkn ι i j) γ i j (-2 * w₁) (w₀ + w₁) w₀
    _ = ∫ p : ℝ, (nMultiplierRho γ hkn ι i j (w₀ + p) -
        nMultiplierRho γ hkn ι i j w₀) * hMultiplier γ i j (-w₁ - p, w₁ - p) := by
      let A : ℝ → ℝ := fun q => hMultiplier γ i j (-2 * w₁ + q, q) *
        (nMultiplierRho γ hkn ι i j (w₀ + w₁ - q) - nMultiplierRho γ hkn ι i j w₀)
      calc
        (∫ q : ℝ, hMultiplier γ i j (-2 * w₁ + q, q) *
            (nMultiplierRho γ hkn ι i j (w₀ + w₁ - q) - nMultiplierRho γ hkn ι i j w₀)) =
              ∫ q : ℝ, A q := by rfl
        _ = ∫ p : ℝ, A (w₁ - p) := (integral_sub_left_eq_self A volume w₁).symm
        _ = ∫ p : ℝ, (nMultiplierRho γ hkn ι i j (w₀ + p) -
            nMultiplierRho γ hkn ι i j w₀) * hMultiplier γ i j (-w₁ - p, w₁ - p) := by
          apply integral_congr_ae
          filter_upwards [] with p
          dsimp [A]
          ring_nf
end Auto
