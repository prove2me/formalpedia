-- Prove2me | solution 1 for Auto.aux_caseOne_zero_coefficients_absorb
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:11:14.896882+00:00
-- url     : https://prove2.me/submissions/e31671e9-1a94-433a-a3ce-77491bf392ed

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution (S X Y : ℝ) (hS : 0 ≤ S)
    (hX : X ≤ C_twoBumpEstimate (3 / 2) (3 / 2) * S)
    (hY : Y ≤ 16 * C_bumpTriangle (-(1 / 2 : ℝ)) (1 / 2) (3 / 2) (3 / 2) *
      C_twoBumpEstimate (3 / 2) (3 / 2) * S) :
    X + Y ≤ 8 *
      max (C_twoBumpEstimate (3 / 2) (3 / 2) + 4)
        (4 * C_bumpTriangle (-(1 / 2 : ℝ)) (1 / 2) (3 / 2) (3 / 2) *
          C_twoBumpEstimate (3 / 2) (3 / 2)) * S := by
  let Ctwo : ℝ := C_twoBumpEstimate (3 / 2) (3 / 2)
  let Ctri : ℝ := C_bumpTriangle (-(1 / 2 : ℝ)) (1 / 2) (3 / 2) (3 / 2)
  let K : ℝ := max (Ctwo + 4) (4 * Ctri * Ctwo)
  have htwo : 0 ≤ Ctwo := by
    dsimp [Ctwo, C_twoBumpEstimate]
    norm_num
    positivity
  have htri : 0 ≤ Ctri := by
    dsimp [Ctri]
    have htilde : 0 ≤ C_bumpTriangleTilde (-(1 / 2 : ℝ)) (1 / 2) := by
      unfold C_bumpTriangleTilde
      positivity
    unfold C_bumpTriangle
    exact (Real.rpow_nonneg htilde _).trans (le_max_left _ _)
  have hK : 0 ≤ K := by
    dsimp [K]
    exact le_trans (by positivity : 0 ≤ Ctwo + 4) (le_max_left _ _)
  have hCtwo : Ctwo ≤ K := by
    calc
      Ctwo ≤ Ctwo + 4 := by linarith
      _ ≤ K := le_max_left _ _
  have hCtri : 4 * Ctri * Ctwo ≤ K := le_max_right _ _
  have hYcoef : 16 * Ctri * Ctwo ≤ 4 * K := by
    calc
      16 * Ctri * Ctwo = 4 * (4 * Ctri * Ctwo) := by ring
      _ ≤ 4 * K := mul_le_mul_of_nonneg_left hCtri (by norm_num)
  have hX' : X ≤ K * S := by
    calc
      X ≤ Ctwo * S := by simpa [Ctwo] using hX
      _ ≤ K * S := mul_le_mul_of_nonneg_right hCtwo hS
  have hY' : Y ≤ (4 * K) * S := by
    calc
      Y ≤ 16 * Ctri * Ctwo * S := by simpa [Ctri, Ctwo] using hY
      _ ≤ (4 * K) * S := mul_le_mul_of_nonneg_right hYcoef hS
  have hsum : X + Y ≤ 5 * K * S := by
    calc
      X + Y ≤ K * S + (4 * K) * S := add_le_add hX' hY'
      _ = 5 * K * S := by ring
  have hfive : 5 * K * S ≤ 8 * K * S := by
    have hKS : 0 ≤ K * S := mul_nonneg hK hS
    nlinarith
  exact hsum.trans (by simpa [Ctwo, Ctri, K] using hfive)
end Auto
