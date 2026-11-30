-- Prove2me | solution 1 for Auto.aux_fourierPlane_lMultiplier_negative
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:43:48.443783+00:00
-- url     : https://prove2.me/submissions/acc61a3b-a9e0-4ac1-9e00-e07d4eeef969

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_4a.hex_bf.Thm_Auto_hMultiplier_memDoubleSequence
public import Theorems.hex_f4.hex_85.Thm_Auto_aux_standardBumpRescale_memW0
public import Theorems.hex_fa.hex_5c.Thm_Auto_aux_fourierPlane_diagonalConvolution
public import Theorems.hex_93.hex_6d.Thm_Auto_aux_memW0_sub
public import Theorems.hex_ba.hex_4c.Thm_Auto_aux_spacedSequence_pos


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ}
    (γ : GeometricParameters n) (ι : MultiplierIndex γ) (i : Fin γ.k) (j : ℤ)
    (hzero : ι.1.1 ≠ 0) (hnegative : ι.1.1 < 0) (ξ : RealPlane) :
    aux_fourierPlane (lMultiplier γ ι i j) ξ =
      aux_fourierPlane (hMultiplier γ i j) ξ *
        aux_fourierReal (fun p : ℝ =>
          standardBumpRescale ((2 : ℝ) ^ ι.1.1 *
            γ.scales i 1 (j - (geometricDelta γ : ℤ) - 1)) p -
          standardBumpRescale ((2 : ℝ) ^ (ι.1.1 + 1) *
            γ.scales i 1 (j - (geometricDelta γ : ℤ) - 1)) p) (ξ.1 + ξ.2) := by
  have hphi : MemW0 (fun p : ℝ =>
      standardBumpRescale ((2 : ℝ) ^ ι.1.1 *
        γ.scales i 1 (j - (geometricDelta γ : ℤ) - 1)) p -
      standardBumpRescale ((2 : ℝ) ^ (ι.1.1 + 1) *
        γ.scales i 1 (j - (geometricDelta γ : ℤ) - 1)) p) :=
    Auto.aux_memW0_sub
      (aux_standardBumpRescale_memW0
        (mul_pos (zpow_pos (by norm_num) _)
          (aux_spacedSequence_pos (γ.scales_spaced i 1) _)))
      (aux_standardBumpRescale_memW0
        (mul_pos (zpow_pos (by norm_num) _)
          (aux_spacedSequence_pos (γ.scales_spaced i 1) _)))
  have hl : lMultiplier γ ι i j = fun v => ∫ p : ℝ,
      hMultiplier γ i j (v.1 - p, v.2 - p) *
        (standardBumpRescale ((2 : ℝ) ^ ι.1.1 *
          γ.scales i 1 (j - (geometricDelta γ : ℤ) - 1)) p -
        standardBumpRescale ((2 : ℝ) ^ (ι.1.1 + 1) *
          γ.scales i 1 (j - (geometricDelta γ : ℤ) - 1)) p) := by
    funext v
    unfold lMultiplier
    simp [hzero, not_lt_of_ge hnegative.le]
  rw [hl]
  exact aux_fourierPlane_diagonalConvolution (hMultiplier γ i j) _
    (hMultiplier_memDoubleSequence γ i j) hphi ξ
end Auto
