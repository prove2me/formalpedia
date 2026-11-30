-- Prove2me | solution 1 for Auto.aux_fourierReal_nMultiplierRho_vertical
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:59:37.044237+00:00
-- url     : https://prove2.me/submissions/1e5f88b9-3db3-4247-8969-b32fe21c1c4d

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_ae.hex_f7.Thm_Auto_nMultiplierFourScaleExponent_memIco
public import Theorems.hex_bc.hex_2c.Thm_Auto_aux_fourierReal_re_fourScaleGaussianRho

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ}
    (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1) (ι : MultiplierIndex γ)
    (i : Fin γ.k) (j : ℤ) (hzero : ι.1.1 = 0) (u : ℝ) :
    aux_fourierReal (nMultiplierRho γ hkn ι i j) u =
      fourScaleGaussianRhoFrequency
        (FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ)))
        (γ.scales i 1 (j + ι.1.2 - 1)) (γ.scales i 1 (j + ι.1.2))
        (γ.scales i 1 (j + ι.1.2 - 1)) (γ.scales i 1 (j + ι.1.2))
        (nMultiplierFourScaleExponent γ) u := by
  let r : ℤ := j + ι.1.2
  let a : ℤ → ℝ := γ.scales i 1
  have hmuMinus : 0 < a (r - 1) := (γ.scales_spaced i 1 (r - 1)).1
  have hmuPlus : 0 < a r := (γ.scales_spaced i 1 r).1
  have hscales : 2 * a (r - 1) ≤ 2 * a (r - 1) ∧
      2 * a (r - 1) ≤ a r ∧ a r ≤ a r := by
    refine ⟨le_rfl, ?_, le_rfl⟩
    dsimp [a]
    convert (γ.scales_spaced i 1 (r - 1)).2 using 1; ring_nf
  have hraw := aux_fourierReal_re_fourScaleGaussianRho
    hmuMinus hmuPlus hmuMinus hmuPlus hscales
    (nMultiplierFourScaleExponent_memIco γ) u
  have hrepr : nMultiplierRhoComplex γ hkn ι i j =
      fourScaleGaussianRho
        (FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ)))
        (γ.scales i 1 (j + ι.1.2 - 1)) (γ.scales i 1 (j + ι.1.2))
        (γ.scales i 1 (j + ι.1.2 - 1)) (γ.scales i 1 (j + ι.1.2))
        (nMultiplierFourScaleExponent γ) := by
    simp [nMultiplierRhoComplex, hzero]
  change aux_fourierReal (fun x => (nMultiplierRhoComplex γ hkn ι i j x).re) u = _
  rw [hrepr]
  simpa [r, a] using hraw
end Auto
