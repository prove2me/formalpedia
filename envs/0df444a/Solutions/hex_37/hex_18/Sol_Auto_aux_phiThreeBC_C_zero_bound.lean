-- Prove2me | solution 1 for Auto.aux_phiThreeBC.C_zero_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:11:32.806994+00:00
-- url     : https://prove2.me/submissions/f00cf5e4-1791-4d2d-9a40-63c17347580b

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_7e.hex_09.Thm_Auto_aux_phiThreeBC_C_eq

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
open Auto.aux_phiThreeBC
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal
namespace Auto.aux_phiThreeBC
theorem _root_.solution (b : windowBasedBumpFunctions) (x : ℝ) :
    ‖iteratedDeriv 0 (C b) x‖ ≤ 1 := by
  have hwin : cnWindow C_uniPair N_uniPair b.phi0 := b.universalPair.1
  rw [iteratedDeriv_zero, C_eq]
  change ‖F b x - F b (2*x)‖ ≤ 1
  change ‖FourierTransform.fourier (fun x : ℝ => (b.phi0 x : ℂ)) x -
      FourierTransform.fourier (fun x : ℝ => (b.phi0 x : ℂ)) (2*x)‖ ≤ 1
  rcases hwin.2.1 x with ⟨r, hr, hF⟩
  rcases hwin.2.1 (2*x) with ⟨s, hs, hFs⟩
  rw [hF, hFs]
  have : ‖(r - s : ℝ)‖ ≤ 1 := by
    rw [Real.norm_eq_abs]
    exact abs_sub_le_iff.mpr ⟨by linarith [hr.2, hs.1], by linarith [hs.2, hr.1]⟩
  have hcast : (r : ℂ) - (s : ℂ) = ((r - s : ℝ) : ℂ) := by push_cast; ring
  rw [hcast, Complex.norm_real]
  exact this
end Auto.aux_phiThreeBC
