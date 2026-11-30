-- Prove2me | solution 1 for Auto.aux_phiThreeBC.F_contDiff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:29:30.319377+00:00
-- url     : https://prove2.me/submissions/94763d74-4d0b-41bd-b135-459251d4db21

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition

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
theorem _root_.solution (b : windowBasedBumpFunctions) : ContDiff ℝ 3 (F b) := by
  let phiC : SchwartzMap ℝ ℂ :=
    b.phi0.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM
  have hs : ContDiff ℝ 3 (FourierTransform.fourier phiC : ℝ → ℂ) :=
    (FourierTransform.fourier phiC).smooth 3
  have hphiC : (phiC : ℝ → ℂ) = fun x : ℝ => (b.phi0 x : ℂ) := by
    funext x
    simp [phiC, SchwartzMap.postcompCLM_apply]
  rw [SchwartzMap.fourier_coe, hphiC] at hs
  exact hs
end Auto.aux_phiThreeBC
