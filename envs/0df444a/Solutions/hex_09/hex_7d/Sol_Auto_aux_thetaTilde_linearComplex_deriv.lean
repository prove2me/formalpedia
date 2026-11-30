-- Prove2me | solution 1 for Auto.aux_thetaTilde_linearComplex_deriv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:18:33.366794+00:00
-- url     : https://prove2.me/submissions/5f0b1053-8422-4cde-a0f7-14b328073a34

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
namespace Auto
theorem _root_.solution (x : ℝ) :
    deriv (fun y : ℝ => 2 * Real.pi * Complex.I * (y : ℂ)) x =
      2 * Real.pi * Complex.I := by
  have hcast : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := by
    simpa using
      (hasDerivAt_const x Complex.ofRealCLM).clm_apply (hasDerivAt_id x)
  simpa using (hcast.const_mul (2 * Real.pi * Complex.I)).deriv
end Auto
