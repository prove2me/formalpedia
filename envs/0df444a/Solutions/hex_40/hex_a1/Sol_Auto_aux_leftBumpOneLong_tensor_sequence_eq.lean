-- Prove2me | solution 1 for Auto.aux_leftBumpOneLong_tensor_sequence_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:43:21.788434+00:00
-- url     : https://prove2.me/submissions/323424f0-f728-448e-a52a-1cf57dcdde0b

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_6b.hex_a5.Thm_Auto_aux_mainAuxOne_windowSchwartz_apply

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (psi : SchwartzMap ℝ ℝ)
    (c : ℝ) (hc : c ≠ 0) (a : ℤ → ℝ) (ha : SpacedSequence a)
    (j : ℤ) (y : RealVector 1 × RealVector 1) :
    aux_liftPlaneKernel
      (tensorSquare (aux_mainAuxOne_windowSchwartz psi (a j) (ha j).1)) y =
      c⁻¹ * aux_whitneySequence (fun v => c * tensorSquare psi v) a j y := by
  simp only [aux_liftPlaneKernel, tensorSquare, aux_whitneySequence,
    aux_planeRescale, aux_mainAuxOne_windowSchwartz_apply, aux_windowRescale]
  have hapos : a j ≠ 0 := ne_of_gt (ha j).1
  field_simp [hc, hapos]
end Auto
