-- Prove2me | solution 2 for Auto.aux_leftBumpOneShort_norm_setIntegral_Icc_le_const
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:36:47.367021+00:00
-- url     : https://prove2.me/submissions/43e2908d-7c81-409e-b1ea-fdbd6fd7c64d

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution
    (F : ℝ → ℂ) (A : ℝ) (hA : ∀ t ∈ Icc (1 : ℝ) 2, ‖F t‖ ≤ A) :
    ‖∫ t : ℝ in Icc (1 : ℝ) 2, F t‖ ≤ A := by
  calc
    ‖∫ t : ℝ in Icc (1 : ℝ) 2, F t‖ ≤ A * volume.real (Icc (1 : ℝ) 2) :=
      norm_setIntegral_le_of_norm_le_const_ae' measure_Icc_lt_top
        (Filter.Eventually.of_forall hA)
    _ = A := by norm_num [Real.volume_Icc]
end Auto
