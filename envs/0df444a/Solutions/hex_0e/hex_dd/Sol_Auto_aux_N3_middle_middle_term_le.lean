-- Prove2me | solution 1 for Auto.aux_N3_middle_middle_term_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:15:54.998034+00:00
-- url     : https://prove2.me/submissions/733550b4-97c2-4b24-8563-eb806f1444c6

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_52.hex_88.Thm_Auto_aux_C_derivativeEstimateForG_nonneg
public import Theorems.hex_57.hex_65.Thm_Auto_aux_C_gaussianBumpDecay_three_five_le
public import Theorems.hex_06.hex_93.Thm_Auto_aux_N3_middle_middle_prod
public import Theorems.hex_79.hex_a4.Thm_Auto_aux_C_derivativeEstimateForG_one_le_nine

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution :
    C_derivativeEstimateForG
        (((OrderedFinpartition.atomic 1).extendMiddle aux_faaAtomicOneIndex).extendMiddle
          aux_faaAtomicOneMiddleIndex).length *
        (∏ j, C_gaussianBumpDecay
          (((((OrderedFinpartition.atomic 1).extendMiddle aux_faaAtomicOneIndex).extendMiddle
            aux_faaAtomicOneMiddleIndex).partSize j)) 5) ≤
      51217920 := by
  calc
    C_derivativeEstimateForG
        (((OrderedFinpartition.atomic 1).extendMiddle aux_faaAtomicOneIndex).extendMiddle
          aux_faaAtomicOneMiddleIndex).length *
        (∏ j, C_gaussianBumpDecay
          (((((OrderedFinpartition.atomic 1).extendMiddle aux_faaAtomicOneIndex).extendMiddle
            aux_faaAtomicOneMiddleIndex).partSize j)) 5) =
        C_derivativeEstimateForG
          (((OrderedFinpartition.atomic 1).extendMiddle aux_faaAtomicOneIndex).extendMiddle
            aux_faaAtomicOneMiddleIndex).length * C_gaussianBumpDecay 3 5 := by
      rw [aux_N3_middle_middle_prod]
    _ ≤ C_derivativeEstimateForG
          (((OrderedFinpartition.atomic 1).extendMiddle aux_faaAtomicOneIndex).extendMiddle
            aux_faaAtomicOneMiddleIndex).length * 5690880 :=
      mul_le_mul_of_nonneg_left aux_C_gaussianBumpDecay_three_five_le
        (aux_C_derivativeEstimateForG_nonneg _)
    _ = C_derivativeEstimateForG 1 * 5690880 := by
      simp [OrderedFinpartition.extendMiddle_length, OrderedFinpartition.atomic_length]
    _ ≤ 9 * 5690880 :=
      mul_le_mul_of_nonneg_right aux_C_derivativeEstimateForG_one_le_nine (by norm_num)
    _ = 51217920 := by norm_num
end Auto
