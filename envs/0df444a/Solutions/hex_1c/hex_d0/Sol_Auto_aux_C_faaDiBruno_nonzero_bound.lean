-- Prove2me | solution 1 for Auto.aux_C_faaDiBruno_nonzero_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:22:27.920673+00:00
-- url     : https://prove2.me/submissions/2ef8ba07-2900-4d15-b068-1ff52b0af169

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_8a.hex_38.Thm_Auto_aux_C_faaDiBruno_sum_bound

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (N : ℕ) (hN : N ≠ 0) :
    C_faaDiBruno N ≤ (2 : ℝ) ^ (10 * (N + 1) ^ 3) := by
  rw [C_faaDiBruno, if_neg hN]
  calc
    (2 : ℝ) ^ (N + 1) *
        ∑ c : OrderedFinpartition N,
          C_derivativeEstimateForG c.length *
            ∏ j, C_gaussianBumpDecay (c.partSize j) (N + 2) ≤
      (2 : ℝ) ^ (N + 1) *
        (2 : ℝ) ^ (2 * N ^ 3 + 16 * N ^ 2 + 12 * N + 2) := by
          gcongr
          exact aux_C_faaDiBruno_sum_bound N
    _ = (2 : ℝ) ^ (2 * N ^ 3 + 16 * N ^ 2 + 13 * N + 3) := by
      rw [← pow_add]
      congr 1
      ring
    _ ≤ (2 : ℝ) ^ (10 * (N + 1) ^ 3) := by
      apply pow_le_pow_right₀ (by norm_num)
      nlinarith
end Auto
