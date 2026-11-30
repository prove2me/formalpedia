-- Prove2me | solution 1 for Auto.aux_C_derivativeEstimateForG_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:08:02.896132+00:00
-- url     : https://prove2.me/submissions/face4692-6864-4f1b-8135-a49ea4b224f1

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_0e.hex_8d.Thm_Auto_aux_derivativeEstimateForG_base_ge_third
public import Theorems.hex_d1.hex_8a.Thm_Auto_aux_third_rpow_neg_eq_three_pow

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (q : ℕ) :
    C_derivativeEstimateForG q ≤ (q.factorial : ℝ) * (3 : ℝ) ^ (q + 1) := by
  unfold C_derivativeEstimateForG
  have hpow : Real.rpow (1 - Real.exp (-3 * Real.pi / 16)) (-((q + 1 : ℕ) : ℝ)) ≤
      Real.rpow (1 / 3 : ℝ) (-((q + 1 : ℕ) : ℝ)) := by
    apply Real.rpow_le_rpow_of_nonpos (by norm_num)
      aux_derivativeEstimateForG_base_ge_third
    push_cast
    linarith
  calc
    (q.factorial : ℝ) * Real.rpow (1 - Real.exp (-3 * Real.pi / 16))
        (-((q + 1 : ℕ) : ℝ)) ≤
      (q.factorial : ℝ) * Real.rpow (1 / 3 : ℝ) (-((q + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = (q.factorial : ℝ) * (3 : ℝ) ^ (q + 1) := by
      rw [aux_third_rpow_neg_eq_three_pow]
end Auto
