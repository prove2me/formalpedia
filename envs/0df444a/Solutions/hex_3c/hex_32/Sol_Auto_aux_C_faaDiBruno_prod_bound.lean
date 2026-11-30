-- Prove2me | solution 1 for Auto.aux_C_faaDiBruno_prod_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:49:34.14518+00:00
-- url     : https://prove2.me/submissions/695591ff-bd77-4da6-8757-00cba11d4701

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_6f.hex_5e.Thm_Auto_aux_C_gaussianBumpDecay_nonneg
public import Theorems.hex_c2.hex_95.Thm_Auto_aux_C_gaussianBumpDecay_le_pow

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (N : ℕ) (c : OrderedFinpartition N) :
    ∏ j, C_gaussianBumpDecay (c.partSize j) (N + 2) ≤
      (2 : ℝ) ^ (N * (2 * N ^ 2 + 14 * N + 10)) := by
  let D : ℝ := (2 : ℝ) ^ (2 * N ^ 2 + 14 * N + 10)
  have hD : 1 ≤ D := by
    dsimp [D]
    exact one_le_pow₀ (by norm_num)
  calc
    ∏ j, C_gaussianBumpDecay (c.partSize j) (N + 2) ≤ ∏ _j : Fin c.length, D := by
      refine Finset.prod_le_prod ?_ ?_
      · intro j _
        exact aux_C_gaussianBumpDecay_nonneg (c.partSize j) (N + 2)
      · intro j _
        exact aux_C_gaussianBumpDecay_le_pow N (c.partSize j) (c.partSize_le j)
    _ = D ^ c.length := by simp [D]
    _ ≤ D ^ N := pow_le_pow_right₀ hD c.length_le
    _ = (2 : ℝ) ^ (N * (2 * N ^ 2 + 14 * N + 10)) := by
      dsimp [D]
      rw [← pow_mul]
      congr 1
      ring
end Auto
