-- Prove2me | solution 1 for Auto.aux_compareBracketsReal_base
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:19:06.632145+00:00
-- url     : https://prove2.me/submissions/dea8f8f4-34d3-4e01-b120-8b1447620797

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (N : ℝ) {lam mu x y : ℝ}
    (hN : 0 < N) (hlam : 0 < lam) (hmu : 0 < mu) (hlammu : lam ≤ mu)
    (hxy : lam * |y| ≤ mu * |x|) :
    Real.rpow mu (-N) * Real.rpow (1 + |x|) (-N) ≤
      Real.rpow lam (-N) * Real.rpow (1 + |y|) (-N) := by
  have hden : lam * (1 + |y|) ≤ mu * (1 + |x|) := by
    calc
      lam * (1 + |y|) = lam + lam * |y| := by ring
      _ ≤ mu + mu * |x| := add_le_add hlammu hxy
      _ = mu * (1 + |x|) := by ring
  have hleft : 0 < lam * (1 + |y|) := mul_pos hlam (by positivity)
  have hpow : Real.rpow (mu * (1 + |x|)) (-N) ≤
      Real.rpow (lam * (1 + |y|)) (-N) :=
    Real.rpow_le_rpow_of_nonpos hleft hden (by linarith)
  change (mu * (1 + |x|)) ^ (-N) ≤ (lam * (1 + |y|)) ^ (-N) at hpow
  rw [Real.mul_rpow hmu.le (by positivity),
    Real.mul_rpow hlam.le (by positivity)] at hpow
  exact hpow
end Auto
