-- Prove2me | solution 1 for Auto.aux_triangular_le_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:05:11.75533+00:00
-- url     : https://prove2.me/submissions/02d512db-8e90-4037-b15f-66a8002b8994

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
theorem _root_.solution (r : ℕ) : r * (r + 1) / 2 ≤ r ^ 2 := by
  by_cases hr : r = 0
  · simp [hr]
  · have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr
    have hstep : r + 1 ≤ 2 * r := by omega
    have hprod : r * (r + 1) ≤ r * (2 * r) := Nat.mul_le_mul_left r hstep
    calc
      r * (r + 1) / 2 ≤ (r * (2 * r)) / 2 := Nat.div_le_div_right hprod
      _ = r ^ 2 := by
        rw [show r * (2 * r) = r ^ 2 * 2 by ring, Nat.mul_div_cancel _ (by omega)]
end Auto
