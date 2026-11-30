-- Prove2me | solution 1 for Auto.aux_intervalDifferenceQuotient_le_of_lipschitz
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:16:48.413217+00:00
-- url     : https://prove2.me/submissions/dd018b25-1ddc-4ec9-8568-3c054baebc04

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
theorem _root_.solution (f : ℝ → ℝ) (L r x : ℝ)
    (hr : 0 < r) (hLip : ∀ a b : ℝ, |f a - f b| ≤ L * |a - b|) :
    |(f (x + r) - f (x - r)) / (2 * r)| ≤ L := by
  have hden : 0 < 2 * r := by positivity
  rw [abs_div, abs_of_pos hden]
  have h := hLip (x + r) (x - r)
  have habs : |(x + r) - (x - r)| = 2 * r := by
    convert abs_of_pos hden using 1; ring_nf
  rw [habs] at h
  calc
    |f (x + r) - f (x - r)| / (2 * r) ≤ (L * (2 * r)) / (2 * r) :=
      div_le_div_of_nonneg_right h hden.le
    _ = L := by field_simp
end Auto
