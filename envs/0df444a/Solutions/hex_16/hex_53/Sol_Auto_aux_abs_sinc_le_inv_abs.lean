-- Prove2me | solution 1 for Auto.aux_abs_sinc_le_inv_abs
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:17:34.338489+00:00
-- url     : https://prove2.me/submissions/1ecfe96a-86b6-490e-9cd7-6172039c9aa1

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
theorem _root_.solution {t : ℝ} (ht : t ≠ 0) :
    |Real.sinc t| ≤ |t|⁻¹ := by
  rw [Real.sinc_of_ne_zero ht, abs_div]
  calc
    |Real.sin t| / |t| ≤ 1 / |t| :=
      div_le_div_of_nonneg_right (Real.abs_sin_le_one t) (abs_pos.mpr ht).le
    _ = |t|⁻¹ := by rw [one_div]
end Auto
