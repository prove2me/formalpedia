-- Prove2me | solution 1 for Auto.aux_standardBumpComplexIntervalIndicator_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:17:31.455252+00:00
-- url     : https://prove2.me/submissions/1086d9f3-954d-44f9-a313-e13837a8767e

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
theorem _root_.solution (r : ℝ) :
    Integrable (aux_standardBumpComplexIntervalIndicator r) := by
  rw [aux_standardBumpComplexIntervalIndicator,
    MeasureTheory.integrable_indicator_iff measurableSet_Icc]
  exact integrableOn_const (ne_of_lt measure_Icc_lt_top)
end Auto
