-- Prove2me | solution 1 for Auto.aux_standardBumpBaseDensity_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:29:59.792158+00:00
-- url     : https://prove2.me/submissions/dcbbe692-729f-439e-9850-e09c75b6c79d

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
theorem _root_.solution :
    Integrable aux_standardBumpBaseDensity := by
  rw [aux_standardBumpBaseDensity,
    MeasureTheory.integrable_indicator_iff measurableSet_Icc]
  exact integrableOn_const (ne_of_lt measure_Icc_lt_top)
end Auto
