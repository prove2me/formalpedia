-- Prove2me | solution 1 for Auto.aux_gaussianBumpDecomposition_lambdaPlus_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:37:45.152496+00:00
-- url     : https://prove2.me/submissions/ee74b2cf-fe8c-4b08-8972-06da145ce726

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_f5.hex_5f.Thm_Auto_aux_gaussianBumpDecomposition_lambdaMinus_pos

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution {muMinus lambdaMinus lambdaPlus : ℝ}
    (hmuMinus : 0 < muMinus)
    (hscales : 2 * muMinus ≤ 2 * lambdaMinus ∧ 2 * lambdaMinus ≤ lambdaPlus) :
    0 < lambdaPlus := by
  have hminus := aux_gaussianBumpDecomposition_lambdaMinus_pos hmuMinus hscales.1
  linarith
end Auto
