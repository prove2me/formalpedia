-- Prove2me | solution 1 for Auto.aux_derivativeDiagonalSquareRoot_gaussianRescale_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:23:08.138522+00:00
-- url     : https://prove2.me/submissions/b86a6d49-7406-4b30-8b40-841a2c59e900

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_a7.hex_8c.Thm_Auto_aux_gaussianRescale_memW0
public import Theorems.hex_f1.hex_13.Thm_Auto_aux_norm_le_wienerEnvelope
public import Theorems.hex_3c.hex_35.Thm_Auto_aux_wienerEnvelope_nonneg


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution {s : ℝ} (hs : 0 < s) :
    Integrable (gaussianRescale s) := by
  have hmem := aux_gaussianRescale_memW0 hs
  refine hmem.2.mono hmem.1.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  simpa only [Real.norm_eq_abs,
    abs_of_nonneg (Auto.aux_wienerEnvelope_nonneg hmem.1 zero_le_one x)] using
      Auto.aux_norm_le_wienerEnvelope hmem.1 zero_le_one x
end Auto
