-- Prove2me | solution 1 for Auto.aux_derivativeDiagonalSquareRoot_convolution_flip
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:23:18.109151+00:00
-- url     : https://prove2.me/submissions/f289aa0c-6d84-4f43-b3af-96a1366dbb1b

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
theorem _root_.solution (s r x : ℝ) :
    (∫ y : ℝ, gaussianRescale s (x - y) * aux_diagonalSquareRoot_rhoScale r y) =
      ∫ y : ℝ, gaussianRescale s y * aux_diagonalSquareRoot_rhoScale r (x - y) := by
  rw [← integral_sub_left_eq_self
    (fun y : ℝ => gaussianRescale s y * aux_diagonalSquareRoot_rhoScale r (x - y)) volume x]
  apply integral_congr_ae
  filter_upwards [] with y
  ring_nf
end Auto
