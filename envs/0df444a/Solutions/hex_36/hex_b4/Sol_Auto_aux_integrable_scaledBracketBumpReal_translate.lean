-- Prove2me | solution 1 for Auto.aux_integrable_scaledBracketBumpReal_translate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:22:02.040264+00:00
-- url     : https://prove2.me/submissions/a361a0d2-361e-4537-92c6-5bd704d2093e

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_d8.hex_fe.Thm_Auto_aux_integrable_scaledBracketBumpReal

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (n s a : ℝ)
    (hn : 1 < n) (hs : 0 < s) :
    Integrable (fun x : ℝ => scaledBracketBumpReal n s (a - x)) := by
  exact (aux_integrable_scaledBracketBumpReal n s hn hs).comp_sub_left a
end Auto
