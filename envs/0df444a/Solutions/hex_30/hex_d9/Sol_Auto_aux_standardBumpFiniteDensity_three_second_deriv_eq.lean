-- Prove2me | solution 1 for Auto.aux_standardBumpFiniteDensity_three_second_deriv_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:08:51.612596+00:00
-- url     : https://prove2.me/submissions/f42babdc-c6a9-4ec8-aeb8-0cdd09676107

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_7a.hex_0f.Thm_Auto_aux_standardBumpFiniteDensity_three_second_hasDerivAt

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (x : ℝ) :
    deriv (deriv (aux_standardBumpFiniteDensity 3)) x =
      (deriv (aux_standardBumpFiniteDensity 2) (x + aux_standardBumpRadius 2) -
        deriv (aux_standardBumpFiniteDensity 2) (x - aux_standardBumpRadius 2)) /
        (2 * aux_standardBumpRadius 2) :=
  (aux_standardBumpFiniteDensity_three_second_hasDerivAt x).deriv
end Auto
