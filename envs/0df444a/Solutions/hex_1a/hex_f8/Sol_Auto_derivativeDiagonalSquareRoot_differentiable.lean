-- Prove2me | solution 1 for Auto.derivativeDiagonalSquareRoot_differentiable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:06:45.283453+00:00
-- url     : https://prove2.me/submissions/488cb165-5a4b-4974-a2f8-026933d9973d

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_5d.hex_ad.Thm_Auto_aux_derivativeDiagonalSquareRoot_hasDerivAt

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution {t₀ t₁ : ℝ}
    (ht : 0 < 2 * t₀) (hscale : 2 * t₀ ≤ t₁) :
    Differentiable ℝ (diagonalSquareRoot t₀ t₁) :=
  fun x => (aux_derivativeDiagonalSquareRoot_hasDerivAt ht hscale x).differentiableAt
end Auto
