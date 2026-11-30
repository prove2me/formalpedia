-- Prove2me | solution 1 for Auto.aux_derivativeDiagonalSquareRoot_inv_mul_scaledBracketBump_two_le_bracket
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:25:05.821949+00:00
-- url     : https://prove2.me/submissions/6faa2fb7-dabc-47bb-8fea-3fcc1a190bea

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_8c.hex_f2.Thm_Auto_aux_derivativeDiagonalSquareRoot_inv_mul_scaledBracketBump_two

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution {t x : ℝ}
    (ht : 1 ≤ t) :
    t⁻¹ * scaledBracketBump 2 t x ≤ bracketBump x ^ 2 := by
  have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  rw [aux_derivativeDiagonalSquareRoot_inv_mul_scaledBracketBump_two htpos, bracketBump]
  have hleft : 0 < 1 + |x| := by positivity
  have hright : 0 < t + |x| := by positivity
  apply pow_le_pow_left₀ (inv_nonneg.mpr hright.le)
    (inv_le_inv₀ hright hleft |>.mpr ?_) 2
  linarith [abs_nonneg x]
end Auto
