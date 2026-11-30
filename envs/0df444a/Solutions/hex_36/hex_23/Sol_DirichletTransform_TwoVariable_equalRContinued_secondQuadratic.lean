-- Prove2me | solution 1 for DirichletTransform.TwoVariable.equalRContinued_secondQuadratic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:04:20.62825+00:00
-- url     : https://prove2.me/submissions/879d3201-9524-43f5-8ee6-bb2e8d294b29

module
public import Definitions.hex_cf.hex_7a.Def_Carlson_TwoVariable_QuadraticContinuation
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Definitions.hex_53.hex_1c.Def_Carlson_TwoVariable_EqualParameter
public import Theorems.hex_7f.hex_ef.Thm_DirichletTransform_TwoVariable_regEqualRContinued_secondQuadratic

set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable
namespace DirichletTransform.TwoVariable
theorem _root_.solution (t β x y : ℂ) (hz : SecondQuadraticDomain x y)
    (_hβ : IsCarlsonGammaRegular (β + 1 / 2)) :
    equalRContinued t (x ^ 2) (y ^ 2) hz.1 β = Gamma (β + 1 / 2) * regCarlsonRContinued t
      (pair (arithmeticMeanSq x y) (geometricMeanSq x y)) hz.2
      (pair (2 * β + t) (1 / 2 - β - t)) := by
  rw [equalRContinued, regEqualRContinued_secondQuadratic t β x y hz]
end DirichletTransform.TwoVariable
