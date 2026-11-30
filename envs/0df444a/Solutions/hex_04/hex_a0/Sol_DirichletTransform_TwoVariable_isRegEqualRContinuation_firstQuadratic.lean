-- Prove2me | solution 1 for DirichletTransform.TwoVariable.isRegEqualRContinuation_firstQuadratic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:49:46.239304+00:00
-- url     : https://prove2.me/submissions/ba4107d8-e9bf-4930-93e2-4ea1d00123c4

module
public import Definitions.hex_cf.hex_7a.Def_Carlson_TwoVariable_QuadraticContinuation
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Definitions.hex_53.hex_1c.Def_Carlson_TwoVariable_EqualParameter
public import Theorems.hex_c0.hex_fd.Thm_DirichletTransform_TwoVariable_regRContinued_firstQuadratic


set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable
namespace DirichletTransform.TwoVariable
theorem _root_.solution (t x y : ℂ) (hz : FirstQuadraticDomain x y) :
    IsRegEqualRContinuation (2 * t) x y (fun β => regCarlsonRContinued t
      (pair (arithmeticMeanSq x y) (geometricMeanSq x y)) hz.2
      (pair (β + t) (1 / 2 - t))) := by
  apply isRegEqualRContinuation_of_quadratic (2 * t) t x y _ hz.2 hz.1
  · intro β _
    apply analyticAt_pi_iff.mpr
    intro i; fin_cases i
    · exact analyticAt_id.add analyticAt_const
    · exact analyticAt_const
  · exact fun β => regRContinued_firstQuadratic t β x y hz
end DirichletTransform.TwoVariable
