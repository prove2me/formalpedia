-- Prove2me | solution 1 for DirichletTransform.TwoVariable.regEqualRContinued_firstQuadratic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:55:12.493455+00:00
-- url     : https://prove2.me/submissions/b142e3c8-ab06-464d-b0f3-dfed94bfa05e

module
public import Definitions.hex_cf.hex_7a.Def_Carlson_TwoVariable_QuadraticContinuation
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Definitions.hex_53.hex_1c.Def_Carlson_TwoVariable_EqualParameter
public import Theorems.hex_5b.hex_50.Thm_DirichletTransform_TwoVariable_IsRegEqualRContinuation_unique
public import Theorems.hex_04.hex_a0.Thm_DirichletTransform_TwoVariable_isRegEqualRContinuation_firstQuadratic
public import Theorems.hex_a0.hex_33.Thm_DirichletTransform_TwoVariable_isRegEqualRContinuation_regEqualRContinued

set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable
namespace DirichletTransform.TwoVariable
theorem _root_.solution (t β x y : ℂ) (hz : FirstQuadraticDomain x y) :
    regEqualRContinued (2 * t) x y hz.1 β = regCarlsonRContinued t
      (pair (arithmeticMeanSq x y) (geometricMeanSq x y)) hz.2
      (pair (β + t) (1 / 2 - t)) :=
  congrFun ((isRegEqualRContinuation_regEqualRContinued (2 * t) x y hz.1).unique
    (isRegEqualRContinuation_firstQuadratic t x y hz)) β
end DirichletTransform.TwoVariable
