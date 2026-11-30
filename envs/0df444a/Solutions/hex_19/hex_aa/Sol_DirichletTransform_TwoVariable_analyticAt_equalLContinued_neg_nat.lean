-- Prove2me | solution 1 for DirichletTransform.TwoVariable.analyticAt_equalLContinued_neg_nat
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:05:49.210902+00:00
-- url     : https://prove2.me/submissions/cfc1740d-34fa-4dc4-a471-bc4a26f8b44e

module
public import Definitions.hex_53.hex_1c.Def_Carlson_TwoVariable_EqualParameter
public import Definitions.hex_e6.hex_00.Def_Carlson_TwoVariable_ParameterSymmetry
public import Definitions.hex_57.hex_f6.Def_Carlson_L_SlitContinuation
public import Definitions.hex_9c.hex_c7.Def_Carlson_TwoVariable_LQuadratic
public import Theorems.hex_5e.hex_27.Thm_DirichletTransform_TwoVariable_analyticAt_equalLContinued_comp
public import Theorems.hex_fa.hex_b9.Thm_DirichletTransform_TwoVariable_isCarlsonGammaRegular_neg_nat_add_half


set_option autoImplicit true
@[expose] public section
open Complex Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable
namespace DirichletTransform.TwoVariable
theorem _root_.solution (t x y : ℂ)
    (hz : pair x y ∈ carlsonRVariableDomain) (n : ℕ) :
    AnalyticAt ℂ (equalLContinued t x y hz) (-(n : ℂ)) :=
  analyticAt_equalLContinued_comp hz analyticAt_const analyticAt_id
    (isCarlsonGammaRegular_neg_nat_add_half n)
end DirichletTransform.TwoVariable
