-- Prove2me | solution 1 for DirichletTransform.TwoVariable.regLContinued_neg_one_one_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:58:36.844797+00:00
-- url     : https://prove2.me/submissions/ee5dc6e8-3316-454c-a21d-0f7d7f05104d

module
public import Definitions.hex_7e.hex_18.Def_Carlson_TwoVariable_Basic
public import Definitions.hex_a6.hex_9a.Def_Carlson_L_Deriv
public import Definitions.hex_e7.hex_10.Def_Carlson_L_Properties
public import Definitions.hex_60.hex_72.Def_Carlson_L_SlitRelations
public import Definitions.hex_ba.hex_c1.Def_Dirichlet_Average_NewtonTaylor
public import Definitions.hex_cd.hex_ca.Def_Dirichlet_Average_Bridge
public import Definitions.hex_11.hex_f5.Def_Carlson_TwoVariable_L
public import Theorems.hex_eb.hex_ea.Thm_DirichletTransform_TwoVariable_sub_mul_regLContinued_neg_one_one_one

set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable
namespace DirichletTransform.TwoVariable
theorem _root_.solution (x y : ℂ)
    (hz : pair x y ∈ carlsonRVariableDomain) (hxy : x ≠ y) :
    regLContinued (-1) 1 1 x y hz = (log x ^ 2 - log y ^ 2) / (2 * (x - y)) := by
  apply (eq_div_iff (mul_ne_zero two_ne_zero (sub_ne_zero.mpr hxy))).mpr
  linear_combination 2 * sub_mul_regLContinued_neg_one_one_one x y hz
end DirichletTransform.TwoVariable
