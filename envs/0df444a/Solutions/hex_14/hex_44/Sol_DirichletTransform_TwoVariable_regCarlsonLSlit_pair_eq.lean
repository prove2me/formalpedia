-- Prove2me | solution 1 for DirichletTransform.TwoVariable.regCarlsonLSlit_pair_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:06:14.750167+00:00
-- url     : https://prove2.me/submissions/15cc84d3-eee4-4489-8339-9130b7cb8ccd

module
public import Definitions.hex_53.hex_1c.Def_Carlson_TwoVariable_EqualParameter
public import Definitions.hex_e6.hex_00.Def_Carlson_TwoVariable_ParameterSymmetry
public import Definitions.hex_57.hex_f6.Def_Carlson_L_SlitContinuation
public import Definitions.hex_9c.hex_c7.Def_Carlson_TwoVariable_LQuadratic
public import Theorems.hex_f2.hex_e7.Thm_DirichletTransform_TwoVariable_regCarlsonLContinued_pair_eq
public import Theorems.hex_ac.hex_00.Thm_DirichletTransform_regCarlsonLSlit_eq_continued


set_option autoImplicit true
@[expose] public section
open Complex Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable
namespace DirichletTransform.TwoVariable
theorem _root_.solution (t β x y : ℂ)
    (hz : pair x y ∈ carlsonRVariableDomain) :
    regCarlsonLSlit t (pair β β) (pair x y) =
      quadraticGammaRatio β * regEqualLContinued t x y hz β := by
  rw [regCarlsonLSlit_eq_continued t (pair β β) hz,
    regCarlsonLContinued_pair_eq t β x y hz]
end DirichletTransform.TwoVariable
