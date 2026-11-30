-- Prove2me | solution 1 for DirichletTransform.TwoVariable.hasDerivAt_equalRContinued_L
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:05:45.012286+00:00
-- url     : https://prove2.me/submissions/6dc17d32-8abc-4b61-964c-a8e68927d216

module
public import Definitions.hex_53.hex_1c.Def_Carlson_TwoVariable_EqualParameter
public import Definitions.hex_e6.hex_00.Def_Carlson_TwoVariable_ParameterSymmetry
public import Definitions.hex_57.hex_f6.Def_Carlson_L_SlitContinuation
public import Definitions.hex_9c.hex_c7.Def_Carlson_TwoVariable_LQuadratic
public import Theorems.hex_8c.hex_07.Thm_DirichletTransform_TwoVariable_hasDerivAt_regEqualRContinued_L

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
    HasDerivAt (fun s => equalRContinued s x y hz β) (equalLContinued t x y hz β) t :=
  (hasDerivAt_regEqualRContinued_L t β x y hz).const_mul _
end DirichletTransform.TwoVariable
