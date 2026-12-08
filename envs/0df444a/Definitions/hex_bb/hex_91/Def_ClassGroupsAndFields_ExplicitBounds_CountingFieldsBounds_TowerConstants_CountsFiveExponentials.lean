-- Prove2me | Definitions.hex_bb.hex_91.Def_ClassGroupsAndFields_ExplicitBounds_CountingFieldsBounds_TowerConstants_CountsFiveExponentials
-- name    : ClassGroupsAndFields_ExplicitBounds_CountingFieldsBounds_TowerConstants_CountsFiveExponentials
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:46:27.266738+00:00
-- url     : https://prove2.me/theorems/bb914f84-4e8b-5814-bca8-f6077f3c6afe
-- title:
--   Counting bounds hold with the five-exponential constant
-- statement:
--   States that all five field counting bounds hold with the five-exponential constant, with a degree-dependent adjustment for class group torsion.
-- source:
--   alpo.ge/statements_only, ClassGroupsAndFields.lean:131

import Mathlib
import Definitions.hex_03.hex_0f.Def_ClassGroupsAndFields_Arithmetic_Variants_ExplicitInequalities_Torsion_ClassGroupTorsionWith_v2
import Definitions.hex_3f.hex_fa.Def_ClassGroupsAndFields_Arithmetic_Variants_ExplicitInequalities_Torsion_DiscriminantMultiplicityWith_v2
import Definitions.hex_58.hex_2d.Def_ClassGroupsAndFields_Arithmetic_Variants_ExplicitInequalities_Torsion_MalleUpperWith
import Definitions.hex_c5.hex_54.Def_ClassGroupsAndFields_Arithmetic_Variants_ExplicitInequalities_Torsion_NearlyLinearWith
import Definitions.hex_41.hex_67.Def_ClassGroupsAndFields_Arithmetic_Variants_ExplicitInequalities_Torsion_UnramifiedOutsideWith
import Definitions.hex_f2.hex_ec.Def_ClassGroupsAndFields_ExplicitBounds_CountingFieldsBounds_TowerConstants_fiveExponentialsConstant

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace ClassGroupsAndFields
namespace ExplicitBounds.CountingFieldsBounds.TowerConstants
open Arithmetic.Variants.ExplicitInequalities.Torsion

def CountsFiveExponentials : Prop := UnramifiedOutsideWith fiveExponentialsConstant ∧
  DiscriminantMultiplicityWith fiveExponentialsConstant ∧ NearlyLinearWith fiveExponentialsConstant ∧ MalleUpperWith fiveExponentialsConstant ∧
      ClassGroupTorsionWith fun d l g => fiveExponentialsConstant ((d + 1) * l) g


