-- Prove2me | Definitions.hex_ee.hex_7f.Def_ClassGroupsAndFields_ExplicitBounds_CountingFieldsBounds_AllCountsWith
-- name    : ClassGroupsAndFields_ExplicitBounds_CountingFieldsBounds_AllCountsWith
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:46:36.249569+00:00
-- url     : https://prove2.me/theorems/ee7f24c9-a07b-5b34-903d-c5d1b38f17ad
-- title:
--   All field counting bounds with constant C
-- statement:
--   The conjunction of the five bounds (unramified outside $m$, discriminant multiplicity, nearly linear, Malle-type, class group torsion) for one constant function $C$.
-- source:
--   alpo.ge/statements_only, ClassGroupsAndFields.lean:80

import Mathlib
import Definitions.hex_2a.hex_63.Def_ClassGroupsAndFields_CountingFields_ClassGroupTorsionWith
import Definitions.hex_28.hex_42.Def_ClassGroupsAndFields_CountingFields_DiscriminantMultiplicityWith
import Definitions.hex_b3.hex_95.Def_ClassGroupsAndFields_CountingFields_MalleUpperWith
import Definitions.hex_19.hex_05.Def_ClassGroupsAndFields_CountingFields_NearlyLinearWith
import Definitions.hex_a3.hex_c3.Def_ClassGroupsAndFields_CountingFields_UnramifiedOutsideWith

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace ClassGroupsAndFields
section
namespace ExplicitBounds.CountingFieldsBounds
open CountingFields

def AllCountsWith (C : ℕ → ℕ) : Prop :=
    UnramifiedOutsideWith C ∧ DiscriminantMultiplicityWith C ∧ NearlyLinearWith C ∧
  MalleUpperWith C ∧ ClassGroupTorsionWith C


