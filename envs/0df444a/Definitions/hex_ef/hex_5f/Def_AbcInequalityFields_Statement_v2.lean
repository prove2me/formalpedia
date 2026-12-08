-- Prove2me | Definitions.hex_ef.hex_5f.Def_AbcInequalityFields_Statement_v2
-- name    : AbcInequalityFields_Statement_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:43:08.44913+00:00
-- url     : https://prove2.me/theorems/ef5f9f94-4f80-50be-81ef-f5b2dcaff0f4
-- title:
--   Abc inequality over number fields (combined statement)
-- statement:
--   The conjunction of three explicit abc style inequalities over number fields.
-- source:
--   alpo.ge/statements_only, AbcInequalityFields.lean:82

import Mathlib
import Definitions.hex_60.hex_09.Def_AbcInequalityFields_AbcStatement_SharpInequalityAllDegrees_v2
import Definitions.hex_2b.hex_5f.Def_AbcInequalityFields_Arithmetic_AllDegreesForm_BoundedDegree_InequalityFixedDegree_v2
import Definitions.hex_69.hex_3f.Def_AbcInequalityFields_Arithmetic_FixedDegree_SharpInequalityFixedDegree_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace AbcInequalityFields

def Statement : Prop :=
  AbcStatement.SharpInequalityAllDegrees ∧
  Arithmetic.FixedDegree.SharpInequalityFixedDegree ∧
  Arithmetic.AllDegreesForm.BoundedDegree.InequalityFixedDegree


