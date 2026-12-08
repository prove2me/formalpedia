-- Prove2me | Definitions.hex_b9.hex_ef.Def_ClassGroupsAndFields_CountingFields_AtMost_v2
-- name    : ClassGroupsAndFields_CountingFields_AtMost_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:39:07.608125+00:00
-- url     : https://prove2.me/theorems/b9efa33d-5b0f-549d-b3fb-43a7991f93c5
-- title:
--   Set of fields has at most x elements
-- statement:
--   A predicate on a set of number fields and a real $x$ saying the set is finite and has at most $x$ elements.
-- source:
--   alpo.ge/statements_only, ClassGroupsAndFields.lean:34

import Mathlib
import Definitions.hex_ed.hex_42.Def_ClassGroupsAndFields_CountingFields_Subfields_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace ClassGroupsAndFields
section
noncomputable section
namespace CountingFields
open NumberField Module

def AtMost (S : Set Subfields) (x : ℝ) : Prop := S.Finite ∧ (S.ncard : ℝ) ≤ x


