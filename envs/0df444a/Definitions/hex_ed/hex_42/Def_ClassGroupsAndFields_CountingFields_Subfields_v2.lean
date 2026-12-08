-- Prove2me | Definitions.hex_ed.hex_42.Def_ClassGroupsAndFields_CountingFields_Subfields_v2
-- name    : ClassGroupsAndFields_CountingFields_Subfields_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:36:51.142163+00:00
-- url     : https://prove2.me/theorems/ed4259b4-3426-57c8-89d1-5de267277565
-- title:
--   Number subfields of the algebraic closure of Q
-- statement:
--   The type of intermediate fields of $\overline{\mathbb{Q}}$ over $\mathbb{Q}$ that are finite dimensional, that is, number fields inside a fixed algebraic closure.
-- source:
--   alpo.ge/statements_only, ClassGroupsAndFields.lean:30

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace ClassGroupsAndFields
section
noncomputable section
namespace CountingFields
open NumberField Module

abbrev Subfields : Type := {K : IntermediateField ℚ (AlgebraicClosure ℚ) // FiniteDimensional ℚ K}


