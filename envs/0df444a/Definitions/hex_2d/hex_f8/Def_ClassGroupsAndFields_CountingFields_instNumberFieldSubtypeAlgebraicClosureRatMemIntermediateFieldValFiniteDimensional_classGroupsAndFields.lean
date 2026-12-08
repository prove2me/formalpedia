-- Prove2me | Definitions.hex_2d.hex_f8.Def_ClassGroupsAndFields_CountingFields_instNumberFieldSubtypeAlgebraicClosureRatMemIntermediateFieldValFiniteDimensional_classGroupsAndFields
-- name    : ClassGroupsAndFields_CountingFields_instNumberFieldSubtypeAlgebraicClosureRatMemIntermediateFieldValFiniteDimensional_classGroupsAndFields
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:39:09.189483+00:00
-- url     : https://prove2.me/theorems/2df88b4b-55fa-5219-b54e-f1085595e5c2
-- title:
--   Number field instance for finite subfields
-- statement:
--   Provides the instance that each finite-dimensional subfield of the algebraic closure of $\mathbb{Q}$ is a number field.
-- source:
--   alpo.ge/statements_only, ClassGroupsAndFields.lean:32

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

instance (K : Subfields) : NumberField K.1 := @NumberField.mk _ _ inferInstance K.2


