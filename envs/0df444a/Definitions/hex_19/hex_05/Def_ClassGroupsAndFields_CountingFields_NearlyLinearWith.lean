-- Prove2me | Definitions.hex_19.hex_05.Def_ClassGroupsAndFields_CountingFields_NearlyLinearWith
-- name    : ClassGroupsAndFields_CountingFields_NearlyLinearWith
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:41:29.948169+00:00
-- url     : https://prove2.me/theorems/190579c2-a277-5d48-9977-ab2a34d9e40a
-- title:
--   Nearly linear count of fields
-- statement:
--   A Prop parametrized by $C$: the number of degree $d$ fields with absolute discriminant at most $X$ is at most $C(g)\,X^{1+1/(g+1)}$.
-- source:
--   alpo.ge/statements_only, ClassGroupsAndFields.lean:59

import Mathlib
import Definitions.hex_b9.hex_ef.Def_ClassGroupsAndFields_CountingFields_AtMost_v2
import Definitions.hex_2d.hex_f8.Def_ClassGroupsAndFields_CountingFields_instNumberFieldSubtypeAlgebraicClosureRatMemIntermediateFieldValFiniteDimensional_classGroupsAndFields

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace ClassGroupsAndFields
section
namespace CountingFields
open NumberField Module

def NearlyLinearWith (C : ℕ → ℕ) : Prop := ∀ g d : ℕ, d ≤ g → ∀ X : ℝ, 1 ≤ X →
  AtMost {K | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X} (C g * X ^ (1 + 1 / (g + 1) : ℝ))


