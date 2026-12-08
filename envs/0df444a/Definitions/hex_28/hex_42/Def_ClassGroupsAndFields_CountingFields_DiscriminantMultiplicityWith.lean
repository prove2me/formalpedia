-- Prove2me | Definitions.hex_28.hex_42.Def_ClassGroupsAndFields_CountingFields_DiscriminantMultiplicityWith
-- name    : ClassGroupsAndFields_CountingFields_DiscriminantMultiplicityWith
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:41:40.017684+00:00
-- url     : https://prove2.me/theorems/2842862d-fe42-5908-8176-b8c3caccb0db
-- title:
--   Counting fields by discriminant
-- statement:
--   A Prop parametrized by $C$: the number of degree $d$ fields with absolute discriminant exactly $D$ is at most $C(g)\,D^{1/(g+1)}$.
-- source:
--   alpo.ge/statements_only, ClassGroupsAndFields.lean:56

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

def DiscriminantMultiplicityWith (C : ℕ → ℕ) : Prop := ∀ g d : ℕ, d ≤ g → ∀ D : ℕ, 0 < D →
  AtMost {K | finrank ℚ K.1 = d ∧ (discr K.1).natAbs = D} (C g * (D : ℝ) ^ (1 / (g + 1) : ℝ))


