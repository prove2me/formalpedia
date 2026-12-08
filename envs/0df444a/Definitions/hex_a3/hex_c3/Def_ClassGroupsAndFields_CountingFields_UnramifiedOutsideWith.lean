-- Prove2me | Definitions.hex_a3.hex_c3.Def_ClassGroupsAndFields_CountingFields_UnramifiedOutsideWith
-- name    : ClassGroupsAndFields_CountingFields_UnramifiedOutsideWith
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:41:39.954763+00:00
-- url     : https://prove2.me/theorems/a3c36bcb-9228-5c60-8b45-270a81048e00
-- title:
--   Counting fields unramified outside m
-- statement:
--   A Prop parametrized by a constant function $C$: the number of degree $d$ fields whose discriminant has only prime factors dividing $m$ is at most $C(g)\,m^{1/(g+1)}$.
-- source:
--   alpo.ge/statements_only, ClassGroupsAndFields.lean:53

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

def UnramifiedOutsideWith (C : ℕ → ℕ) : Prop := ∀ g d : ℕ, d ≤ g → ∀ m : ℕ, 0 < m →
  AtMost {K | finrank ℚ K.1 = d ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m} (C g * (m : ℝ) ^ (1 / (g + 1) : ℝ))


