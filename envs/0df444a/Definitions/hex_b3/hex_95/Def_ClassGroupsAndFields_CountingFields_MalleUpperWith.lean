-- Prove2me | Definitions.hex_b3.hex_95.Def_ClassGroupsAndFields_CountingFields_MalleUpperWith
-- name    : ClassGroupsAndFields_CountingFields_MalleUpperWith
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:44:07.85085+00:00
-- url     : https://prove2.me/theorems/b3950562-3f84-5c85-b339-322291ff2365
-- title:
--   Malle-type upper bound on field counts
-- statement:
--   A Prop parametrized by $C$: the number of degree $d$ fields with discriminant at most $X$ and with all nontrivial Galois indices at least $a$ is at most $C(g)\,X^{1/a+1/(g+1)}$.
-- source:
--   alpo.ge/statements_only, ClassGroupsAndFields.lean:62

import Mathlib
import Definitions.hex_b9.hex_ef.Def_ClassGroupsAndFields_CountingFields_AtMost_v2
import Definitions.hex_c0.hex_4d.Def_ClassGroupsAndFields_CountingFields_index

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace ClassGroupsAndFields
section
namespace CountingFields
open NumberField Module

def MalleUpperWith (C : ℕ → ℕ) : Prop := ∀ g d a : ℕ, d ≤ g → 0 < a → ∀ X : ℝ, 1 ≤ X →
  AtMost {K | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X ∧ ∀ σ, index K σ = 0 ∨ a ≤ index K σ}
    (C g * X ^ (1 / (a : ℝ) + 1 / (g + 1)))


