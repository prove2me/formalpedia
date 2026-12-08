-- Prove2me | Definitions.hex_2a.hex_63.Def_ClassGroupsAndFields_CountingFields_ClassGroupTorsionWith
-- name    : ClassGroupsAndFields_CountingFields_ClassGroupTorsionWith
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:36:55.457736+00:00
-- url     : https://prove2.me/theorems/2a6334da-e067-55b5-b0d3-f6a44564479a
-- title:
--   Class group torsion bound
-- statement:
--   A Prop parametrized by $C$: for number fields of degree at most $g$, the number of $l$-torsion elements in the class group is at most $C(g)\,|\mathrm{disc}|^{1/(g+1)}$.
-- source:
--   alpo.ge/statements_only, ClassGroupsAndFields.lean:66

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace ClassGroupsAndFields
section
namespace CountingFields
open NumberField Module

def ClassGroupTorsionWith (C : ℕ → ℕ) : Prop := ∀ g l : ℕ, 0 < l → l ≤ g →
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ g →
    (Nat.card {c : ClassGroup (𝓞 K) // c ^ l = 1} : ℝ) ≤ C g * |(discr K : ℝ)| ^ (1 / (g + 1) : ℝ)


