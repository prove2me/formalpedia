-- Prove2me | Definitions.hex_03.hex_0f.Def_ClassGroupsAndFields_Arithmetic_Variants_ExplicitInequalities_Torsion_ClassGroupTorsionWith_v2
-- name    : ClassGroupsAndFields_Arithmetic_Variants_ExplicitInequalities_Torsion_ClassGroupTorsionWith_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:37:00.613417+00:00
-- url     : https://prove2.me/theorems/030f2835-8c79-5d6b-bdda-829d782d3e44
-- title:
--   Class group torsion, three-parameter constant
-- statement:
--   A variant of the class group torsion bound where the constant $C(d,l,g)$ depends on the degree $d$, the torsion order $l$ and $g$, with the field of degree exactly $d$.
-- source:
--   alpo.ge/statements_only, ClassGroupsAndFields.lean:118

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace ClassGroupsAndFields
noncomputable section
namespace Arithmetic.Variants.ExplicitInequalities.Torsion
open NumberField Module

def ClassGroupTorsionWith (C : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ d l g : ℕ, 0 < l →
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = d →
    (Nat.card {c : ClassGroup (𝓞 K) // c ^ l = 1} : ℝ) ≤ C d l g * |(discr K : ℝ)| ^ (1 / (g + 1 : ℝ))


