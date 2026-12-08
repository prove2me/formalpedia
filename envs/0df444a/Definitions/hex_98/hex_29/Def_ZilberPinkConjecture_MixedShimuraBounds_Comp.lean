-- Prove2me | Definitions.hex_98.hex_29.Def_ZilberPinkConjecture_MixedShimuraBounds_Comp
-- name    : ZilberPinkConjecture_MixedShimuraBounds_Comp
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:03:45.672261+00:00
-- url     : https://prove2.me/theorems/9829c340-4619-5089-8eaa-e85f070b4deb
-- title:
--   Component of an intersection, mixed
-- statement:
--   A predicate saying $W$ is a maximal subvariety contained in $Z$ in the mixed setting.
-- source:
--   alpo.ge/statements_only, ZilberPinkConjecture.lean:299

import Mathlib
import Definitions.hex_88.hex_0d.Def_Common_MixedShimura_forms
import Definitions.hex_a5.hex_ca.Def_Common_OptimalSubvarieties_Subvariety

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ZilberPinkConjecture
namespace MixedShimuraBounds
open Matrix
variable {n : ℕ}
variable (D : Common.MixedShimura.Datum n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ))

def Comp (W Z : Set (Fin n → ℂ)) : Prop := Maximal (fun Y => Common.OptimalSubvarieties.Subvariety (Common.MixedShimura.hermitianDomain D μ₀) (Common.MixedShimura.forms D μ₀ Γ) Y ∧ Y ⊆ Z) W


