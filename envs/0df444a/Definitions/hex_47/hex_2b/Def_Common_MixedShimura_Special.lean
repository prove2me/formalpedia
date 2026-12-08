-- Prove2me | Definitions.hex_47.hex_2b.Def_Common_MixedShimura_Special
-- name    : Common_MixedShimura_Special
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:59:15.951312+00:00
-- url     : https://prove2.me/theorems/472b913e-1278-5fd0-a3b5-5d247a5b934e
-- title:
--   Special subset, mixed case
-- statement:
--   A predicate saying a set is special: it is the orbit-equivalence hull of the domain of a nonempty rational subspace closed under the adjoint action and containing the datum's subspace.
-- source:
--   alpo.ge/statements_only, ZilberPinkConjecture.lean:237 (identical copy shared by ZilberPinkConjecture.lean, ZilberPinkHeights.lean)

import Mathlib
import Definitions.hex_54.hex_f8.Def_Common_MixedShimura_OrbitEquivalent
import Definitions.hex_94.hex_32.Def_Common_MixedShimura_domain
import Definitions.hex_4d.hex_e7.Def_Common_OptimalSubvarieties_hull

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace Common
namespace MixedShimura
open Matrix Complex PureShimura
variable {n : ℕ}
variable (D : Datum n)
variable (μ₀ : Fin n → ℂ)
variable (Γ : Subgroup (GL (Fin n) ℤ))

def Special (S : Set (Fin n → ℂ)) : Prop :=
  ∃ U : Submodule ℚ (Fin n → ℚ), (∀ x ∈ U, ∀ y ∈ U, adjointMatrix D.L ℚ x *ᵥ y ∈ U) ∧ D.u ≤ U ∧
    (domain D μ₀ U).Nonempty ∧ S = OptimalSubvarieties.hull (OrbitEquivalent D Γ) (domain D μ₀ U)


