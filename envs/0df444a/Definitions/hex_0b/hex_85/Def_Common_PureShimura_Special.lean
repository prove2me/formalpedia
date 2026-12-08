-- Prove2me | Definitions.hex_0b.hex_85.Def_Common_PureShimura_Special
-- name    : Common_PureShimura_Special
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:52:14.888943+00:00
-- url     : https://prove2.me/theorems/0b85c211-5596-5bca-8c0c-cca10b8f77f1
-- title:
--   Special subset
-- statement:
--   A predicate saying a set is special: it is the orbit under the subgroup of the domain of a nonempty rational subspace that is closed under the adjoint action.
-- source:
--   alpo.ge/statements_only, ZilberPinkConjecture.lean:78 (identical copy shared by ZilberPinkConjecture.lean, ZilberPinkHeights.lean)

import Mathlib
import Definitions.hex_d1.hex_77.Def_Common_PureShimura_arithmeticAction
import Definitions.hex_94.hex_7d.Def_Common_PureShimura_domain

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace Common
namespace PureShimura
open Matrix Complex
variable {n : ℕ} (L : LieLattice n)
variable (J₀ : Fin n → ℝ)
variable (Γ : Subgroup (GL (Fin n) ℤ))

def Special (S : Set (Fin n → ℝ)) : Prop :=
  ∃ U : Submodule ℚ (Fin n → ℚ), (∀ x ∈ U, ∀ y ∈ U, adjointMatrix L ℚ x *ᵥ y ∈ U) ∧
    (domain L J₀ U).Nonempty ∧ S = {J | ∃ γ ∈ Γ, ∃ J' ∈ domain L J₀ U, J = arithmeticAction γ J'}


