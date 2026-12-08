-- Prove2me | Definitions.hex_26.hex_b1.Def_ZilberPinkHeights_MixedShimuraBounds_Models_Eqns
-- name    : ZilberPinkHeights_MixedShimuraBounds_Models_Eqns
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:59:13.636085+00:00
-- url     : https://prove2.me/theorems/26b1ec01-22ca-58a2-ab2a-8bf2d732b64f
-- title:
--   Equations for special sets
-- statement:
--   A predicate saying that special sets built from rational subspaces of bounded height are cut out over the integers at size bounded by $c(\omega)$.
-- source:
--   alpo.ge/statements_only, ZilberPinkHeights.lean:376

import Mathlib
import Definitions.hex_4c.hex_2e.Def_Common_MixedShimuraBounds_HeightAtMost
import Definitions.hex_94.hex_32.Def_Common_MixedShimura_domain
import Definitions.hex_43.hex_9e.Def_ZilberPinkHeights_MixedShimuraBounds_Models_CutOutOverIntegers

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ZilberPinkHeights
namespace MixedShimuraBounds.Models
open Matrix MvPolynomial
variable {n : ℕ} (D : Common.MixedShimura.Datum n) (μ₀ : Fin n → ℂ) (Λ : Subgroup (GL (Fin n) ℤ)) {κ : Type} [Fintype κ] (θ : (Fin n → ℂ) → κ → ℂ)

def Eqns (c : ℕ → ℕ) : Prop := ∀ (ω : ℕ) (U : Submodule ℚ (Fin n → ℚ)), (∀ x ∈ U, ∀ y ∈ U, Common.PureShimura.adjointMatrix D.L ℚ x *ᵥ y ∈ U) →
  U ≤ Submodule.span ℚ {x ∈ U | Common.MixedShimuraBounds.HeightAtMost ω x} →
    CutOutOverIntegers D μ₀ θ (c ω) {μ | ∃ γ ∈ Λ, ∃ μ' ∈ Common.MixedShimura.domain D μ₀ U, μ = γ.1.map Int.cast *ᵥ μ'}


