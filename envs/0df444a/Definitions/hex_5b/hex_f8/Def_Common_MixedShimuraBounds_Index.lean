-- Prove2me | Definitions.hex_5b.hex_f8.Def_Common_MixedShimuraBounds_Index
-- name    : Common_MixedShimuraBounds_Index
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:58:58.449312+00:00
-- url     : https://prove2.me/theorems/5bf84dc9-8761-5c62-b83f-03415fffa15e
-- title:
--   Subgroup of index at most $s$, mixed
-- statement:
--   A predicate saying a subgroup of automorphisms is covered by at most $s$ coset translates of the full automorphism group in the mixed setting.
-- source:
--   alpo.ge/statements_only, ZilberPinkConjecture.lean:286 (identical copy shared by ZilberPinkConjecture.lean, ZilberPinkHeights.lean)

import Mathlib
import Definitions.hex_c9.hex_7f.Def_Common_MixedShimura_IsAut

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace Common
namespace MixedShimuraBounds
open Matrix PureShimura MixedShimura
variable {n : ℕ}
variable (D : Datum n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ))

def Index (s : ℕ) : Prop :=
  (∀ γ ∈ Γ, MixedShimura.IsAut D μ₀ (γ.1.map (Int.cast : ℤ → ℝ))) ∧ ∃ T : Finset (GL (Fin n) ℤ), T.card ≤ s ∧
    ∀ γ : GL (Fin n) ℤ, MixedShimura.IsAut D μ₀ (γ.1.map (Int.cast : ℤ → ℝ)) → ∃ t ∈ T, t⁻¹ * γ ∈ Γ


