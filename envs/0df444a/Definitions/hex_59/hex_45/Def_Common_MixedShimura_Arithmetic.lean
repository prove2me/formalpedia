-- Prove2me | Definitions.hex_59.hex_45.Def_Common_MixedShimura_Arithmetic
-- name    : Common_MixedShimura_Arithmetic
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:59:17.66213+00:00
-- url     : https://prove2.me/theorems/59455e66-3fd8-5fbc-a305-49b1a08f6a20
-- title:
--   Arithmetic subgroup, mixed case
-- statement:
--   A predicate saying a subgroup of $GL_n(\mathbb Z)$ consists of automorphisms and has finite index in all of them, via finitely many coset representatives.
-- source:
--   alpo.ge/statements_only, ZilberPinkConjecture.lean:211 (identical copy shared by ZilberPinkConjecture.lean, ZilberPinkHeights.lean)

import Mathlib
import Definitions.hex_c9.hex_7f.Def_Common_MixedShimura_IsAut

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

def Arithmetic (Γ : Subgroup (GL (Fin n) ℤ)) : Prop :=
  (∀ γ ∈ Γ, IsAut D μ₀ (γ.1.map (Int.cast : ℤ → ℝ))) ∧ ∃ T : Set (GL (Fin n) ℤ), T.Finite ∧
    ∀ γ : GL (Fin n) ℤ, IsAut D μ₀ (γ.1.map (Int.cast : ℤ → ℝ)) → ∃ t ∈ T, t⁻¹ * γ ∈ Γ


