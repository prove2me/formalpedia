-- Prove2me | Definitions.hex_3a.hex_c1.Def_Common_MixedShimura_IsForm
-- name    : Common_MixedShimura_IsForm
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:58:58.665497+00:00
-- url     : https://prove2.me/theorems/3ac1a969-e717-58f0-bc8d-d4a63e276849
-- title:
--   Mixed automorphic form
-- statement:
--   A structure saying a function on frames is holomorphic, has weight $k$, is invariant under the subgroup, transforms by a character under the unipotent part, and satisfies a boundedness condition.
-- source:
--   alpo.ge/statements_only, ZilberPinkConjecture.lean:217 (identical copy shared by ZilberPinkConjecture.lean, ZilberPinkHeights.lean)

import Mathlib
import Definitions.hex_c9.hex_7f.Def_Common_MixedShimura_IsAut
import Definitions.hex_90.hex_fe.Def_Common_MixedShimura_IsFrame
import Definitions.hex_46.hex_98.Def_Common_OptimalSubvarieties_exponentialCharacter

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

structure IsForm (k : ℕ) (χ : Fin n → ℚ) (f : FrameMatrix D μ₀ → ℂ) : Prop where
  holo : AnalyticOn ℂ f {B | ∃ μ, IsFrame D μ₀ μ B}
  wt : ∀ μ B, IsFrame D μ₀ μ B → ∀ g : Matrix (Fin (complexDimension D μ₀)) (Fin (complexDimension D μ₀)) ℂ, g.det ≠ 0 →
    f (Matrix.of B * g) * g.det ^ k = f B
  inv : ∀ γ ∈ Γ, ∀ μ B, IsFrame D μ₀ μ B → f ((γ.1.map (Int.cast : ℤ → ℂ))ᵀ * Matrix.of B) = f B
  index : ∀ s ∈ gradedPart D.L D.w ℂ 2, ∀ μ B, IsFrame D μ₀ μ B →
    f ((1 + adjointMatrix D.L ℂ s)ᵀ * Matrix.of B) = OptimalSubvarieties.exponentialCharacter (cast ℂ χ ⬝ᵥ s) * f B
  bdd : ∀ μ B, IsFrame D μ₀ μ B → ∃ C : ℝ, ∀ a, IsAut D μ₀ a → ‖f ((a.map ofReal)ᵀ * Matrix.of B)‖ ≤ C


