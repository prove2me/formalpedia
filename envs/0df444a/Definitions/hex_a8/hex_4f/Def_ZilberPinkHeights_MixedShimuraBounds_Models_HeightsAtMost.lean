-- Prove2me | Definitions.hex_a8.hex_4f.Def_ZilberPinkHeights_MixedShimuraBounds_Models_HeightsAtMost
-- name    : ZilberPinkHeights_MixedShimuraBounds_Models_HeightsAtMost
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:08:25.385259+00:00
-- url     : https://prove2.me/theorems/a84f51d9-5c6b-5b3d-8b79-89d745143212
-- title:
--   Height bounds for optimal subvarieties
-- statement:
--   A predicate saying that for sets cut out over the integers at size $b$, optimal subvarieties are finite, at most $c(b)$ in number, and cut out at size $c(b)$.
-- source:
--   alpo.ge/statements_only, ZilberPinkHeights.lean:380

import Mathlib
import Definitions.hex_e5.hex_4e.Def_Common_MixedShimuraBounds_OptimalWithin
import Definitions.hex_59.hex_45.Def_Common_MixedShimura_Arithmetic
import Definitions.hex_43.hex_9e.Def_ZilberPinkHeights_MixedShimuraBounds_Models_CutOutOverIntegers

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ZilberPinkHeights
namespace MixedShimuraBounds.Models
open Matrix MvPolynomial
variable {n : ℕ} (D : Common.MixedShimura.Datum n) (μ₀ : Fin n → ℂ) (Λ : Subgroup (GL (Fin n) ℤ)) {κ : Type} [Fintype κ] (θ : (Fin n → ℂ) → κ → ℂ)

def HeightsAtMost (c : ℕ → ℕ) : Prop := ∀ Γ, Λ ≤ Γ → Common.MixedShimura.Arithmetic D μ₀ Γ → ∀ V b, Common.OptimalSubvarieties.Closed (Common.MixedShimura.hermitianDomain D μ₀) (Common.MixedShimura.forms D μ₀ Γ) V →
  CutOutOverIntegers D μ₀ θ b V → {W | Common.MixedShimuraBounds.OptimalWithin D μ₀ Γ V W}.Finite ∧ {W | Common.MixedShimuraBounds.OptimalWithin D μ₀ Γ V W}.ncard ≤ c b ∧ ∀ W, Common.MixedShimuraBounds.OptimalWithin D μ₀ Γ V W → CutOutOverIntegers D μ₀ θ (c b) W


