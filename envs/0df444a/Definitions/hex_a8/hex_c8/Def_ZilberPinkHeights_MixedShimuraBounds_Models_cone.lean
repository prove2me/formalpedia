-- Prove2me | Definitions.hex_a8.hex_c8.Def_ZilberPinkHeights_MixedShimuraBounds_Models_cone
-- name    : ZilberPinkHeights_MixedShimuraBounds_Models_cone
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:50:15.302478+00:00
-- url     : https://prove2.me/theorems/a8c8c270-4db3-55ae-a1f4-be74be8a76e5
-- title:
--   Affine cone, mixed case
-- statement:
--   The set of nonzero scalar multiples of the image under a coordinate map of points of the given set.
-- source:
--   alpo.ge/statements_only, ZilberPinkHeights.lean:358

import Mathlib
import Definitions.hex_58.hex_a2.Def_Common_MixedShimura_Datum

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ZilberPinkHeights
namespace MixedShimuraBounds.Models
open Matrix MvPolynomial
variable {n : ℕ} (D : Common.MixedShimura.Datum n) (μ₀ : Fin n → ℂ) (Λ : Subgroup (GL (Fin n) ℤ)) {κ : Type} [Fintype κ] (θ : (Fin n → ℂ) → κ → ℂ)

def cone (W : Set (Fin n → ℂ)) : Set (κ → ℂ) := {x | ∃ μ ∈ W, ∃ s : ℂ, s ≠ 0 ∧ x = s • θ μ}


