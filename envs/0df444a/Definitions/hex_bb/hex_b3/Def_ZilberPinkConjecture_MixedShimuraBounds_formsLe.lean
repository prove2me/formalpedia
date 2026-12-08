-- Prove2me | Definitions.hex_bb.hex_b3.Def_ZilberPinkConjecture_MixedShimuraBounds_formsLe
-- name    : ZilberPinkConjecture_MixedShimuraBounds_formsLe
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:01:49.259874+00:00
-- url     : https://prove2.me/theorems/bbb32ad8-0f11-5ab5-be3f-eab384c857a2
-- title:
--   Forms of bounded weight and height
-- statement:
--   The set of functions cut out by sums of mixed automorphic forms of weight at most $\delta$ with characters of height at most $\delta$.
-- source:
--   alpo.ge/statements_only, ZilberPinkConjecture.lean:290

import Mathlib
import Definitions.hex_4c.hex_2e.Def_Common_MixedShimuraBounds_HeightAtMost
import Definitions.hex_3a.hex_c1.Def_Common_MixedShimura_IsForm

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ZilberPinkConjecture
namespace MixedShimuraBounds
open Matrix
variable {n : ℕ}
variable (D : Common.MixedShimura.Datum n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ))

def formsLe (δ : ℕ) : Set ((Fin n → ℂ) → ℂ) :=
  {F | ∃ k ≤ δ, ∃ (s : Finset (Fin n → ℚ)) (f : (Fin n → ℚ) → Common.MixedShimura.FrameMatrix D μ₀ → ℂ),
    (∀ χ ∈ s, Common.MixedShimuraBounds.HeightAtMost δ χ ∧ Common.MixedShimura.IsForm D μ₀ Γ k χ (f χ) ∧ ∀ χ' ∈ s, ∀ x ∈ D.u, χ ⬝ᵥ x = χ' ⬝ᵥ x) ∧
      ∀ μ B, Common.MixedShimura.IsFrame D μ₀ μ B → (F μ = 0 ↔ ∑ χ ∈ s, f χ B = 0)}


