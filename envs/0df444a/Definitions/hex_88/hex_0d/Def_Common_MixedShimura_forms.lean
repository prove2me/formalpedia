-- Prove2me | Definitions.hex_88.hex_0d.Def_Common_MixedShimura_forms
-- name    : Common_MixedShimura_forms
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:01:47.038887+00:00
-- url     : https://prove2.me/theorems/880ded08-1216-5ef0-acf6-9ff572ab44b2
-- title:
--   Forms cutting out sets in the mixed case
-- statement:
--   The set of functions on the domain whose zero set agrees with that of sums of mixed automorphic forms with compatible characters.
-- source:
--   alpo.ge/statements_only, ZilberPinkConjecture.lean:226 (identical copy shared by ZilberPinkConjecture.lean, ZilberPinkHeights.lean)

import Mathlib
import Definitions.hex_3a.hex_c1.Def_Common_MixedShimura_IsForm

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

def forms : Set ((Fin n → ℂ) → ℂ) :=
  {F | ∃ (k : ℕ) (s : Finset (Fin n → ℚ)) (f : (Fin n → ℚ) → FrameMatrix D μ₀ → ℂ),
    (∀ χ ∈ s, IsForm D μ₀ Γ k χ (f χ) ∧ ∀ χ' ∈ s, ∀ x ∈ D.u, χ ⬝ᵥ x = χ' ⬝ᵥ x) ∧
      ∀ μ B, IsFrame D μ₀ μ B → (F μ = 0 ↔ ∑ χ ∈ s, f χ B = 0)}


