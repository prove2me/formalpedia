-- Prove2me | Definitions.hex_e6.hex_57.Def_ZilberPinkConjecture_MixedShimuraBounds_OptimalBound
-- name    : ZilberPinkConjecture_MixedShimuraBounds_OptimalBound
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:08:15.063584+00:00
-- url     : https://prove2.me/theorems/e6572fff-ea24-5289-b010-0506eccdd3a0
-- title:
--   Optimal subvariety bound, mixed
-- statement:
--   A predicate saying optimal subvarieties of closed sets are finite, bounded in number by $C(\delta)$, and each lies in a component of a set cut out in weight $C(\delta)$.
-- source:
--   alpo.ge/statements_only, ZilberPinkConjecture.lean:301

import Mathlib
import Definitions.hex_e5.hex_4e.Def_Common_MixedShimuraBounds_OptimalWithin
import Definitions.hex_98.hex_29.Def_ZilberPinkConjecture_MixedShimuraBounds_Comp
import Definitions.hex_b2.hex_2b.Def_ZilberPinkConjecture_MixedShimuraBounds_CutOutInWeight

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ZilberPinkConjecture
namespace MixedShimuraBounds
open Matrix
variable {n : ℕ}
variable (D : Common.MixedShimura.Datum n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ))

def OptimalBound (C : ℕ → ℕ) : Prop := ∀ V, Common.OptimalSubvarieties.Closed (Common.MixedShimura.hermitianDomain D μ₀) (Common.MixedShimura.forms D μ₀ Γ) V → (∃ δ, CutOutInWeight D μ₀ Γ δ V) ∧
  ∀ δ, CutOutInWeight D μ₀ Γ δ V → {W | Common.MixedShimuraBounds.OptimalWithin D μ₀ Γ V W}.Finite ∧ {W | Common.MixedShimuraBounds.OptimalWithin D μ₀ Γ V W}.ncard ≤ C δ ∧
    ∀ W, Common.MixedShimuraBounds.OptimalWithin D μ₀ Γ V W → ∃ Z, CutOutInWeight D μ₀ Γ (C δ) Z ∧ Comp D μ₀ Γ W Z


