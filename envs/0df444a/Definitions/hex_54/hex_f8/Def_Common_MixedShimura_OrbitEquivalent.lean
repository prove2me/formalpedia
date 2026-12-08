-- Prove2me | Definitions.hex_54.hex_f8.Def_Common_MixedShimura_OrbitEquivalent
-- name    : Common_MixedShimura_OrbitEquivalent
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:50:20.591438+00:00
-- url     : https://prove2.me/theorems/54f87da1-525d-52b1-9028-9758f56b3431
-- title:
--   Orbit equivalence
-- statement:
--   A relation saying two points are equivalent when one is obtained from the other by an element of the subgroup combined with a unipotent shift.
-- source:
--   alpo.ge/statements_only, ZilberPinkConjecture.lean:231 (identical copy shared by ZilberPinkConjecture.lean, ZilberPinkHeights.lean)

import Mathlib
import Definitions.hex_58.hex_a2.Def_Common_MixedShimura_Datum
import Definitions.hex_fc.hex_40.Def_Common_OptimalSubvarieties_spanOver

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

def OrbitEquivalent (μ μ' : Fin n → ℂ) : Prop := ∃ γ ∈ Γ, ∃ s ∈ OptimalSubvarieties.spanOver ℂ (D.u : Set (Fin n → ℚ)),
  μ' = (γ.1.map (Int.cast : ℤ → ℂ) * (1 + adjointMatrix D.L ℂ s)) *ᵥ μ


