-- Prove2me | Definitions.hex_48.hex_74.Def_Common_PureShimura_Subvariety
-- name    : Common_PureShimura_Subvariety
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:57:12.235682+00:00
-- url     : https://prove2.me/theorems/48747164-5e28-50d3-9224-535c3132c588
-- title:
--   Subvariety (irreducible closed set)
-- statement:
--   A predicate saying a subset is closed, nonempty, and irreducible: whenever it lies in a union of two closed sets it lies in one of them.
-- source:
--   alpo.ge/statements_only, ZilberPinkConjecture.lean:66 (identical copy shared by ZilberPinkConjecture.lean, ZilberPinkHeights.lean)

import Mathlib
import Definitions.hex_6a.hex_d8.Def_Common_PureShimura_Closed

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace Common
namespace PureShimura
open Matrix Complex
variable {n : ℕ} (L : LieLattice n)
variable (J₀ : Fin n → ℝ)
variable (Γ : Subgroup (GL (Fin n) ℤ))

def Subvariety (W : Set (Fin n → ℝ)) : Prop :=
  Closed L J₀ Γ W ∧ W.Nonempty ∧
    ∀ A B, Closed L J₀ Γ A → Closed L J₀ Γ B → W ⊆ A ∪ B → W ⊆ A ∨ W ⊆ B


