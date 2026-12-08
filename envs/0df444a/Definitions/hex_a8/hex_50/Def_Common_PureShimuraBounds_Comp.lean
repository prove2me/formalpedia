-- Prove2me | Definitions.hex_a8.hex_50.Def_Common_PureShimuraBounds_Comp
-- name    : Common_PureShimuraBounds_Comp
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:59:21.779482+00:00
-- url     : https://prove2.me/theorems/a8508f6f-8e9f-5c49-877e-ee7f78092434
-- title:
--   Component of an intersection
-- statement:
--   A predicate saying $W$ is a maximal subvariety contained in $Z$.
-- source:
--   alpo.ge/statements_only, ZilberPinkConjecture.lean:258 (identical copy shared by ZilberPinkConjecture.lean, ZilberPinkHeights.lean)

import Mathlib
import Definitions.hex_58.hex_a2.Def_Common_MixedShimura_Datum
import Definitions.hex_48.hex_74.Def_Common_PureShimura_Subvariety

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace Common
namespace PureShimuraBounds
open PureShimura MvPolynomial
variable {n : ℕ} (L : LieLattice n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))

def Comp (W Z : Set (Fin n → ℝ)) : Prop := Maximal (fun Y => Subvariety L J₀ Γ Y ∧ Y ⊆ Z) W


