-- Prove2me | Definitions.hex_49.hex_09.Def_Common_MixedShimuraBounds_Small
-- name    : Common_MixedShimuraBounds_Small
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:50:12.239316+00:00
-- url     : https://prove2.me/theorems/4909f170-9271-53e3-b151-afed3108cfe5
-- title:
--   Small mixed datum
-- statement:
--   A predicate saying a mixed datum has size, structure constants, weight vector and subspace generators all bounded by $s$.
-- source:
--   alpo.ge/statements_only, ZilberPinkConjecture.lean:283 (identical copy shared by ZilberPinkConjecture.lean, ZilberPinkHeights.lean)

import Mathlib
import Definitions.hex_4c.hex_2e.Def_Common_MixedShimuraBounds_HeightAtMost
import Definitions.hex_58.hex_a2.Def_Common_MixedShimura_Datum

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace Common
namespace MixedShimuraBounds
open Matrix PureShimura MixedShimura
variable {n : ℕ}
variable (D : Datum n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ))

def Small (s : ℕ) : Prop :=
  n ≤ s ∧ (∀ i j k, |D.L.c i j k| ≤ s) ∧ HeightAtMost s D.w ∧ D.u ≤ Submodule.span ℚ {x ∈ D.u | HeightAtMost s x}


