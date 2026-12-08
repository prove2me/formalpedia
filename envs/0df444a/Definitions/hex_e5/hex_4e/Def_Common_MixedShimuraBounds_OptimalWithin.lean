-- Prove2me | Definitions.hex_e5.hex_4e.Def_Common_MixedShimuraBounds_OptimalWithin
-- name    : Common_MixedShimuraBounds_OptimalWithin
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:04:16.527622+00:00
-- url     : https://prove2.me/theorems/e54e6f8b-895a-5f54-a115-6d2fe1bc232b
-- title:
--   Optimal subvariety in the mixed setting
-- statement:
--   A predicate saying $W$ is optimal in $V$ for the mixed Hermitian domain with its forms and special sets.
-- source:
--   alpo.ge/statements_only, ZilberPinkConjecture.lean:297 (identical copy shared by ZilberPinkConjecture.lean, ZilberPinkHeights.lean)

import Mathlib
import Definitions.hex_47.hex_2b.Def_Common_MixedShimura_Special
import Definitions.hex_88.hex_0d.Def_Common_MixedShimura_forms
import Definitions.hex_ee.hex_1d.Def_Common_OptimalSubvarieties_Optimal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace Common
namespace MixedShimuraBounds
open Matrix PureShimura MixedShimura
variable {n : ℕ}
variable (D : Datum n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ))

def OptimalWithin (V W : Set (Fin n → ℂ)) : Prop := OptimalSubvarieties.Optimal (MixedShimura.hermitianDomain D μ₀) (MixedShimura.forms D μ₀ Γ) (MixedShimura.Special D μ₀ Γ) V W


