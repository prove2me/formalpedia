-- Prove2me | Definitions.hex_b2.hex_2b.Def_ZilberPinkConjecture_MixedShimuraBounds_CutOutInWeight
-- name    : ZilberPinkConjecture_MixedShimuraBounds_CutOutInWeight
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:03:43.250544+00:00
-- url     : https://prove2.me/theorems/b22b2b02-8859-562a-9022-c1ee89e05cbf
-- title:
--   Cut out by forms of bounded weight, mixed
-- statement:
--   A predicate saying a set is closed with respect to the family of forms of weight at most $\delta$.
-- source:
--   alpo.ge/statements_only, ZilberPinkConjecture.lean:295

import Mathlib
import Definitions.hex_7b.hex_15.Def_Common_OptimalSubvarieties_Closed
import Definitions.hex_bb.hex_b3.Def_ZilberPinkConjecture_MixedShimuraBounds_formsLe

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ZilberPinkConjecture
namespace MixedShimuraBounds
open Matrix
variable {n : ℕ}
variable (D : Common.MixedShimura.Datum n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ))

def CutOutInWeight (δ : ℕ) (V : Set (Fin n → ℂ)) : Prop := Common.OptimalSubvarieties.Closed (Common.MixedShimura.hermitianDomain D μ₀) (formsLe D μ₀ Γ δ) V


