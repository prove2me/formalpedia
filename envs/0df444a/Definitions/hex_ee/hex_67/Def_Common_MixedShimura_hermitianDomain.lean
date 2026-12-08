-- Prove2me | Definitions.hex_ee.hex_67.Def_Common_MixedShimura_hermitianDomain
-- name    : Common_MixedShimura_hermitianDomain
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:55:18.788276+00:00
-- url     : https://prove2.me/theorems/ee67d8ef-845a-50ca-805a-860b2877181e
-- title:
--   Hermitian domain of a mixed datum
-- statement:
--   The connected component of the mixed period points containing a base point.
-- source:
--   alpo.ge/statements_only, ZilberPinkConjecture.lean:198 (identical copy shared by ZilberPinkConjecture.lean, ZilberPinkHeights.lean)

import Mathlib
import Definitions.hex_21.hex_fd.Def_Common_MixedShimura_periodPoints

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

def hermitianDomain : Set (Fin n → ℂ) := connectedComponentIn (periodPoints D) μ₀


