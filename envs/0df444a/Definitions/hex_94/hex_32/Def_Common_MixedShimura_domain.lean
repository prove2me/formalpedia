-- Prove2me | Definitions.hex_94.hex_32.Def_Common_MixedShimura_domain
-- name    : Common_MixedShimura_domain
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:57:09.968696+00:00
-- url     : https://prove2.me/theorems/9432cf02-6792-5483-8e6c-7decfe40e8b2
-- title:
--   Domain attached to a rational subspace, mixed
-- statement:
--   The part of the mixed Hermitian domain lying in the complex span of a rational subspace.
-- source:
--   alpo.ge/statements_only, ZilberPinkConjecture.lean:234 (identical copy shared by ZilberPinkConjecture.lean, ZilberPinkHeights.lean)

import Mathlib
import Definitions.hex_ee.hex_67.Def_Common_MixedShimura_hermitianDomain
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

def domain (U : Submodule ℚ (Fin n → ℚ)) : Set (Fin n → ℂ) :=
  {μ ∈ hermitianDomain D μ₀ | μ ∈ OptimalSubvarieties.spanOver ℂ (U : Set (Fin n → ℚ))}


