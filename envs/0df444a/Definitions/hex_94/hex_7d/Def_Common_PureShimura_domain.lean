-- Prove2me | Definitions.hex_94.hex_7d.Def_Common_PureShimura_domain
-- name    : Common_PureShimura_domain
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:50:10.717994+00:00
-- url     : https://prove2.me/theorems/947d6eb1-dc6d-5de4-aede-d7150d4efd8c
-- title:
--   Domain attached to a rational subspace
-- statement:
--   The part of the Hermitian domain lying in the real span of a given rational subspace.
-- source:
--   alpo.ge/statements_only, ZilberPinkConjecture.lean:75 (identical copy shared by ZilberPinkConjecture.lean, ZilberPinkHeights.lean)

import Mathlib
import Definitions.hex_1a.hex_34.Def_Common_PureShimura_hermitianDomain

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

def domain (U : Submodule ℚ (Fin n → ℚ)) : Set (Fin n → ℝ) :=
  {J ∈ hermitianDomain L J₀ | J ∈ Submodule.span ℝ ((fun (x : Fin n → ℚ) (i : Fin n) => (x i : ℝ)) '' (U : Set (Fin n → ℚ)))}


