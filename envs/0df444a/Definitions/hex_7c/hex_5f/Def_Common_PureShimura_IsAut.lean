-- Prove2me | Definitions.hex_7c.hex_5f.Def_Common_PureShimura_IsAut
-- name    : Common_PureShimura_IsAut
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:50:09.128146+00:00
-- url     : https://prove2.me/theorems/7c5f8492-8759-57af-bb2e-9ae6abe06540
-- title:
--   Automorphism of the Hermitian domain
-- statement:
--   A predicate saying an integer matrix intertwines the adjoint action and maps the Hermitian domain onto itself.
-- source:
--   alpo.ge/statements_only, ZilberPinkConjecture.lean:44 (identical copy shared by ZilberPinkConjecture.lean, ZilberPinkHeights.lean)

import Mathlib
import Definitions.hex_d1.hex_77.Def_Common_PureShimura_arithmeticAction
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

def IsAut (γ : GL (Fin n) ℤ) : Prop :=
  (∀ x, γ.1 * adjointMatrix L ℤ x = adjointMatrix L ℤ (γ.1 *ᵥ x) * γ.1) ∧ arithmeticAction γ '' hermitianDomain L J₀ = hermitianDomain L J₀


