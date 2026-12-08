-- Prove2me | Definitions.hex_20.hex_0c.Def_Common_PureShimuraBounds_Index
-- name    : Common_PureShimuraBounds_Index
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:52:07.083255+00:00
-- url     : https://prove2.me/theorems/200c7ee3-5cf6-54db-8044-c883227da3d7
-- title:
--   Subgroup of index at most $s$
-- statement:
--   A predicate saying a subgroup consists of automorphisms and is covered by at most $s$ translates of cosets of the full automorphism group.
-- source:
--   alpo.ge/statements_only, ZilberPinkConjecture.lean:255 (identical copy shared by ZilberPinkConjecture.lean, ZilberPinkHeights.lean)

import Mathlib
import Definitions.hex_58.hex_a2.Def_Common_MixedShimura_Datum
import Definitions.hex_7c.hex_5f.Def_Common_PureShimura_IsAut

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace Common
namespace PureShimuraBounds
open PureShimura MvPolynomial
variable {n : ℕ} (L : LieLattice n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))

def Index (s : ℕ) : Prop := (∀ γ ∈ Γ, IsAut L J₀ γ) ∧
  ∃ T : Finset (GL (Fin n) ℤ), T.card ≤ s ∧ ∀ γ, IsAut L J₀ γ → ∃ t ∈ T, t⁻¹ * γ ∈ Γ


