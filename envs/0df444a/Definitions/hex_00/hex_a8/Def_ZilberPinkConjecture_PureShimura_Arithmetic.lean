-- Prove2me | Definitions.hex_00.hex_a8.Def_ZilberPinkConjecture_PureShimura_Arithmetic
-- name    : ZilberPinkConjecture_PureShimura_Arithmetic
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:52:04.176201+00:00
-- url     : https://prove2.me/theorems/00a86d78-d172-543f-aaa5-dea53b6a1920
-- title:
--   Arithmetic subgroup
-- statement:
--   A predicate saying a subgroup of $GL_n(\mathbb Z)$ consists of automorphisms and has finite index in the group of all automorphisms, via a finite set of coset representatives.
-- source:
--   alpo.ge/statements_only, ZilberPinkConjecture.lean:47

import Mathlib
import Definitions.hex_7c.hex_5f.Def_Common_PureShimura_IsAut

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ZilberPinkConjecture
namespace PureShimura
open Matrix Complex
variable {n : ℕ} (L : Common.PureShimura.LieLattice n)
variable (J₀ : Fin n → ℝ)

def Arithmetic (Γ : Subgroup (GL (Fin n) ℤ)) : Prop :=
  (∀ γ ∈ Γ, Common.PureShimura.IsAut L J₀ γ) ∧ ∃ T : Set (GL (Fin n) ℤ), T.Finite ∧
    ∀ γ, Common.PureShimura.IsAut L J₀ γ → ∃ t ∈ T, t⁻¹ * γ ∈ Γ


