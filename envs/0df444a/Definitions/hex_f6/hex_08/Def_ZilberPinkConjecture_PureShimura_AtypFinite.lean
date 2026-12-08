-- Prove2me | Definitions.hex_f6.hex_08.Def_ZilberPinkConjecture_PureShimura_AtypFinite
-- name    : ZilberPinkConjecture_PureShimura_AtypFinite
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:07:17.650483+00:00
-- url     : https://prove2.me/theorems/f6081198-567f-5f24-a0c9-6f006bd2949b
-- title:
--   Finiteness of atypical components
-- statement:
--   A predicate saying that for each special $S$ and subvariety $V$ inside it, all atypical components lie in finitely many atypical ones.
-- source:
--   alpo.ge/statements_only, ZilberPinkConjecture.lean:93

import Mathlib
import Definitions.hex_9d.hex_29.Def_ZilberPinkConjecture_PureShimura_Atypical

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ZilberPinkConjecture
namespace PureShimura
open Matrix Complex
variable {n : ℕ} (L : Common.PureShimura.LieLattice n)
variable (J₀ : Fin n → ℝ)
variable (Γ : Subgroup (GL (Fin n) ℤ))

def AtypFinite : Prop :=
  ∀ S V, Common.PureShimura.Special L J₀ Γ S → Common.PureShimura.Subvariety L J₀ Γ V → V ⊆ S → ∃ 𝒬 : Set (Set (Fin n → ℝ)), 𝒬.Finite ∧
    (∀ Q ∈ 𝒬, Atypical L J₀ Γ S V Q) ∧ ∀ W, Atypical L J₀ Γ S V W → ∃ Q ∈ 𝒬, W ⊆ Q


