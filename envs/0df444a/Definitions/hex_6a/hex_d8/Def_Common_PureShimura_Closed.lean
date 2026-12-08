-- Prove2me | Definitions.hex_6a.hex_d8.Def_Common_PureShimura_Closed
-- name    : Common_PureShimura_Closed
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:55:33.384359+00:00
-- url     : https://prove2.me/theorems/6ad8be5a-a452-5d3b-a95f-fe9159c2e972
-- title:
--   Closed subset cut out by forms
-- statement:
--   A subset of the domain is closed when it is the common zero locus of a family of automorphic forms.
-- source:
--   alpo.ge/statements_only, ZilberPinkConjecture.lean:62 (identical copy shared by ZilberPinkConjecture.lean, ZilberPinkHeights.lean)

import Mathlib
import Definitions.hex_ae.hex_d1.Def_Common_PureShimura_IsForm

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

def Closed (W : Set (Fin n → ℝ)) : Prop :=
  ∃ T : Set (FrameMatrix L J₀ → ℂ), (∀ f ∈ T, ∃ k, IsForm L J₀ Γ k f) ∧
    W = {J ∈ hermitianDomain L J₀ | ∀ f ∈ T, ∀ B, IsFrame L J₀ J B → f B = 0}


