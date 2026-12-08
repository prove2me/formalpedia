-- Prove2me | Definitions.hex_68.hex_b4.Def_ZilberPinkConjecture_PureShimuraBounds_CutOutInWeight
-- name    : ZilberPinkConjecture_PureShimuraBounds_CutOutInWeight
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:55:25.279323+00:00
-- url     : https://prove2.me/theorems/68b4dc04-d214-5b00-88df-0111bf23697a
-- title:
--   Cut out by forms of bounded weight
-- statement:
--   A predicate saying a set is cut out by automorphic forms of weight at most $\delta$.
-- source:
--   alpo.ge/statements_only, ZilberPinkConjecture.lean:260

import Mathlib
import Definitions.hex_58.hex_a2.Def_Common_MixedShimura_Datum
import Definitions.hex_ae.hex_d1.Def_Common_PureShimura_IsForm

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ZilberPinkConjecture
namespace PureShimuraBounds
open MvPolynomial
variable {n : ℕ} (L : Common.PureShimura.LieLattice n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))

def CutOutInWeight (δ : ℕ) (V : Set (Fin n → ℝ)) : Prop :=
  ∃ T : Set (Common.PureShimura.FrameMatrix L J₀ → ℂ), (∀ f ∈ T, ∃ k ≤ δ, Common.PureShimura.IsForm L J₀ Γ k f) ∧
    V = {J ∈ Common.PureShimura.hermitianDomain L J₀ | ∀ f ∈ T, ∀ B, Common.PureShimura.IsFrame L J₀ J B → f B = 0}


