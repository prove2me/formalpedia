-- Prove2me | Definitions.hex_b4.hex_d0.Def_ZilberPinkHeights_PureShimuraBounds_CutOutOverField
-- name    : ZilberPinkHeights_PureShimuraBounds_CutOutOverField
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:57:02.446567+00:00
-- url     : https://prove2.me/theorems/b4d0f80f-0407-53a0-a403-4b1c0d533ed0
-- title:
--   Cut out over a field
-- statement:
--   A predicate saying a set is the zero locus in the domain of polynomials of degree at most $\delta$ with coefficients in a given set $K$, evaluated on the cone.
-- source:
--   alpo.ge/statements_only, ZilberPinkHeights.lean:231

import Mathlib
import Definitions.hex_0d.hex_3a.Def_ZilberPinkHeights_PureShimuraBounds_cone

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ZilberPinkHeights
namespace PureShimuraBounds
open MvPolynomial
variable {n : ℕ} (L : Common.PureShimura.LieLattice n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))
variable {r : ℕ} (θ : Fin r → Common.PureShimura.FrameMatrix L J₀ → ℂ)

def CutOutOverField (K : Set ℂ) (δ : ℝ) (V : Set (Fin n → ℝ)) : Prop :=
  ∃ 𝒢 : Set (MvPolynomial (Fin r) ℂ), (∀ P ∈ 𝒢, (P.totalDegree : ℝ) ≤ δ ∧ ∀ m, P.coeff m ∈ K) ∧
    V = {J ∈ Common.PureShimura.hermitianDomain L J₀ | ∀ P ∈ 𝒢, ∀ x ∈ cone L J₀ θ {J}, eval x P = 0}


