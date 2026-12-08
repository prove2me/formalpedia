-- Prove2me | Definitions.hex_31.hex_04.Def_ZilberPinkHeights_PureShimuraBounds_FinitelyGeneratedOfDegree
-- name    : ZilberPinkHeights_PureShimuraBounds_FinitelyGeneratedOfDegree
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:55:14.012994+00:00
-- url     : https://prove2.me/theorems/31044091-6dd0-53af-8fd1-6c9db6927bab
-- title:
--   Finitely generated field of bounded degree
-- statement:
--   A predicate saying a subfield of $\mathbb C$ is a finite extension of degree at most $D$ of a purely transcendental subfield over $\mathbb Q$.
-- source:
--   alpo.ge/statements_only, ZilberPinkHeights.lean:235

import Mathlib
import Definitions.hex_1e.hex_43.Def_Common_MixedShimura_FrameMatrix
import Definitions.hex_09.hex_2d.Def_Common_PureShimura_FrameMatrix

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ZilberPinkHeights
namespace PureShimuraBounds
open MvPolynomial
variable {n : ℕ} (L : Common.PureShimura.LieLattice n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))
variable {r : ℕ} (θ : Fin r → Common.PureShimura.FrameMatrix L J₀ → ℂ)

def FinitelyGeneratedOfDegree (D : ℕ) (K : IntermediateField ℚ ℂ) : Prop :=
  ∃ (m : ℕ) (t : Fin m → ℂ) (K₀ : IntermediateField (IntermediateField.adjoin ℚ (Set.range t)) ℂ),
    AlgebraicIndependent ℚ t ∧ FiniteDimensional (IntermediateField.adjoin ℚ (Set.range t)) K₀ ∧
      Module.finrank (IntermediateField.adjoin ℚ (Set.range t)) K₀ ≤ D ∧ K₀.restrictScalars ℚ = K


