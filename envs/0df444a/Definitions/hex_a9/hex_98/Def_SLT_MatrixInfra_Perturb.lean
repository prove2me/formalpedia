-- Prove2me | Definitions.hex_a9.hex_98.Def_SLT_MatrixInfra_Perturb
-- name    : SLT_MatrixInfra_Perturb
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T13:24:36.98764+00:00
-- url     : https://prove2.me/theorems/a99883c3-5611-5c36-a4c0-dba408b22475
-- title:
--   Perturb
-- statement:
--   Definitions and structural lemmas for Perturb, from Yuanhe Zhang, Jason D. Lee, Fanghui Liu and contributors (YuanheZ/lean-stat-learning-theory; see pinned Apache-2.0 LICENSE and source headers)'s pinned Statistical learning theory in Lean 4 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Perturb.lean

import Definitions.hex_69.hex_85.Def_SLT_MatrixInfra_EYM
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
set_option autoImplicit false
open Module
noncomputable section
namespace Set
def SeparatedBy (δ : ℝ) (I J : Set ℝ) : Prop :=
  ∀ ⦃x : ℝ⦄, x ∈ I → ∀ ⦃y : ℝ⦄, y ∈ J → δ ≤ |x - y|
end Set
namespace LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
variable [FiniteDimensional 𝕜 E]
variable [FiniteDimensional 𝕜 F]
section RealAngle
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
end RealAngle
namespace IsSymmetric
variable {A B : E →ₗ[𝕜] E}
noncomputable def spectralSubspace {n : ℕ} (hA : A.IsSymmetric)
    (hn : finrank 𝕜 E = n) (I : Set ℝ) : Submodule 𝕜 E :=
  Submodule.span 𝕜
    (Set.range fun i : { i : Fin n // hA.eigenvalues hn i ∈ I } =>
      hA.eigenvectorBasis hn i)
noncomputable def spectralProjection {n : ℕ} (hA : A.IsSymmetric)
    (hn : finrank 𝕜 E = n) (I : Set ℝ) : E →ₗ[𝕜] E :=
  ((hA.spectralSubspace hn I).starProjection : E →L[𝕜] E)
section RealDavisKahan
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {A0 B0 : V →ₗ[ℝ] V}
end RealDavisKahan
end IsSymmetric
end LinearMap


