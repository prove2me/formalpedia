-- Prove2me | Definitions.hex_d3.hex_2c.Def_SYK_Analysis_Matrix_SingularValues
-- name    : SYK_Analysis_Matrix_SingularValues
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T12:31:18.543418+00:00
-- url     : https://prove2.me/theorems/d32cc1d6-ac14-5720-a717-701fd157521e
-- title:
--   Singular Values
-- statement:
--   Definitions and structural lemmas for Singular Values, from Yoshinori Kamijima, Shuta Nakajima, Ryoichiro Noda, Kôhei Sasaya (TokyoProbabilityGroup/SYK_CLT; see pinned Apache-2.0 LICENSE and README.md)'s pinned Central limit theorem for the high-temperature SYK model development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Analysis/Matrix/SingularValues.lean

module
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
set_option autoImplicit true
@[expose] public section
public section
@[expose] section
set_option autoImplicit false
noncomputable section
namespace SYK.MatrixAnalysis
section InfrastructureA
open scoped InnerProductSpace
section
variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
end
end InfrastructureA
section InfrastructureB
open scoped InnerProductSpace
section
variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
noncomputable def wv (T : E →ₗ[𝕜] E) (a : Fin (Module.finrank 𝕜 E)) : E :=
  (((T.singularValues a)⁻¹ : ℝ) : 𝕜) • T (T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl a)
end
end InfrastructureB
section InfrastructureC
open Finset
section
end
end InfrastructureC
section InfrastructureD
open scoped InnerProductSpace
open Finset
section
variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
set_option quotPrecheck false in
local notation "bas" T => (LinearMap.isSymmetric_adjoint_comp_self T).eigenvectorBasis rfl
end
end InfrastructureD
section InfrastructureE
open scoped InnerProductSpace
open Finset
section
variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
set_option quotPrecheck false in
local notation "bas" T => (LinearMap.isSymmetric_adjoint_comp_self T).eigenvectorBasis rfl
noncomputable def kyFan (X : E →ₗ[𝕜] E) (k : ℕ) : E →ₗ[𝕜] E :=
  ∑ a : Fin (Module.finrank 𝕜 E),
    if (a : ℕ) < k then (innerₛₗ 𝕜 (wv X a)).smulRight ((bas X) a) else 0
end
end InfrastructureE
section InfrastructureF
open scoped InnerProductSpace
open Finset
section
variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
end
section MatrixEigenbasis
variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
end MatrixEigenbasis
end InfrastructureF
end SYK.MatrixAnalysis


