-- Prove2me | Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
-- name    : SLT_MatrixInfra_CourantFischer
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T13:10:01.831418+00:00
-- url     : https://prove2.me/theorems/7e6fe067-9802-541f-ac89-519559a3a6a8
-- title:
--   Courant Fischer
-- statement:
--   Definitions and structural lemmas for Courant Fischer, from Yuanhe Zhang, Jason D. Lee, Fanghui Liu and contributors (YuanheZ/lean-stat-learning-theory; see pinned Apache-2.0 LICENSE and source headers)'s pinned Statistical learning theory in Lean 4 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
set_option autoImplicit false
open Module
noncomputable section
namespace Submodule
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [FiniteDimensional 𝕜 E]
end Submodule
namespace LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
noncomputable def rayleighQuotient (T : E →ₗ[𝕜] E) (x : E) : ℝ :=
  RCLike.re (inner 𝕜 (T x) x) / ‖x‖ ^ 2
noncomputable def minRayleighQuotientOn (T : E →ₗ[𝕜] E) (U : Submodule 𝕜 E) : ℝ :=
  ⨅ x : { x : U // (x : E) ≠ 0 }, rayleighQuotient T x
noncomputable def maxRayleighQuotientOn (T : E →ₗ[𝕜] E) (U : Submodule 𝕜 E) : ℝ :=
  ⨆ x : { x : U // (x : E) ≠ 0 }, rayleighQuotient T x
noncomputable def courantFischerMaxMin (T : E →ₗ[𝕜] E) (k : ℕ) : ℝ :=
  ⨆ U : { U : Submodule 𝕜 E // finrank 𝕜 U = k }, minRayleighQuotientOn T U
noncomputable def courantFischerMinMax (T : E →ₗ[𝕜] E) (k : ℕ) : ℝ :=
  ⨅ U : { U : Submodule 𝕜 E // finrank 𝕜 U = k }, maxRayleighQuotientOn T U
noncomputable def singularQuotient (T : E →ₗ[𝕜] F) (x : E) : ℝ :=
  ‖T x‖ / ‖x‖
noncomputable def minSingularQuotientOn (T : E →ₗ[𝕜] F) (U : Submodule 𝕜 E) : ℝ :=
  ⨅ x : { x : U // (x : E) ≠ 0 }, singularQuotient T x
noncomputable def maxSingularQuotientOn (T : E →ₗ[𝕜] F) (U : Submodule 𝕜 E) : ℝ :=
  ⨆ x : { x : U // (x : E) ≠ 0 }, singularQuotient T x
noncomputable def singularCourantFischerMaxMin (T : E →ₗ[𝕜] F) (k : ℕ) : ℝ :=
  ⨆ U : { U : Submodule 𝕜 E // finrank 𝕜 U = k }, minSingularQuotientOn T U
noncomputable def singularCourantFischerMinMax (T : E →ₗ[𝕜] F) (k : ℕ) : ℝ :=
  ⨅ U : { U : Submodule 𝕜 E // finrank 𝕜 U = k }, maxSingularQuotientOn T U
namespace IsSymmetric
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [FiniteDimensional 𝕜 E] {T : E →ₗ[𝕜] E}
local notation "⟪" x ", " y "⟫" => inner 𝕜 x y
noncomputable def leadingEigenSubspace {n k : ℕ} (hT : T.IsSymmetric)
    (hn : Module.finrank 𝕜 E = n) (hk : k ≤ n) : Submodule 𝕜 E :=
  Submodule.span 𝕜
    (Set.range fun i : Fin k => hT.eigenvectorBasis hn (Fin.castLE hk i))
noncomputable def trailingEigenSubspace {n : ℕ} (hT : T.IsSymmetric)
    (hn : Module.finrank 𝕜 E = n) (i : Fin n) : Submodule 𝕜 E :=
  Submodule.span 𝕜
    (Set.range fun j : Fin (n - i.1) =>
      hT.eigenvectorBasis hn (Fin.natAdd_castLEEmb (Nat.sub_le n i.1) j))
end IsSymmetric
end LinearMap
namespace Matrix
variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
end Matrix


