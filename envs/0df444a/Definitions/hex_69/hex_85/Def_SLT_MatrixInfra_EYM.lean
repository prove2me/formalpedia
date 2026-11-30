-- Prove2me | Definitions.hex_69.hex_85.Def_SLT_MatrixInfra_EYM
-- name    : SLT_MatrixInfra_EYM
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T13:11:35.730922+00:00
-- url     : https://prove2.me/theorems/6985107a-d5fe-5a6a-8bf9-db38f1555e82
-- title:
--   EYM
-- statement:
--   Definitions and structural lemmas for EYM, from Yuanhe Zhang, Jason D. Lee, Fanghui Liu and contributors (YuanheZ/lean-stat-learning-theory; see pinned Apache-2.0 LICENSE and source headers)'s pinned Statistical learning theory in Lean 4 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/EYM.lean

import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
set_option autoImplicit false
open Module
noncomputable section
namespace LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
namespace IsSymmetric
variable {S : E →ₗ[𝕜] E}
end IsSymmetric
noncomputable def eckartYoungMirskyApproximant
    (T : E →ₗ[𝕜] F) {n k : ℕ} (hn : finrank 𝕜 E = n) (hk : k ≤ n) : E →ₗ[𝕜] F :=
  let L : Submodule 𝕜 E := T.isSymmetric_adjoint_comp_self.leadingEigenSubspace hn hk
  haveI : CompleteSpace L := FiniteDimensional.complete 𝕜 L
  T.comp ((L.starProjection : E →L[𝕜] E) : E →ₗ[𝕜] E)
end LinearMap
namespace Matrix
variable {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι] [Fintype κ] [DecidableEq κ]
end Matrix


