-- Prove2me | Definitions.hex_d5.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntProjection
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntProjection
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T11:45:36.790532+00:00
-- url     : https://prove2.me/theorems/d5b5d817-ef0d-5a6e-8794-c0f1dd4582e6
-- title:
--   PFlag Int Projection
-- statement:
--   Definitions and structural lemmas for PFlag Int Projection, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagIntProjection.lean

import Mathlib
import Definitions.hex_22.hex_3e.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagIntProjection
import Definitions.hex_19.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsBlockAltUnique
import Definitions.hex_16.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagIntMuDegree
import Definitions.hex_ef.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagIntMuProd
import Definitions.hex_9e.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagIntMuOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial Equiv
namespace FlagIntProjection
variable (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ)
variable (j : ℕ)
def flagIntMul (Q : RootPoly Ψ N) : RootPoly Ψ N →ₗ[ℚ] ℚ where
  toFun P := flagInt Ψ N (Q * P)
  map_add' P P' := by
    simp only [flagInt, antisym, mul_add, map_add, smul_add, Finset.sum_add_distrib, coeff_add]
  map_smul' c P := by
    simp only [flagInt, antisym, mul_smul_comm, map_smul, smul_comm _ c, ← Finset.smul_sum, coeff_smul,
      smul_eq_mul, RingHom.id_apply]
end FlagIntProjection
end GroundTheory.Heights₂.Heights.LowerBoundFree


