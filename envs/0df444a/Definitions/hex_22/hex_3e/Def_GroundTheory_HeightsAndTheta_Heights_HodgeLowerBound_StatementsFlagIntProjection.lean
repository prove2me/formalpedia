-- Prove2me | Definitions.hex_22.hex_3e.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagIntProjection
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagIntProjection
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T11:34:06.893562+00:00
-- url     : https://prove2.me/theorems/223e0691-6ce9-51cf-83cf-d3f96e83109b
-- title:
--   Statements Flag Int Projection
-- statement:
--   Definitions and structural lemmas for Statements Flag Int Projection, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/StatementsFlagIntProjection.lean

import Mathlib
import Definitions.hex_a1.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_PermFinTwoUniv
import Definitions.hex_ef.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsGrassProdGeomDeg
import Theorems.hex_d3.hex_86.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_Jint_line_8a43ca352fca
import Theorems.hex_97.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_dimN_line_500fcd94b89b
import Theorems.hex_85.hex_75.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_fdeg_line_a7beef4d3cda

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial
def FlagIntProjection.Statement : Prop :=
  ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ), j ≤ N → ∀ P : RootPoly Ψ N,
    flagInt Ψ N (muPoly Ψ N j ^ dimN Ψ N j * P) =
      (-1) ^ dimN Ψ N j * grassProdDeg (Fintype.card Ψ) j (N - j) * blockInt Ψ N j P
example : (1 : ℕ) ≤ 2 := by norm_num
example : flagInt Unit 2 (muPoly Unit 2 1 ^ dimN Unit 2 1 * vandBlocks Unit 2 1) =
    (-1) ^ dimN Unit 2 1 * grassProdDeg (Fintype.card Unit) 1 (2 - 1) * blockInt Unit 2 1 (vandBlocks Unit 2 1) := by
  have h := Jint_line 1
  unfold Jint fib at h
  rw [map_one, one_mul] at h
  rw [h, ← fdeg, fdeg_line, dimN_line]
  simp [grassProdDeg, grassDeg]
end GroundTheory.Heights₂.Heights.LowerBoundFree


