-- Prove2me | Definitions.hex_9e.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagIntMuOne
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagIntMuOne
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T11:34:26.534129+00:00
-- url     : https://prove2.me/theorems/9eee064c-29a1-5065-bfd2-f5c90bd741f5
-- title:
--   Statements Flag Int Mu One
-- statement:
--   Definitions and structural lemmas for Statements Flag Int Mu One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/StatementsFlagIntMuOne.lean

import Mathlib
import Definitions.hex_a1.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_PermFinTwoUniv
import Definitions.hex_ef.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsGrassProdGeomDeg
import Theorems.hex_d3.hex_86.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_Jint_line_8a43ca352fca
import Theorems.hex_97.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_dimN_line_500fcd94b89b
import Theorems.hex_ae.hex_ce.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_vandBlocks_line_0cdaf03e7255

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
def FlagIntMuOne.Statement : Prop :=
  ∀ (N j : ℕ), j ≤ N →
    flagInt Unit N (muPoly Unit N j ^ (j * (N - j)) * monomial (rhoBlock Unit N j) 1) =
      (-1) ^ (j * (N - j)) * grassDeg j (N - j)
example : (1 : ℕ) ≤ 2 := by norm_num
example : flagInt Unit 2 (muPoly Unit 2 1 ^ (1 * (2 - 1)) * monomial (rhoBlock Unit 2 1) 1) =
    (-1) ^ (1 * (2 - 1)) * grassDeg 1 (2 - 1) := by
  have hrho : rhoBlock Unit 2 1 = 0 := by
    ext ⟨u, i⟩
    fin_cases i <;> simp [rhoBlock]
  have h := Jint_line 1
  unfold Jint fib at h
  rw [vandBlocks_line, map_one, one_mul, dimN_line] at h
  rw [hrho, show (1 * (2 - 1) : ℕ) = 1 from rfl, monomial_zero', C_1, h]
  simp [grassDeg]
end GroundTheory.Heights₂.Heights.LowerBoundFree


