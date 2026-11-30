-- Prove2me | Definitions.hex_ef.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagIntMuProd
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagIntMuProd
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T11:24:30.209129+00:00
-- url     : https://prove2.me/theorems/ef71da2e-60da-5c8c-8bcf-8ca9de46c008
-- title:
--   Statements Flag Int Mu Prod
-- statement:
--   Definitions and structural lemmas for Statements Flag Int Mu Prod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/StatementsFlagIntMuProd.lean

import Mathlib
import Definitions.hex_a1.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_PermFinTwoUniv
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
def FlagIntMuProd.Statement : Prop :=
  ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ), j ≤ N →
    flagInt Ψ N (muPoly Ψ N j ^ dimN Ψ N j * monomial (rhoBlock Ψ N j) 1) =
      ((dimN Ψ N j).factorial : ℚ) / ((j * (N - j)).factorial : ℚ) ^ Fintype.card Ψ *
        flagInt Unit N (muPoly Unit N j ^ (j * (N - j)) * monomial (rhoBlock Unit N j) 1) ^ Fintype.card Ψ
example : (1 : ℕ) ≤ 2 := by norm_num
end GroundTheory.Heights₂.Heights.LowerBoundFree


