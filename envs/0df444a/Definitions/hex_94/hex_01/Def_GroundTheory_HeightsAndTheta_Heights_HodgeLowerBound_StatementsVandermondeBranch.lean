-- Prove2me | Definitions.hex_94.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsVandermondeBranch
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsVandermondeBranch
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T11:32:47.288864+00:00
-- url     : https://prove2.me/theorems/94016d9a-fefe-5114-a151-6c54378613df
-- title:
--   Statements Vandermonde Branch
-- statement:
--   Definitions and structural lemmas for Statements Vandermonde Branch, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/StatementsVandermondeBranch.lean

import Mathlib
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
def VandermondeBranch.Statement : Prop :=
  ∀ (j : ℕ) (v : Fin j → ℚ),
    ∑ a, v a * (Matrix.vandermonde (Function.update v a (v a - 1))).det =
      (∑ a, v a - ∑ a : Fin j, ((a : ℕ) : ℚ)) * (Matrix.vandermonde v).det
end GroundTheory.Heights₂.Heights.LowerBoundFree


