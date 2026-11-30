-- Prove2me | Definitions.hex_5f.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsHookFactorBranch
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsHookFactorBranch
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T11:26:11.231137+00:00
-- url     : https://prove2.me/theorems/5f6d244b-0866-529d-a286-43f2a6aab47e
-- title:
--   Statements Hook Factor Branch
-- statement:
--   Definitions and structural lemmas for Statements Hook Factor Branch, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/StatementsHookFactorBranch.lean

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
noncomputable section
def hookFactor {j : ℕ} (u : Fin j → ℕ) : ℚ :=
  (Matrix.vandermonde fun r => (u r : ℚ)).det / ∏ r, ((u r).factorial : ℚ)
def HookFactorBranch.Statement : Prop :=
  ∀ (j : ℕ) (u : Fin j → ℕ),
    ∑ p, (if 0 < u p ∧ ∀ q, u q ≠ u p - 1 then hookFactor (Function.update u p (u p - 1)) else 0) =
      (∑ r, (u r : ℚ) - ∑ r : Fin j, ((r : ℕ) : ℚ)) * hookFactor u
end
end GroundTheory.Heights₂.Heights.LowerBoundFree


