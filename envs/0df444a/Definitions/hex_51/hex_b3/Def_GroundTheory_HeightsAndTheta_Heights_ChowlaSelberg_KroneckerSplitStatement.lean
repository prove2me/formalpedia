-- Prove2me | Definitions.hex_51.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_KroneckerSplitStatement
-- name    : GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_KroneckerSplitStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T07:59:48.329999+00:00
-- url     : https://prove2.me/theorems/51b307a4-e296-551f-b9b1-55a538b9d2da
-- title:
--   Kronecker Split Statement
-- statement:
--   Definitions and structural lemmas for Kronecker Split Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/KroneckerSplitStatement.lean

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.ChowlaSelberg
open Filter Topology
open scoped Real UpperHalfPlane ModularForm
noncomputable section
def KroneckerSplit.Statement : Prop :=
  ∀ (τ : ℍ) (s : ℝ), 1 < s →
    kroneckerSum τ s =
      2 * τ.im ^ s * ∑' n : ℕ, 1 / ((n + 1 : ℝ) ^ (2 * s)) +
      2 * ∑' m : ℕ, τ.im ^ s * ∑' n : ℤ,
        (((n : ℝ) + (m + 1) * τ.re) ^ 2 + ((m + 1) * τ.im) ^ 2) ^ (-s)
end
end GroundTheory.Heights₂.Heights.ChowlaSelberg


