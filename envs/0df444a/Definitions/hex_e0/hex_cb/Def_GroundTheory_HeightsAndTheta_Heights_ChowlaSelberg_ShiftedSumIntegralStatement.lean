-- Prove2me | Definitions.hex_e0.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_ShiftedSumIntegralStatement
-- name    : GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_ShiftedSumIntegralStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T07:59:37.874172+00:00
-- url     : https://prove2.me/theorems/e0cb4e34-160f-5661-93a9-c1b5d32b4a70
-- title:
--   Shifted Sum Integral Statement
-- statement:
--   Definitions and structural lemmas for Shifted Sum Integral Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/ShiftedSumIntegralStatement.lean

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
def ShiftedSumIntegral.Statement : Prop :=
  ∀ (a u s : ℝ), 0 < a → 1 / 2 < s →
    Summable (fun n : ℤ ↦ (((n : ℝ) + u) ^ 2 + a ^ 2) ^ (-s)) ∧
    |∑' n : ℤ, (((n : ℝ) + u) ^ 2 + a ^ 2) ^ (-s) - ∫ t : ℝ, (t ^ 2 + a ^ 2) ^ (-s)| ≤
      a ^ (-2 * s)
end
end GroundTheory.Heights₂.Heights.ChowlaSelberg


