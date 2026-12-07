-- Prove2me | Definitions.hex_20.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PowerIntegralStatement
-- name    : GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PowerIntegralStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T07:59:29.665872+00:00
-- url     : https://prove2.me/theorems/20d0a59b-e8ba-524d-bf74-d9d75a90936e
-- title:
--   Power Integral Statement
-- statement:
--   Definitions and structural lemmas for Power Integral Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PowerIntegralStatement.lean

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
def PowerIntegral.Statement : Prop :=
  ∀ (a s : ℝ), 0 < a → 1 / 2 < s →
    ∫ t : ℝ, (t ^ 2 + a ^ 2) ^ (-s) =
      √π * Real.Gamma (s - 1 / 2) / Real.Gamma s * a ^ (1 - 2 * s)
end
end GroundTheory.Heights₂.Heights.ChowlaSelberg


