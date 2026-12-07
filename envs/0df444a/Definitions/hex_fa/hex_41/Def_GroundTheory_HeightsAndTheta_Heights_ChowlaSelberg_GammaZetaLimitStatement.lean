-- Prove2me | Definitions.hex_fa.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_GammaZetaLimitStatement
-- name    : GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_GammaZetaLimitStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:00:11.904888+00:00
-- url     : https://prove2.me/theorems/fa41df5c-0841-5d8e-b309-372235bd6346
-- title:
--   Gamma Zeta Limit Statement
-- statement:
--   Definitions and structural lemmas for Gamma Zeta Limit Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/GammaZetaLimitStatement.lean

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
def GammaZetaLimit.Statement : Prop :=
  ∀ y : ℝ, 0 < y →
    Tendsto (fun s : ℝ ↦ 2 * (√π * Real.Gamma (s - 1 / 2) / Real.Gamma s) * y ^ (1 - s) *
        (∑' m : ℕ, 1 / ((m + 1 : ℝ) ^ (2 * s - 1))) - π / (s - 1)) (𝓝[>] 1)
      (𝓝 (2 * π * (Real.eulerMascheroniConstant - Real.log 2) - π * Real.log y))
end
end GroundTheory.Heights₂.Heights.ChowlaSelberg


