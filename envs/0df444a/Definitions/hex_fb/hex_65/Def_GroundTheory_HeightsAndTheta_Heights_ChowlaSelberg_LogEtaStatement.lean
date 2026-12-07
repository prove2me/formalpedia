-- Prove2me | Definitions.hex_fb.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_LogEtaStatement
-- name    : GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_LogEtaStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:41.636197+00:00
-- url     : https://prove2.me/theorems/fb65523d-370c-57c1-91a9-6e592f9d7dff
-- title:
--   Log Eta Statement
-- statement:
--   Definitions and structural lemmas for Log Eta Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/LogEtaStatement.lean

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
def LogEta.Statement : Prop :=
  ∀ τ : ℍ, HasSum (fun m : ℕ ↦ (1 / (m + 1 : ℝ)) *
      (∑' k : ℕ, Complex.exp (2 * π * Complex.I * (τ : ℂ)) ^ ((m + 1) * (k + 1))).re)
    (-(π * τ.im / 12) - Real.log ‖η (τ : ℂ)‖)
end
end GroundTheory.Heights₂.Heights.ChowlaSelberg


