-- Prove2me | Definitions.hex_02.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_CotangentSumStatement
-- name    : GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_CotangentSumStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T07:59:34.987486+00:00
-- url     : https://prove2.me/theorems/02a1022f-39ef-5716-a244-060f1ae266e4
-- title:
--   Cotangent Sum Statement
-- statement:
--   Definitions and structural lemmas for Cotangent Sum Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/CotangentSumStatement.lean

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
def CotangentSum.Statement : Prop :=
  ∀ (a u : ℝ), 0 < a →
    ∑' n : ℤ, (((n : ℝ) + u) ^ 2 + a ^ 2) ^ (-1 : ℝ) =
      π / a * (1 + 2 * (∑' k : ℕ,
        Complex.exp (2 * π * Complex.I * ((u : ℂ) + (a : ℂ) * Complex.I)) ^ (k + 1)).re)
end
end GroundTheory.Heights₂.Heights.ChowlaSelberg


