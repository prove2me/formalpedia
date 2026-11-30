-- Prove2me | Definitions.hex_d1.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousOnCoordsOfLinearIndependent
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousOnCoordsOfLinearIndependent
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T09:34:05.299162+00:00
-- url     : https://prove2.me/theorems/d1b5da14-6458-558f-9629-961c8220ac9d
-- title:
--   Continuous On Coords Of Linear Independent
-- statement:
--   Definitions and structural lemmas for Continuous On Coords Of Linear Independent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousOnCoordsOfLinearIndependent.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
namespace GlobalTheory
open Matrix
noncomputable def realDotC {g : ℕ} (u w : Fin g → ℂ) : ℝ :=
  ∑ k, ((u k).re * (w k).re + (u k).im * (w k).im)
end GlobalTheory


