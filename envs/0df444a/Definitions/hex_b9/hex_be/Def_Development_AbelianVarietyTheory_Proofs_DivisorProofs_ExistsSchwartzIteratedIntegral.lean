-- Prove2me | Definitions.hex_b9.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSchwartzIteratedIntegral
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSchwartzIteratedIntegral
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T09:49:05.430955+00:00
-- url     : https://prove2.me/theorems/b9bec134-e0fb-4cb3-8069-ff7367365399
-- title:
--   Exists Schwartz Iterated Integral
-- statement:
--   Definitions and structural lemmas for Exists Schwartz Iterated Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSchwartzIteratedIntegral.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
namespace GlobalTheory.ConeSch
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
end GlobalTheory.ConeSch


