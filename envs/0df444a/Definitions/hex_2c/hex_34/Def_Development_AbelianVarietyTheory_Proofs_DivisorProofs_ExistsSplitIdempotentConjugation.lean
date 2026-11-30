-- Prove2me | Definitions.hex_2c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitIdempotentConjugation
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitIdempotentConjugation
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T20:31:25.939135+00:00
-- url     : https://prove2.me/theorems/2c3490f9-f483-56e0-9e88-1859b51c819d
-- title:
--   Exists Split Idempotent Conjugation
-- statement:
--   Definitions and structural lemmas for Exists Split Idempotent Conjugation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSplitIdempotentConjugation.lean

import Mathlib
import Definitions.hex_65.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSimR
import Definitions.hex_5c.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.CentTorus GlobalTheory.CentAtP
open scoped TensorProduct Classical
noncomputable section
namespace GlobalTheory.CentAtP
variable {p : ℕ} [Fact p.Prime]
end GlobalTheory.CentAtP


