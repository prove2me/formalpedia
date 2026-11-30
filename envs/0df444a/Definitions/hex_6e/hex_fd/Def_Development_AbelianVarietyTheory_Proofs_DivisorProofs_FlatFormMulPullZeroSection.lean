-- Prove2me | Definitions.hex_6e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormMulPullZeroSection
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormMulPullZeroSection
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T10:25:58.619501+00:00
-- url     : https://prove2.me/theorems/6efdedfa-637d-5adc-a7d7-bc9e4aa73834
-- title:
--   Flat Form Mul Pull Zero Section
-- statement:
--   Definitions and structural lemmas for Flat Form Mul Pull Zero Section, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatFormMulPullZeroSection.lean

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
namespace GlobalTheory.Proof.flat_form_mul_pull_zero_section
variable {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
end GlobalTheory.Proof.flat_form_mul_pull_zero_section


