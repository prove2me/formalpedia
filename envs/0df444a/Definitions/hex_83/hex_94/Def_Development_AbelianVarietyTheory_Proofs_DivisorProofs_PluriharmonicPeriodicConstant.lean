-- Prove2me | Definitions.hex_83.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PluriharmonicPeriodicConstant
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PluriharmonicPeriodicConstant
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T10:29:05.588961+00:00
-- url     : https://prove2.me/theorems/83949d2e-ca84-4811-a8b0-f1618b413ed6
-- title:
--   Pluriharmonic Periodic Constant
-- statement:
--   Definitions and structural lemmas for Pluriharmonic Periodic Constant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PluriharmonicPeriodicConstant.lean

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
namespace GlobalTheory
end GlobalTheory


