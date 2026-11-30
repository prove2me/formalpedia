-- Prove2me | Definitions.hex_83.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformizerSeparableReduction
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformizerSeparableReduction
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T10:34:34.372876+00:00
-- url     : https://prove2.me/theorems/831a0f5c-0bfe-5664-b458-fef8fb07220e
-- title:
--   Exists Uniformizer Separable Reduction
-- statement:
--   Definitions and structural lemmas for Exists Uniformizer Separable Reduction, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniformizerSeparableReduction.lean

import Mathlib
import Definitions.hex_82.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TensorProductAction
import Definitions.hex_64.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyEqQuotientCharpolyPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct nonZeroDivisors
open Polynomial
namespace GlobalTheory.UnramifiedGenerator
open IsLocalRing
end GlobalTheory.UnramifiedGenerator


