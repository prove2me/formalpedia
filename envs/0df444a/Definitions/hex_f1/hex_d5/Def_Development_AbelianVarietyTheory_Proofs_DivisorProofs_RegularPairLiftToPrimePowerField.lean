-- Prove2me | Definitions.hex_f1.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularPairLiftToPrimePowerField
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularPairLiftToPrimePowerField
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T12:15:57.158864+00:00
-- url     : https://prove2.me/theorems/f1d56fa5-9874-5adf-871e-7529789232b9
-- title:
--   Regular Pair Lift To Prime Power Field
-- statement:
--   Definitions and structural lemmas for Regular Pair Lift To Prime Power Field, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RegularPairLiftToPrimePowerField.lean

import Mathlib
import Definitions.hex_c7.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlphaKernelDerivativeVanishes
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical


