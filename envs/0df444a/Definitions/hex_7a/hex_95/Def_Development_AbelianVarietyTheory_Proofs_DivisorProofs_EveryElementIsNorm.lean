-- Prove2me | Definitions.hex_7a.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EveryElementIsNorm
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EveryElementIsNorm
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T15:02:36.334291+00:00
-- url     : https://prove2.me/theorems/7a957c22-3662-58bc-8648-dce594b6188a
-- title:
--   Every Element Is Norm
-- statement:
--   Definitions and structural lemmas for Every Element Is Norm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EveryElementIsNorm.lean

import Mathlib
import Definitions.hex_6c.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianFrobeniusLift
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


