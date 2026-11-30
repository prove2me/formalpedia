-- Prove2me | Definitions.hex_77.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftAllPreservesDegreeAndRegularity
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftAllPreservesDegreeAndRegularity
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T12:58:53.618899+00:00
-- url     : https://prove2.me/theorems/778803a4-8fe5-4702-9ca7-b98a9b67fe08
-- title:
--   Lift All Preserves Degree And Regularity
-- statement:
--   Definitions and structural lemmas for Lift All Preserves Degree And Regularity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftAllPreservesDegreeAndRegularity.lean

import Mathlib
import Definitions.hex_b1.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFormalGermOpenAffine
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


