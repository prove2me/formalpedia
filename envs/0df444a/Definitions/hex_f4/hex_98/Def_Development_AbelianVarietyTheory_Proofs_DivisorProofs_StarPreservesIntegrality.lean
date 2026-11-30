-- Prove2me | Definitions.hex_f4.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StarPreservesIntegrality
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_StarPreservesIntegrality
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T19:13:04.25513+00:00
-- url     : https://prove2.me/theorems/f498030a-fa01-5362-838f-43bdbb0d78b8
-- title:
--   Star Preserves Integrality
-- statement:
--   Definitions and structural lemmas for Star Preserves Integrality, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StarPreservesIntegrality.lean

import Mathlib
import Definitions.hex_8a.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteCovolumeUnimodular
import Mathlib
import Definitions.hex_c6.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvMemIntV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.OrbFinAf
open scoped TensorProduct Classical


