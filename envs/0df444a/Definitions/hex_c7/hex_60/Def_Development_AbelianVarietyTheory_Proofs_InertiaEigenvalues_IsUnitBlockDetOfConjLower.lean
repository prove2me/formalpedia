-- Prove2me | Definitions.hex_c7.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnitBlockDetOfConjLower
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnitBlockDetOfConjLower
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T01:25:41.63307+00:00
-- url     : https://prove2.me/theorems/c76032d5-f053-50c0-827b-801c2126bb9e
-- title:
--   Is Unit Block Det Of Conj Lower
-- statement:
--   Definitions and structural lemmas for Is Unit Block Det Of Conj Lower, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsUnitBlockDetOfConjLower.lean

import Mathlib
import Definitions.hex_5c.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LogIdealSupportFinite
import Mathlib
import Definitions.hex_b9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemIdemSf
import Definitions.hex_ae.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjLowUni
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.SchurExt
open scoped ContDiff Topology


