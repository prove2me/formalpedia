-- Prove2me | Definitions.hex_5c.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LogIdealSupportFinite
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LogIdealSupportFinite
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T01:16:55.49976+00:00
-- url     : https://prove2.me/theorems/5c683201-861d-560b-a791-064755b64dbb
-- title:
--   Log Ideal Support Finite
-- statement:
--   Definitions and structural lemmas for Log Ideal Support Finite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LogIdealSupportFinite.lean

import Mathlib
import Definitions.hex_b9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemIdemSf
import Definitions.hex_ae.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjLowUni
import Definitions.hex_8e.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LowerUnipotentConjBlockFormulas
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
noncomputable section
namespace GlobalTheory.SchurExt.AdBridge
section Maps
variable {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {m r : ℕ}
end Maps
section Ones
variable {R : Type} [CommRing R] {m r : ℕ}
end Ones
section Adeles
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
end Adeles
end GlobalTheory.SchurExt.AdBridge


