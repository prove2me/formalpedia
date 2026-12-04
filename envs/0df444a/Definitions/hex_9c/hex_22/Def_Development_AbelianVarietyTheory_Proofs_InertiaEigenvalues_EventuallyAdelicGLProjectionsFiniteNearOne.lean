-- Prove2me | Definitions.hex_9c.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EventuallyAdelicGLProjectionsFiniteNearOne
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EventuallyAdelicGLProjectionsFiniteNearOne
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T00:13:15.10262+00:00
-- url     : https://prove2.me/theorems/9c2284cd-fc8a-5c90-97ce-a318a0adf28a
-- title:
--   Eventually Adelic GLProjections Finite Near One
-- statement:
--   Definitions and structural lemmas for Eventually Adelic GLProjections Finite Near One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EventuallyAdelicGLProjectionsFiniteNearOne.lean

import Mathlib
import Definitions.hex_b9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemIdemSf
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
namespace GlobalTheory.SchurExt
variable {E : Type} [Field E] [NumberField E]
end GlobalTheory.SchurExt


