-- Prove2me | Definitions.hex_47.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicGLProjectionsMulInfiniteAdelicGL
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicGLProjectionsMulInfiniteAdelicGL
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T00:15:05.040671+00:00
-- url     : https://prove2.me/theorems/47d7bb44-5da3-561f-9fc9-1f5c7fa2a42d
-- title:
--   Adelic GLProjections Mul Infinite Adelic GL
-- statement:
--   Definitions and structural lemmas for Adelic GLProjections Mul Infinite Adelic GL, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdelicGLProjectionsMulInfiniteAdelicGL.lean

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
namespace GlobalTheory.SchurExt
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
end GlobalTheory.SchurExt


