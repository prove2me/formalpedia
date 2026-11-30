-- Prove2me | Definitions.hex_9c.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanMulMem
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanMulMem
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T09:30:48.191372+00:00
-- url     : https://prove2.me/theorems/9cbfe392-f89e-4587-8806-25743a74be6c
-- title:
--   Span Mul Mem
-- statement:
--   Definitions and structural lemmas for Span Mul Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SpanMulMem.lean

import Definitions.hex_47.hex_b8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_Development
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.SpanMulInertiaEigenvalues
open NumberField IsDedekindDomain
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F))
end GlobalTheory.SpanMulInertiaEigenvalues


