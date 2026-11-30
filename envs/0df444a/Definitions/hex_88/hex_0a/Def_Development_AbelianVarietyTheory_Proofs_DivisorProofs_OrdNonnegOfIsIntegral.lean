-- Prove2me | Definitions.hex_88.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrdNonnegOfIsIntegral
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrdNonnegOfIsIntegral
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T12:57:23.850278+00:00
-- url     : https://prove2.me/theorems/880a4c9a-5a25-4d03-8542-236b2077cc7b
-- title:
--   Ord Nonneg Of Is Integral
-- statement:
--   Definitions and structural lemmas for Ord Nonneg Of Is Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrdNonnegOfIsIntegral.lean

import Mathlib
import Definitions.hex_82.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeMapPrimeMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.FixNormCls
open scoped Classical nonZeroDivisors
noncomputable section
namespace GlobalTheory.LocalDivisor
variable {E : Type} [Field E] [NumberField E]
end GlobalTheory.LocalDivisor


