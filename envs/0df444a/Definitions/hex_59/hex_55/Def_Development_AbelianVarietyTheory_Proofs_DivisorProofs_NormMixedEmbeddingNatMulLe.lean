-- Prove2me | Definitions.hex_59.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormMixedEmbeddingNatMulLe
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormMixedEmbeddingNatMulLe
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T14:54:02.339036+00:00
-- url     : https://prove2.me/theorems/5955fbd8-386b-5487-9dc2-613e40e2439d
-- title:
--   Norm Mixed Embedding Nat Mul Le
-- statement:
--   Definitions and structural lemmas for Norm Mixed Embedding Nat Mul Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormMixedEmbeddingNatMulLe.lean

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_fa.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSummableMajorantAdelicSchwartzLocallyUnifo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
open scoped Classical
namespace GlobalTheory.RatPointSum
variable {F : Type} [Field F] [NumberField F]
end GlobalTheory.RatPointSum


