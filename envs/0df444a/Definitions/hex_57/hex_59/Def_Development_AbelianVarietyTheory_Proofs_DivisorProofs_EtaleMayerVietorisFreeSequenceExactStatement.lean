-- Prove2me | Definitions.hex_57.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleMayerVietorisFreeSequenceExactStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleMayerVietorisFreeSequenceExactStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T23:25:55.293963+00:00
-- url     : https://prove2.me/theorems/57593559-e495-5686-8aad-89b204419d37
-- title:
--   Etale Mayer Vietoris Free Sequence Exact Statement
-- statement:
--   Definitions and structural lemmas for Etale Mayer Vietoris Free Sequence Exact Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleMayerVietorisFreeSequenceExactStatement.lean

import Mathlib
import Definitions.hex_c8.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleMayerVietorisFreeSequenceExact
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open scoped TensorProduct


