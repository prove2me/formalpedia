-- Prove2me | Definitions.hex_14.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleMayerVietorisFreeRightEpiStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleMayerVietorisFreeRightEpiStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T21:54:10.229517+00:00
-- url     : https://prove2.me/theorems/14fca3f9-62a8-5249-9787-4a091fbb4afd
-- title:
--   Etale Mayer Vietoris Free Right Epi Statement
-- statement:
--   Definitions and structural lemmas for Etale Mayer Vietoris Free Right Epi Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleMayerVietorisFreeRightEpiStatement.lean

import Mathlib
import Definitions.hex_23.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleMayerVietorisFreeRightEpi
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


