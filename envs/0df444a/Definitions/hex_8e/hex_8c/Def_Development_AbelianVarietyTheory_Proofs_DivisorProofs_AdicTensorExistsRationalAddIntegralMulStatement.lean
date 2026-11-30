-- Prove2me | Definitions.hex_8e.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdicTensorExistsRationalAddIntegralMulStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdicTensorExistsRationalAddIntegralMulStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T19:30:55.706715+00:00
-- url     : https://prove2.me/theorems/8e8cdfff-801d-598b-9fc7-3c11d6d8d09c
-- title:
--   Adic Tensor Exists Rational Add Integral Mul Statement
-- statement:
--   Definitions and structural lemmas for Adic Tensor Exists Rational Add Integral Mul Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdicTensorExistsRationalAddIntegralMulStatement.lean

import Mathlib
import Definitions.hex_50.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdicTensorExistsRationalAddIntegralMul
import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_d3.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntBTmulBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.AdicSpan
open scoped TensorProduct Classical


