-- Prove2me | Definitions.hex_32.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdicIntegralTensorBasisIffExistsIntegralMultiple
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdicIntegralTensorBasisIffExistsIntegralMultiple
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T19:12:42.872141+00:00
-- url     : https://prove2.me/theorems/320951dd-3e85-51a5-881a-50a58c5b9979
-- title:
--   Adic Integral Tensor Basis Iff Exists Integral Multiple
-- statement:
--   Definitions and structural lemmas for Adic Integral Tensor Basis Iff Exists Integral Multiple, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdicIntegralTensorBasisIffExistsIntegralMultiple.lean

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_d3.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntBTmulBasis
import Definitions.hex_c0.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyAdicIntegralSpanClosedMulStar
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
noncomputable section
namespace GlobalTheory.AdicSpan
end GlobalTheory.AdicSpan


