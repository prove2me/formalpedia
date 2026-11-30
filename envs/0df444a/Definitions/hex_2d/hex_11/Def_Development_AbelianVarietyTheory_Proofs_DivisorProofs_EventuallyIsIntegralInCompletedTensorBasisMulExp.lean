-- Prove2me | Definitions.hex_2d.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIsIntegralInCompletedTensorBasisMulExp
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIsIntegralInCompletedTensorBasisMulExp
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T19:04:37.129192+00:00
-- url     : https://prove2.me/theorems/2d1111e8-6f40-58d1-a3d3-a0c64d5f8841
-- title:
--   Eventually Is Integral In Completed Tensor Basis Mul Exp
-- statement:
--   Definitions and structural lemmas for Eventually Is Integral In Completed Tensor Basis Mul Exp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyIsIntegralInCompletedTensorBasisMulExp.lean

import Mathlib
import Definitions.hex_c6.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvMemIntV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.OrbFinAf
open scoped TensorProduct Classical
noncomputable section
namespace GlobalTheory.OrbFinAf
variable {p : ℕ} [Fact p.Prime]
end GlobalTheory.OrbFinAf


