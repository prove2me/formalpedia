-- Prove2me | Definitions.hex_7f.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjoinLocalOrderTensorPadicMatrixAlmostAll
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjoinLocalOrderTensorPadicMatrixAlmostAll
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T20:53:54.654156+00:00
-- url     : https://prove2.me/theorems/7fa9c6f6-c41d-575e-972d-f70524a945d0
-- title:
--   Adjoin Local Order Tensor Padic Matrix Almost All
-- statement:
--   Definitions and structural lemmas for Adjoin Local Order Tensor Padic Matrix Almost All, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjoinLocalOrderTensorPadicMatrixAlmostAll.lean

import Mathlib
import Definitions.hex_a3.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentreCompat
import Definitions.hex_72.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsScalarTowerCenAlgebra
import Definitions.hex_7a.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitSectionAvoidPrime
import Definitions.hex_08.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CenOrderFinite
import Definitions.hex_0b.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOrderContainingIntegers
import Definitions.hex_be.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOrderTensorPadicFreeAlmostAllStatement
import Definitions.hex_7b.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOrderTensorPadicIsAzumayaAlmostAllStatement
import Definitions.hex_e4.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AzumayaFreeRankSqEquivMatrixOverLocalStatement
import Definitions.hex_5c.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AzumayaMatrixOfFinitePadicAlgebraOfLocalStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open GlobalTheory.LKInvGood
namespace GlobalTheory.LocMatrix
end GlobalTheory.LocMatrix


