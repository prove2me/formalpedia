-- Prove2me | Definitions.hex_5b.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralOfAdicIntegralTensorBasisRingStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralOfAdicIntegralTensorBasisRingStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T19:30:56.2383+00:00
-- url     : https://prove2.me/theorems/5bf07604-c7a9-5b78-b3ef-ef25f85a4b69
-- title:
--   Is Integral Of Adic Integral Tensor Basis Ring Statement
-- statement:
--   Definitions and structural lemmas for Is Integral Of Adic Integral Tensor Basis Ring Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegralOfAdicIntegralTensorBasisRingStatement.lean

import Mathlib
import Definitions.hex_5b.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralOfAdicIntegralTensorBasisRing
import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_d3.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntBTmulBasis
import Definitions.hex_bb.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralOfIsIntegralConj
import Definitions.hex_1e.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiscrMulMemOfIsIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount IsDedekindDomain GlobalTheory.AdicSpan
open scoped TensorProduct Classical


