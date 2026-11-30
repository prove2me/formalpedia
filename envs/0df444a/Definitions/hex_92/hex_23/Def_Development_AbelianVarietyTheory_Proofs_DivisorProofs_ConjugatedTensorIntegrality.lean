-- Prove2me | Definitions.hex_92.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugatedTensorIntegrality
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugatedTensorIntegrality
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T19:41:02.68153+00:00
-- url     : https://prove2.me/theorems/9223c403-0ca6-5a0d-afe2-5d5ffa4d6e3b
-- title:
--   Conjugated Tensor Integrality
-- statement:
--   Definitions and structural lemmas for Conjugated Tensor Integrality, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugatedTensorIntegrality.lean

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_d3.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntBTmulBasis
import Definitions.hex_bb.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralOfIsIntegralConj
import Definitions.hex_1e.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiscrMulMemOfIsIntegral
import Definitions.hex_8a.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinsetAdicIntegralTensorBasisOneMulStatement
import Definitions.hex_5b.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralOfAdicIntegralTensorBasisRingStatement
import Definitions.hex_f7.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdicIntegralTensorBasisOfTraceMemEventuallyStatement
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
noncomputable section
namespace GlobalTheory.LocIntSpan
end GlobalTheory.LocIntSpan


