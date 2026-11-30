-- Prove2me | Definitions.hex_f9.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveRealTensorToProdMatrixAlgebrasInfPlaces
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveRealTensorToProdMatrixAlgebrasInfPlaces
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T20:28:11.448851+00:00
-- url     : https://prove2.me/theorems/f9884fbd-3ac2-55e6-8e78-6d0465928666
-- title:
--   Bijective Real Tensor To Prod Matrix Algebras Inf Places
-- statement:
--   Definitions and structural lemmas for Bijective Real Tensor To Prod Matrix Algebras Inf Places, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveRealTensorToProdMatrixAlgebrasInfPlaces.lean

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_2e.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbOverSumInjective
import Definitions.hex_98.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanRangeEmbeddingEqTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField
open scoped TensorProduct Classical
namespace GlobalTheory.LKTrip.HTGroup
variable {p : ℕ} [Fact p.Prime]
end GlobalTheory.LKTrip.HTGroup


