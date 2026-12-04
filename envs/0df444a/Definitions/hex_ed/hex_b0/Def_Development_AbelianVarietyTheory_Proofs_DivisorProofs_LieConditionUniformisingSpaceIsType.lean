-- Prove2me | Definitions.hex_ed.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieConditionUniformisingSpaceIsType
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieConditionUniformisingSpaceIsType
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T01:57:04.130306+00:00
-- url     : https://prove2.me/theorems/edb06219-61f8-5441-afe6-20f43de98967
-- title:
--   Lie Condition Uniformising Space Is Type
-- statement:
--   Definitions and structural lemmas for Lie Condition Uniformising Space Is Type, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieConditionUniformisingSpaceIsType.lean

import Mathlib
import Definitions.hex_73.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Uniformised
import Definitions.hex_87.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemEigSp
import Definitions.hex_f4.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceRingOfIntegersActionSumEmbeddingsEigenspaceStatement
import Definitions.hex_13.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingOfIntegersJointEigenspaceDisjointBiSupStatement
import Definitions.hex_a3.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankJointEigenspaceAddConjEqMulStatement
import Definitions.hex_f9.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenspaceDimensionOfUniformizationStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PELU
open scoped Matrix
open GlobalTheory.UPel.HT
noncomputable section
namespace GlobalTheory.UPel.HT.LieType
end GlobalTheory.UPel.HT.LieType


