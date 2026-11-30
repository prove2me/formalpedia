-- Prove2me | Definitions.hex_0e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RankinDirichletSeriesIdentityHecke
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_RankinDirichletSeriesIdentityHecke
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T16:16:20.70445+00:00
-- url     : https://prove2.me/theorems/0e849b55-ad06-5afb-9e97-e97cecba6d2a
-- title:
--   Rankin Dirichlet Series Identity Hecke
-- statement:
--   Definitions and structural lemmas for Rankin Dirichlet Series Identity Hecke, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/RankinDirichletSeriesIdentityHecke.lean

import Mathlib
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_f8.hex_25.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RankinConvolutionCoeffStatement
import Definitions.hex_cb.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LseriesSummableTwistPowOfSqSummableStatement
import Definitions.hex_f6.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LseriesShiftTwistStatement
import Definitions.hex_d8.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LSeriesSummableBoundedMulOfSummableNormSqStatement
import Definitions.hex_08.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LSeriesSummableMulDivisorSumStatement
import Definitions.hex_89.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LseriesSquaresEqStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
namespace GlobalTheory.EisM
end GlobalTheory.EisM


