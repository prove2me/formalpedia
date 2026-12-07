-- Prove2me | Definitions.hex_39.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntersectionNumberGlobalSectionEqSumCycle
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntersectionNumberGlobalSectionEqSumCycle
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-07T18:41:23.351481+00:00
-- url     : https://prove2.me/theorems/39a10ed3-e84b-5a5f-9ffa-1e9b193068c5
-- title:
--   Intersection Number Global Section Eq Sum Cycle
-- statement:
--   Definitions and structural lemmas for Intersection Number Global Section Eq Sum Cycle, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntersectionNumberGlobalSectionEqSumCycle.lean

import Mathlib
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_bb.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqMultiDiff
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Definitions.hex_2e.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopologicalKrullDimLeZeroOfSubset
import Definitions.hex_31.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsClosedImmersionGenericPoint
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
import Definitions.hex_65.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntersectionNumberSheafEqSumLengthMulCycleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.Points GlobalTheory.FibreProj
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.SecCycle
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.QCoh
open scoped Pointwise
end GlobalTheory.SecCycle


