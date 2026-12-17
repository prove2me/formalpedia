-- Prove2me | Definitions.hex_ee.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTraitPeriodFormValuationSumRefinedChart
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTraitPeriodFormValuationSumRefinedChart
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T23:25:24.856139+00:00
-- url     : https://prove2.me/theorems/ee880e29-b6fc-55e9-983a-cddfb8a285f7
-- title:
--   Exists Trait Period Form Valuation Sum Refined Chart
-- statement:
--   Definitions and structural lemmas for Exists Trait Period Form Valuation Sum Refined Chart, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTraitPeriodFormValuationSumRefinedChart.lean

import Mathlib
import Definitions.hex_5f.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMember
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_3e.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdlAlongComapEq
import Definitions.hex_5f.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvdOfForallCompleteDvrDominating
import Definitions.hex_26.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RefinePolarisedMonomialPeriodsMonomialDataStatement
import Definitions.hex_13.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniformisationCompleteLocalDomainPrime
import Definitions.hex_ab.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationTransferModels
import Definitions.hex_f8.hex_f2.Def_Development_AbelianVarietyTheory_Counterexamples_UniformisationSurvey_MapPowLeOfIsPullUnif
import Definitions.hex_b9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPelUnifPsiCoord
import Definitions.hex_b6.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMumfordBundlePullbackGrpPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.L2.Pj
noncomputable section
namespace GlobalTheory.Poinc.ChartTraitForm
end GlobalTheory.Poinc.ChartTraitForm


