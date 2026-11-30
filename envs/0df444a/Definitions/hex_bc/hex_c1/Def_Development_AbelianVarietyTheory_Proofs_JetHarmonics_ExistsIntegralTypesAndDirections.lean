-- Prove2me | Definitions.hex_bc.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIntegralTypesAndDirections
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIntegralTypesAndDirections
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T09:10:14.85296+00:00
-- url     : https://prove2.me/theorems/bcc13007-4a2d-41b2-968b-16beafd6e7cb
-- title:
--   Exists Integral Types And Directions
-- statement:
--   Definitions and structural lemmas for Exists Integral Types And Directions, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsIntegralTypesAndDirections.lean

import Mathlib
import Definitions.hex_fc.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_Jets_JetsOnCopiesCompatibleFrames
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_2a.hex_74.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExistsWeightBasisFiltration
import Definitions.hex_28.hex_20.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_SaturationChartsHolds
import Definitions.hex_1e.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralChartDirectionsAreEigenvectorsStatement
import Definitions.hex_fe.hex_76.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PowSubSelfMemSpanOfSplitsCompletely
import Definitions.hex_67.hex_19.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HomValueCongruentIntModPrime
import Definitions.hex_35.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIsUnitSubOfRingHomNe
import Definitions.hex_40.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsSeparatingModPrimePow
import Definitions.hex_d1.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsDualFormsOfSeparatedTypes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.MainNotions.ModuliIntegralCharts.H1.BoxTuple Formalism.MainNotions.ModuliIntegralCharts.H1.BidegreeTwoJet GlobalTheory GlobalTheory.PowGerm
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
namespace GlobalTheory.PowGerm
end GlobalTheory.PowGerm


