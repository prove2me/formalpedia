-- Prove2me | Definitions.hex_8d.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelGlobalHeightIdentity
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelGlobalHeightIdentity
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T11:05:34.615705+00:00
-- url     : https://prove2.me/theorems/8daddf8c-fae3-5524-8d27-57d205d4321f
-- title:
--   Flag Model Global Height Identity
-- statement:
--   Definitions and structural lemmas for Flag Model Global Height Identity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagModelGlobalHeightIdentity.lean

import Mathlib
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_5d.hex_21.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_ExistsFlagModelBaseMetric
import Definitions.hex_e9.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_RootOnFund
import Definitions.hex_c3.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ContDiffUncentre
import Definitions.hex_5f.hex_55.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_OmHeightslockG
import Definitions.hex_db.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsIsFramePeriodsNoGlobal
import Definitions.hex_3e.hex_ac.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XCBmExistsLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.BMx ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P
open ReciprocityTheory.ChartRestriction.G.Semi
open scoped ComplexOrder


