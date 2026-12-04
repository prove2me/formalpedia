-- Prove2me | Definitions.hex_71.hex_41.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelResolutionIntegrabilityStatement
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelResolutionIntegrabilityStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T03:42:30.769561+00:00
-- url     : https://prove2.me/theorems/7141bc61-0b2e-5607-8074-8cc3e6def57f
-- title:
--   Flag Model Resolution Integrability Statement
-- statement:
--   Definitions and structural lemmas for Flag Model Resolution Integrability Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagModelResolutionIntegrabilityStatement.lean

import Mathlib
import Definitions.hex_f6.hex_37.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelResolutionIntegrability
import Mathlib
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_5d.hex_21.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_ExistsFlagModelBaseMetric
import Definitions.hex_e9.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_RootOnFund
import Definitions.hex_c3.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ContDiffUncentre
import Definitions.hex_5f.hex_55.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_OmHeightslockG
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


