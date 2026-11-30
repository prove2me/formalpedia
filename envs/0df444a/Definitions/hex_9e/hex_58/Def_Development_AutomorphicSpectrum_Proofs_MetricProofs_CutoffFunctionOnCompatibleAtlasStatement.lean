-- Prove2me | Definitions.hex_9e.hex_58.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CutoffFunctionOnCompatibleAtlasStatement
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_CutoffFunctionOnCompatibleAtlasStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T15:21:00.991865+00:00
-- url     : https://prove2.me/theorems/9e587b7f-028f-5eca-82c9-a3b29806eb42
-- title:
--   Cutoff Function On Compatible Atlas Statement
-- statement:
--   Definitions and structural lemmas for Cutoff Function On Compatible Atlas Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/CutoffFunctionOnCompatibleAtlasStatement.lean

import Mathlib
import Definitions.hex_30.hex_89.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CutoffFunctionOnCompatibleAtlas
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


