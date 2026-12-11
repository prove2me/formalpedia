-- Prove2me | Definitions.hex_c4.hex_74.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullbackCoverModelsSchemeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullbackCoverModelsSchemeStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-11T05:56:17.963586+00:00
-- url     : https://prove2.me/theorems/c4747de7-29e8-5cfe-82df-8683234f34ff
-- title:
--   Pullback Cover Models Scheme Statement
-- statement:
--   Definitions and structural lemmas for Pullback Cover Models Scheme Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PullbackCoverModelsSchemeStatement.lean

import Mathlib
import Definitions.hex_29.hex_16.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullbackCoverModelsScheme
import Mathlib
import Definitions.hex_20.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsChartOf
import Definitions.hex_02.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GlueSchemesOverOpensAlongCocycle
import Definitions.hex_8a.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSemiAbelianTripleGlueCommonGenericPart
import Definitions.hex_08.hex_af.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SemiAbelianHomExtendsUniquelyOverDvr
import Definitions.hex_5b.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabDescentOfFieldExtension
import Definitions.hex_77.hex_94.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsAbelianTripleGlueTwoOpenImmersions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.TorRef


