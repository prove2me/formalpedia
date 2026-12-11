-- Prove2me | Definitions.hex_01.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SemiabelianGluesOverCoverStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SemiabelianGluesOverCoverStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-11T05:54:30.897062+00:00
-- url     : https://prove2.me/theorems/013b710b-13e4-58e3-b271-cd1d768872f0
-- title:
--   Semiabelian Glues Over Cover Statement
-- statement:
--   Definitions and structural lemmas for Semiabelian Glues Over Cover Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SemiabelianGluesOverCoverStatement.lean

import Mathlib
import Definitions.hex_47.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SemiabelianGluesOverCover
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


