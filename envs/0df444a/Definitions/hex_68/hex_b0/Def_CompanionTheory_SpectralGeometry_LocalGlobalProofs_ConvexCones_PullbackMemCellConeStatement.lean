-- Prove2me | Definitions.hex_68.hex_b0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_PullbackMemCellConeStatement
-- name    : CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_PullbackMemCellConeStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T05:46:56.894331+00:00
-- url     : https://prove2.me/theorems/68b07ebe-d856-55e7-b84f-d68bdebba13d
-- title:
--   Pullback Mem Cell Cone Statement
-- statement:
--   Definitions and structural lemmas for Pullback Mem Cell Cone Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/PullbackMemCellConeStatement.lean

import Mathlib
import Definitions.hex_16.hex_6d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_PullbackMemCellCone
import Definitions.hex_bc.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MarkedFormPiecesInEveryCellCone
import Definitions.hex_3e.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfIsOrbFormConst
import Definitions.hex_2a.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullAddInjective
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolFan.OrbMark GlobalTheory.CompanionTheory.Ar.Fan


