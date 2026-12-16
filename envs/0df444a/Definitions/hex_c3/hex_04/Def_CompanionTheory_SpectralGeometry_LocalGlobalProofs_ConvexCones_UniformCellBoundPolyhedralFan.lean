-- Prove2me | Definitions.hex_c3.hex_04.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_UniformCellBoundPolyhedralFan
-- name    : CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_UniformCellBoundPolyhedralFan
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T04:39:24.529113+00:00
-- url     : https://prove2.me/theorems/c304072b-242f-55e0-9614-355bc183ea7d
-- title:
--   Uniform Cell Bound Polyhedral Fan
-- statement:
--   Definitions and structural lemmas for Uniform Cell Bound Polyhedral Fan, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/UniformCellBoundPolyhedralFan.lean

import Mathlib
import Definitions.hex_be.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniformStrictnessAndFaceCutBounds
import Definitions.hex_b8.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthToFunNonneg
import Definitions.hex_bf.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EllEqOfInRCone
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_e0.hex_15.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_CellFaceRestriction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell GlobalTheory.CompanionTheory.Ar.Fan
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Fan.UniformStrictBound
open GlobalTheory.PolFan.StrictData
end GlobalTheory.CompanionTheory.Ar.Fan.UniformStrictBound


