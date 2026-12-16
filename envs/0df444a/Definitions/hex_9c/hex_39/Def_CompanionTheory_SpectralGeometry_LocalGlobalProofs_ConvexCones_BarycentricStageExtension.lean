-- Prove2me | Definitions.hex_9c.hex_39.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_BarycentricStageExtension
-- name    : CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_BarycentricStageExtension
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T15:48:52.053808+00:00
-- url     : https://prove2.me/theorems/9c390c2e-694d-5d92-b396-839a37c0a5b2
-- title:
--   Barycentric Stage Extension
-- statement:
--   Definitions and structural lemmas for Barycentric Stage Extension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/BarycentricStageExtension.lean

import Mathlib
import Definitions.hex_48.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BarycentricSubdivisionStarStepCells
import Definitions.hex_9c.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBaryStageStart
import Definitions.hex_eb.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfToRealRel
import Definitions.hex_2c.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CarrierDimLeOfAddCellGeneratorsStatement
import Definitions.hex_a8.hex_58.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarSubdivisionBarycentreCellNextStageStatement
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_aa.hex_df.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_ExistsStarSubdivisionStatement
import Definitions.hex_9c.hex_9a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_ExistsMarkingCentreFunctionStatement
import Definitions.hex_03.hex_ad.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_CellFaceRestrictionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.CompanionTheory.Ar.Fan
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Fan.BarycentricSubdivision
end GlobalTheory.CompanionTheory.Ar.Fan.BarycentricSubdivision


