-- Prove2me | Definitions.hex_90.hex_63.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_CellFaceOfFaceCut
-- name    : CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_CellFaceOfFaceCut
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T04:21:32.360514+00:00
-- url     : https://prove2.me/theorems/906396b0-9d45-56cf-bb7e-facb5fc0bbf0
-- title:
--   Cell Face Of Face Cut
-- statement:
--   Definitions and structural lemmas for Cell Face Of Face Cut, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/CellFaceOfFaceCut.lean

import Mathlib
import Definitions.hex_76.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolyhedralPolarisationFaceCutIsCell
import Definitions.hex_d2.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullLinInjective
import Definitions.hex_e4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonnegSumSmulIntBilinFormToRealMemPsdCone
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolFan.CarDim GlobalTheory.CompanionTheory.Ar.Fan
namespace GlobalTheory.CompanionTheory.Ar.Fan.CellFaces
variable {O : Type} [CommRing O] {bar : O → O} {ψ : InvFun O}
  {X : Type} [AddCommGroup X] [Module O X] [Module.Finite O X]
end GlobalTheory.CompanionTheory.Ar.Fan.CellFaces


