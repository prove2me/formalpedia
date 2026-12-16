-- Prove2me | Definitions.hex_9a.hex_72.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_StarDepthTwistedGalois
-- name    : CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_StarDepthTwistedGalois
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T04:27:40.790544+00:00
-- url     : https://prove2.me/theorems/9a7289fe-b5a5-5bc9-a33d-96c3ec2ec323
-- title:
--   Star Depth Twisted Galois
-- statement:
--   Definitions and structural lemmas for Star Depth Twisted Galois, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/StarDepthTwistedGalois.lean

import Mathlib
import Definitions.hex_7f.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarSubdivisionDepthHostFixingAutInvariant
import Definitions.hex_b8.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthToFunNonneg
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
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell GlobalTheory.CompanionTheory.Ar.Fan
namespace GlobalTheory.CompanionTheory.Ar.Fan.StarDepthTwist
section Twist
variable {O : Type} [CommRing O] [Module.Finite ℤ O] {bar : O → O} {w0 : O}
variable {X : Type} [AddCommGroup X] [Module O X]
end Twist
end GlobalTheory.CompanionTheory.Ar.Fan.StarDepthTwist


