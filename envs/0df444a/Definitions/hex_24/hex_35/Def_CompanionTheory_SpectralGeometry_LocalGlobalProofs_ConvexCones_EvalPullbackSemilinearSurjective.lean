-- Prove2me | Definitions.hex_24.hex_35.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_EvalPullbackSemilinearSurjective
-- name    : CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_EvalPullbackSemilinearSurjective
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T04:35:41.230481+00:00
-- url     : https://prove2.me/theorems/243536dd-942e-5e71-b5ac-651458b593c5
-- title:
--   Eval Pullback Semilinear Surjective
-- statement:
--   Definitions and structural lemmas for Eval Pullback Semilinear Surjective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/EvalPullbackSemilinearSurjective.lean

import Mathlib
import Definitions.hex_ed.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EvalPullSemilinearOfIsTwInv
import Definitions.hex_3e.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfIsOrbFormConst
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.CompanionTheory.Ar.Fan
namespace GlobalTheory.CompanionTheory.Ar.Fan.SemilinearPullbackEval
open GlobalTheory.PolFan.OrbMark
end GlobalTheory.CompanionTheory.Ar.Fan.SemilinearPullbackEval


