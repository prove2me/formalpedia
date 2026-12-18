-- Prove2me | solution 1 for GlobalTheory.T.voronoi_fan_is_polyhedral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-17T23:23:56.532915+00:00
-- url     : https://prove2.me/submissions/5d52e93d-5348-464d-9350-1e66d5ade2c3

import Mathlib
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_4d.hex_a0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_VoronoiFanIsPolyhedral
import Definitions.hex_34.hex_f1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_VoronoiFanIsPolyhedralStatement
import Theorems.hex_19.hex_98.Thm_GlobalTheory_CompanionTheory_Ar_Fan_vorFun_isPolyFan


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell GlobalTheory.CompanionTheory.Ar.Fan
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDedekindDomain O] [CharZero O] [Module.Finite ℤ O] (bar : O → O) (g q : ℕ), (∀ (Y : Type) [AddCommGroup Y] [Module O Y] [Module.Finite O Y] [Module.Projective O Y], HasRedCover bar Y) → Module.finrank ℤ O * q ≤ g → IsPolyFan bar q (vorFun O g) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Fan.vorFun_isPolyFan | exact GlobalTheory.CompanionTheory.Ar.Fan.vorFun_isPolyFan | (intros; apply GlobalTheory.CompanionTheory.Ar.Fan.vorFun_isPolyFan <;> assumption)
end _root_.GlobalTheory.T
