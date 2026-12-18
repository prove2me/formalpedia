-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Fan.pullR_mem_contact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:31:15.153073+00:00
-- url     : https://prove2.me/submissions/16a2d8e6-a4f8-48ed-b3a8-0eeb6a09c9af

import Mathlib
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_76.hex_b4.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_ContactSetSpansOfPosDefStatement
import Definitions.hex_a4.hex_06.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_PsdConeAddMemStatement
import Definitions.hex_21.hex_07.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_PsdConeDescendsAlongSurjectionStatement
import Definitions.hex_2f.hex_82.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_PsdConeExistsMaximalSupportStatement
import Definitions.hex_8c.hex_5e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_ContactSetSpannedOfCover
import Theorems.hex_56.hex_55.Thm_GlobalTheory_CompanionTheory_Ar_Fan_isMin2_pullR_iff
import Theorems.hex_7b.hex_78.Thm_GlobalTheory_PolFan_pullR_mem_psdCone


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fan
variable {O : Type} [CommRing O] {bar : O → O} {X X₁ : Type} [AddCommGroup X] [Module O X] [AddCommGroup X₁] [Module O X₁]
namespace GlobalTheory.CompanionTheory.Ar.Fan
theorem _root_.solution {r : X →ₗ[O] X₁} (hr : Function.Surjective r) {B : X₁ →ₗ[ℤ] X₁ →ₗ[ℤ] ℝ} {ι : Type} {a : ι → X}
    (h : B ∈ contact bar fun i => r (a i)) : pullR r B ∈ contact bar a :=
  ⟨pullR_mem_psdCone hr h.1, fun i => (isMin2_pullR_iff hr B (a i)).2 (h.2 i)⟩
end GlobalTheory.CompanionTheory.Ar.Fan
