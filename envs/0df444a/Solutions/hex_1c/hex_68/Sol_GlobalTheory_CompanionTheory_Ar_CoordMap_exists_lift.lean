-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.CoordMap.exists_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T09:49:45.749552+00:00
-- url     : https://prove2.me/submissions/acc893a9-470d-40ee-bf38-0ccaf2c66d1e

import Mathlib
import Definitions.hex_4b.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EtaleLocalizationAtPrimeTensorOfLowHeight
import Definitions.hex_f8.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapGermEqGenMapGerm
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_28.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DominatesOfCoordsRegular

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.CoordMap
variable {W Y : Scheme.{0}} {Ω Ω' : Type} [Field Ω] [Field Ω']
variable {ξ : Spec (CommRingCat.of Ω) ⟶ W}
namespace GlobalTheory.CompanionTheory.Ar.CoordMap
theorem _root_.solution (V : W.Opens) (ξ : Spec (CommRingCat.of Ω) ⟶ W) (h : genPt ξ ∈ V) :
    ∃ ζ : Spec (CommRingCat.of Ω) ⟶ V.toScheme, ζ ≫ V.ι = ξ := by
  have hr : Set.range ξ ⊆ Set.range V.ι := by
    rintro _ ⟨p, rfl⟩
    rw [Scheme.Opens.range_ι]
    rwa [show p = IsLocalRing.closedPoint Ω from Subsingleton.elim (α := PrimeSpectrum Ω) _ _]
  exact ⟨IsOpenImmersion.lift V.ι ξ hr, IsOpenImmersion.lift_fac _ _ _⟩
end GlobalTheory.CompanionTheory.Ar.CoordMap
