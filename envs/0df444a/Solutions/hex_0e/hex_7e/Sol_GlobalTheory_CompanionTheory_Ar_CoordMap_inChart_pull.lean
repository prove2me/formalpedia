-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.CoordMap.inChart_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:05:35.568199+00:00
-- url     : https://prove2.me/submissions/27ac6aa0-f83f-49ee-906e-bf61d2c35171

import Mathlib
import Definitions.hex_4b.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EtaleLocalizationAtPrimeTensorOfLowHeight
import Definitions.hex_f8.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapGermEqGenMapGerm
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_28.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DominatesOfCoordsRegular
import Theorems.hex_8d.hex_d8.Thm_GlobalTheory_CompanionTheory_Ar_RegAtDom_regAt_dominates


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
variable {X X' : Scheme.{0}} {ξ : Spec (CommRingCat.of Ω) ⟶ X} {ζ : Spec (CommRingCat.of Ω') ⟶ X'}
  {g : X' ⟶ X} {i : Ω →+* Ω'} {κ : Type} {x : κ → Ω}
namespace GlobalTheory.CompanionTheory.Ar.CoordMap
theorem _root_.solution (hd : Dominates ζ ξ g i) (w : Cpt ζ) (h : genPt ξ ⤳ g w.1) (c : κ)
    (hc : InChart ξ x c ⟨g w.1, h⟩) : InChart ζ (fun k => i (x k)) c w := by
  obtain ⟨_, hreg, -⟩ := RegAtDom.regAt_dominates X Ω ξ X' Ω' ζ g i hd w
  refine ⟨(map_ne_zero i).2 hc.1, fun c' => ?_⟩
  rw [← map_div₀]
  exact hreg _ (hc.2 c')
end GlobalTheory.CompanionTheory.Ar.CoordMap
