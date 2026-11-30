-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.CoordMap.val_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T09:49:37.694676+00:00
-- url     : https://prove2.me/submissions/04bf23a7-e63e-456f-86c2-709330ec9e9f

import Mathlib
import Definitions.hex_4b.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EtaleLocalizationAtPrimeTensorOfLowHeight
import Definitions.hex_f8.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapGermEqGenMapGerm
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_28.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DominatesOfCoordsRegular
import Theorems.hex_56.hex_5f.Thm_GlobalTheory_CompanionTheory_Ar_CoordMap_val_eq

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
namespace GlobalTheory.CompanionTheory.Ar.CoordMap
theorem _root_.solution {ζ : Spec (CommRingCat.of Ω) ⟶ W} (hg : IsCptGen ζ)
    (hall : ∀ q : W, genPt ζ ⤳ q) : Function.Injective (val ζ).hom := by
  intro s t hst
  refine TopCat.Presheaf.section_ext W.sheaf ⊤ s t fun q hq => ?_
  apply hg.inj ⟨q, hall q⟩
  exact (val_eq ζ ⟨q, hall q⟩ s).symm.trans (hst.trans (val_eq ζ ⟨q, hall q⟩ t))
end GlobalTheory.CompanionTheory.Ar.CoordMap
