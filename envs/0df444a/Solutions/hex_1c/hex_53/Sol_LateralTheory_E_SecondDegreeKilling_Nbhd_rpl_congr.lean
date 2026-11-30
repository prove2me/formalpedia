-- Prove2me | solution 1 for LateralTheory.E.SecondDegreeKilling.Nbhd.rpl_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T22:38:30.516482+00:00
-- url     : https://prove2.me/submissions/971bb370-7cfe-4b6a-b178-8813036259cf

import Definitions.hex_2f.hex_64.Def_Development_EtaleCohomology_EtaleSheaves_SecondDegreeKilling
import Definitions.hex_c0.hex_ae.Def_Development_EtaleCohomology_EtaleSheaves_SecondDegreeKilling_HkpullComp
import Definitions.hex_c5.hex_16.Def_Development_EtaleCohomology_EtaleSheaves_SecondDegreeKilling_LeafKill2Of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.SecondDegreeKilling LateralTheory.E.SecondDegreeKilling.Nbhd
open LateralTheory.E.E4 LateralTheory.E.LeafGhostCut LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafDegCut LateralTheory.E.SecondDegreeKilling.Comp
namespace LateralTheory.E.SecondDegreeKilling.Nbhd
theorem _root_.solution (q : ℕ) (i : ℤ) {U E U' E' : Scheme.{0}} (f : U ⟶ E) (f' : U' ⟶ E') (u₁ u₂ : U' ⟶ U) (e₁ e₂ : E' ⟶ E)
    (h₁ : f' ≫ e₁ = u₁ ≫ f) (h₂ : f' ≫ e₂ = u₂ ≫ f) (hu : u₁ = u₂) (he : e₁ = e₂) (n : ℤ) :
    rpl q i f f' u₁ e₁ h₁ n = rpl q i f f' u₂ e₂ h₂ n := by
  subst hu he; rfl
end LateralTheory.E.SecondDegreeKilling.Nbhd
