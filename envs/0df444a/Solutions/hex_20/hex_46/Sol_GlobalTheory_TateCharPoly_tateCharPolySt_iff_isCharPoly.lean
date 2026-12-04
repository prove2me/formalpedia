-- Prove2me | solution 1 for GlobalTheory.TateCharPoly.tateCharPolySt_iff_isCharPoly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:40:25.635069+00:00
-- url     : https://prove2.me/submissions/4d993ab7-5bb4-46d9-a033-4c3f90f5be88

import Mathlib
import Definitions.hex_3e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RosatiNormLEOfStarNormLE
import Definitions.hex_7f.hex_99.Def_Development_AbelianVarietyTheory_PublishedTheorems_RosatiTraces_TateCharPolyStIffIsCharPoly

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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TateCharPoly
open ThetaDetCompare ThetaCoord
variable {K : Type} [Field K] {P : PolAV (Sp K)}
namespace GlobalTheory.TateCharPoly
theorem _root_.solution : Published.TateCharPolySt ↔
    ∀ (K : Type) [Field K] [IsAlgClosed K] (P : PolAV (Sp K)) (ψ : P.A ⟶ P.A), IsMonHom ψ →
      ∃ χ : Polynomial ℤ, χ.Monic ∧ χ.natDegree = 2 * P.g ∧ IsCharPoly P ψ χ := by
  refine ⟨fun h K _ _ P ψ hψ => ?_, fun h K _ _ P ψ hψ => ?_⟩
  · obtain ⟨χ, hm, hd, hc⟩ := h K P ψ hψ
    exact ⟨χ, hm, hd, fun l r hl hK y hy B hB => hc l r hl hK y hy.1 hy.2 B hB⟩
  · obtain ⟨χ, hm, hd, hc⟩ := h K P ψ hψ
    exact ⟨χ, hm, hd, fun l r hl hK y h₁ h₂ B hB => hc l r hl hK y ⟨h₁, h₂⟩ B hB⟩
end GlobalTheory.TateCharPoly
