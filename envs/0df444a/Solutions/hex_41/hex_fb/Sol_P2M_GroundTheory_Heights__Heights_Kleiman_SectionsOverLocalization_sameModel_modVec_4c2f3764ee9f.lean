-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_sameModel_modVec_4c2f3764ee9f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:08:27.57905+00:00
-- url     : https://prove2.me/submissions/11ff90fc-fd99-4504-b0e6-fb6cec6bae1c

import Mathlib
import Definitions.hex_7b.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_HypsFurther
import Definitions.hex_bc.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CoeNeZeroOfNotMem
import Definitions.hex_1b.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PTwinRestrictionSame
import Theorems.hex_9f.hex_20.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_modelPts_comp_b5433d1b8c4f
import Theorems.hex_8a.hex_78.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_map_closure_of_image_e00b8a2b5a7c

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver)
open IndefiniteRowSideFullHecke.Kleiman2 (locIn modelPts SameModel modVec resImage ResField)
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution (h : RestrictionPointsAll.Statement) {S : Type} [CommRing S] {K : Type} {ι : K → Type}
    {K' : Type} {ι' : K' → Type} {Ω : Type} [Field Ω] [Algebra S Ω] (y : (Σ k, ι k) → Ω) (y' : (Σ k, ι' k) → Ω)
    (hyy' : modelPts S y = modelPts S y')
    (c : ∀ k, ι k) (p : Ideal (chartRingOver S y c)) [p.IsPrime] (hc : ∀ k, y ⟨k, c k⟩ ≠ 0)
    (c' : ∀ k, ι' k) (p' : Ideal (chartRingOver S y' c')) [p'.IsPrime] (hc' : ∀ k, y' ⟨k, c' k⟩ ≠ 0)
    (hloc : locIn (chartRingOver S y' c') p' = locIn (chartRingOver S y c) p)
    (φ : ResField S y c p ≃ₐ[S] ResField S y' c' p')
    (himg : ∀ z ≤ locIn (chartRingOver S y c) p, φ '' resImage S y c p z = resImage S y' c' p' z) :
    modelPts S (fun q => φ (modVec S y c p q)) = modelPts S (modVec S y' c' p') := by
  rw [modelPts_comp φ (modVec S y c p), h S K ι Ω y c p hc, h S K' ι' Ω y' c' p' hc', hloc, ← hyy']
  ext z'
  constructor
  · rintro ⟨_, ⟨z, hz, hzO, rfl⟩, rfl⟩
    exact ⟨z, hz, hzO, map_closure_of_image φ (himg z hzO)⟩
  · rintro ⟨z, hz, hzO, rfl⟩
    exact ⟨_, ⟨z, hz, hzO, rfl⟩, map_closure_of_image φ (himg z hzO)⟩
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
