-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_image_resImage_d20312fc37e6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:57:06.526728+00:00
-- url     : https://prove2.me/submissions/a3cd725a-e9df-49de-a684-4c7145cca023

import Mathlib
import Definitions.hex_7b.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_HypsFurther
import Definitions.hex_bc.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CoeNeZeroOfNotMem
import Definitions.hex_1b.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PTwinRestrictionSame
import Theorems.hex_70.hex_7b.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_coe_subringCongr_8b7dd9859e10
import Theorems.hex_25.hex_2b.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_coe_subringCongr_symm_e851cc4146db
import Theorems.hex_4c.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_resImage_eq_991578a346c7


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
theorem _root_.solution {S : Type} [CommRing S] {K : Type} {ι : K → Type} {K' : Type} {ι' : K' → Type}
    {Ω : Type} [Field Ω] [Algebra S Ω] (y : (Σ k, ι k) → Ω) (y' : (Σ k, ι' k) → Ω)
    (c : ∀ k, ι k) (p : Ideal (chartRingOver S y c)) [p.IsPrime]
    (c' : ∀ k, ι' k) (p' : Ideal (chartRingOver S y' c')) [p'.IsPrime]
    (hloc : locIn (chartRingOver S y' c') p' = locIn (chartRingOver S y c) p)
    (φ : ResField S y c p ≃ₐ[S] ResField S y' c' p')
    (hφ : ∀ u, φ (resMap y c p u) = resMap y' c' p' (RingEquiv.subringCongr hloc.symm u))
    (z : Subring Ω) (hz : z ≤ locIn (chartRingOver S y c) p) :
    φ '' resImage S y c p z = resImage S y' c' p' z := by
  have hz' : z ≤ locIn (chartRingOver S y' c') p' := hloc.symm ▸ hz
  rw [resImage_eq y c p z hz, resImage_eq y' c' p' z hz']
  ext v
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    refine ⟨RingEquiv.subringCongr hloc.symm u, ?_, hφ u⟩
    rw [coe_subringCongr]
    exact hu
  · rintro ⟨u', hu', rfl⟩
    refine ⟨resMap y c p ((RingEquiv.subringCongr hloc.symm).symm u'), ⟨_, ?_, rfl⟩, ?_⟩
    · rw [coe_subringCongr_symm]
      exact hu'
    · rw [hφ, RingEquiv.apply_symm_apply]
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
