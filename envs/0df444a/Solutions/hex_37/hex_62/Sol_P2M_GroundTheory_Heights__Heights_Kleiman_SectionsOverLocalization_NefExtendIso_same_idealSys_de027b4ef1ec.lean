-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_NefExtendIso_same_idealSys_de027b4ef1ec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T08:38:17.404873+00:00
-- url     : https://prove2.me/submissions/877468a0-f5b4-4281-b00f-fb09a854cdd0

import Mathlib
import Definitions.hex_fc.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_NefExtendIsoSt
import Definitions.hex_35.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExtendTwist
import Definitions.hex_72.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PNefExtendIso
import Theorems.hex_26.hex_26.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_NefExtendIso_map_mem_monos_hom_1d615dc0e8cb
import Theorems.hex_bb.hex_07.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_NefExtendIso_map_pre_2d52bc105c55
import Theorems.hex_aa.hex_30.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_NefExtendIso_span_same_93fc69a6f240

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
open MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.NefExtendIso
variable {S : Type} [CommRing S] {F : Type} [Field F] [Algebra S F] {Ω : Type} [Field Ω] [Algebra S Ω]
  [Algebra F Ω] [IsScalarTower S F Ω] {N : ℕ} {x : Fin (N + 1) → Ω}
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.NefExtendIso
theorem _root_.solution (hφ : Function.Bijective (algebraMap S F)) (p' : Ideal (Kleiman.Poly F N)) :
    Same (Kleiman.idealSys x (p'.comap (map (algebraMap S F)))) (Kleiman.idealSys x p') := by
  intro I
  let g : F →+* S := (RingEquiv.ofBijective _ hφ).symm
  have hG : {a : Ω | ∃ (f s : Kleiman.Poly S N) (e : ℕ), f ∈ p'.comap (map (algebraMap S F)) ∧
      s ∈ Kleiman.monos I.1 ∧ f.IsHomogeneous e ∧ s.IsHomogeneous e ∧ a = aeval x f / aeval x s} =
      {a : Ω | ∃ (f s : Kleiman.Poly F N) (e : ℕ), f ∈ p' ∧ s ∈ Kleiman.monos I.1 ∧ f.IsHomogeneous e ∧
        s.IsHomogeneous e ∧ a = aeval x f / aeval x s} := by
    ext a
    constructor
    · rintro ⟨f, s, e, hf, hs, hfe, hse, rfl⟩
      exact ⟨map (algebraMap S F) f, map (algebraMap S F) s, e, Ideal.mem_comap.mp hf,
        map_mem_monos_hom _ hs, hfe.map _, hse.map _, by
          rw [aeval_map_algebraMap, aeval_map_algebraMap]⟩
    · rintro ⟨f, s, e, hf, hs, hfe, hse, rfl⟩
      refine ⟨map g f, map g s, e, Ideal.mem_comap.mpr (by rwa [map_pre hφ]),
        map_mem_monos_hom g hs, hfe.map g, hse.map g, ?_⟩
      rw [← aeval_map_algebraMap F x (map g f), ← aeval_map_algebraMap F x (map g s), map_pre hφ,
        map_pre hφ]
  change ((Submodule.span (Kleiman.chartRing S x I) _ : Submodule _ Ω) : Set Ω) =
    (Submodule.span (Kleiman.chartRing F x I) _ : Submodule _ Ω)
  rw [hG, span_same hφ]
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.NefExtendIso
