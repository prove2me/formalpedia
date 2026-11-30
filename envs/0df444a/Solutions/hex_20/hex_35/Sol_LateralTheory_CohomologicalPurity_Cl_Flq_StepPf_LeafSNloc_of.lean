-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Cl.Flq.StepPf.LeafSNloc_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:47:03.287172+00:00
-- url     : https://prove2.me/submissions/22431068-cacb-42d5-83d1-7d8ec5e076d8

import Definitions.hex_76.hex_c9.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFlqPf
import Definitions.hex_60.hex_6a.Def_Development_EtaleCohomology_KummerTheory_GluePf
import Definitions.hex_ac.hex_10.Def_Development_EtaleCohomology_KummerTheory_FlasquePf
import Definitions.hex_90.hex_82.Def_Development_EtaleCohomology_CohomologicalPurity_LeafStepPf
import Theorems.hex_9e.hex_f5.Thm_LateralTheory_CohomologicalPurity_Cl_Flq_StepPf_res_comp
import Theorems.hex_5c.hex_11.Thm_LateralTheory_CohomologicalPurity_Cl_Flq_StepPf_sep_cover

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Cl LateralTheory.CohomologicalPurity.Cl.Flq LateralTheory.CohomologicalPurity.Cl.Flq.StepPf
namespace LateralTheory.CohomologicalPurity.Cl.Flq.StepPf
theorem _root_.solution : LeafSNloc := by
  intro R _ G X U W c H
  choose V h hx hs using H
  have e : ∀ k : {x : X // x ∈ W}, (V k.1 k.2).ι ⁻¹ᵁ U ≤ (X.homOfLE (h k.1 k.2)) ⁻¹ᵁ (W.ι ⁻¹ᵁ U) := fun k => by
    rw [← Scheme.Hom.comp_preimage, Scheme.homOfLE_ι]
  have hI : ∀ k : {x : X // x ∈ W}, IsOpenImmersion ((X.homOfLE (h k.1 k.2)).resLE (W.ι ⁻¹ᵁ U) _ (e k)) :=
    fun k => by
      have : IsOpenImmersion ((X.homOfLE (h k.1 k.2)).resLE (W.ι ⁻¹ᵁ U) _ (e k) ≫ (W.ι ⁻¹ᵁ U).ι) := by
        rw [Scheme.Hom.resLE_comp_ι]; infer_instance
      exact IsOpenImmersion.of_comp _ (W.ι ⁻¹ᵁ U).ι
  apply sep_cover G (fun k : {x : X // x ∈ W} => ((V k.1 k.2).ι ⁻¹ᵁ U).toScheme)
    (fun k => (X.homOfLE (h k.1 k.2)).resLE (W.ι ⁻¹ᵁ U) _ (e k))
  · intro y
    obtain ⟨⟨x, hxW⟩, hyU⟩ := y
    refine ⟨⟨x, hxW⟩, ⟨⟨x, hx x hxW⟩, hyU⟩, ?_⟩
    apply Subtype.ext
    rw [Scheme.Hom.coe_resLE_apply]
    apply Subtype.ext
    exact congr($(X.homOfLE_ι (h x hxW)) ⟨x, hx x hxW⟩)
  · intro k
    rw [← res_comp, Scheme.Hom.resLE_comp_ι, res_comp]
    exact hs k.1 k.2
end LateralTheory.CohomologicalPurity.Cl.Flq.StepPf
