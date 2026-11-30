-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Cl.Flq.LeafTop_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:50:29.346939+00:00
-- url     : https://prove2.me/submissions/832764e4-94de-4b0d-944d-1dce266be6e8

import Definitions.hex_76.hex_c9.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFlqPf
import Definitions.hex_6b.hex_8d.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTopPf
import Theorems.hex_e3.hex_a9.Thm_LateralTheory_CohomologicalPurity_Cl_Flq_etale_sheaf_sections_restrict_restrict_eq_restrict_comp
import Theorems.hex_df.hex_56.Thm_LateralTheory_CohomologicalPurity_Cl_Flq_etale_sheaf_sections_restriction_of_zero_eq_zero
import Theorems.hex_49.hex_d4.Thm_LateralTheory_CohomologicalPurity_Cl_Flq_etale_sheaf_sections_map_restrict_comm
import Theorems.hex_44.hex_73.Thm_LateralTheory_CohomologicalPurity_Cl_mem_Zc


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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Cl LateralTheory.CohomologicalPurity.Cl.Flq
namespace LateralTheory.CohomologicalPurity.Cl.Flq
theorem _root_.solution : LeafTop := by
  intro R _ K X U n c' hc'
  obtain ⟨h1, h2⟩ := (mem_Zc c').1 hc'
  refine ⟨Sec.res X.topIso.inv c', (mem_Zc _).2 ⟨?_, ?_⟩, ?_⟩
  · have : IsIso (⊤ : X.Opens).ι := by rw [← Scheme.topIso_hom]; infer_instance
    have e : U.ι ≫ X.topIso.inv = inv ((⊤ : X.Opens).ι ∣_ U) ≫ ((⊤ : X.Opens).ι ⁻¹ᵁ U).ι := by
      rw [← cancel_mono X.topIso.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc,
        Scheme.topIso_hom, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc]
    rw [etale_sheaf_sections_restrict_restrict_eq_restrict_comp, e, ← etale_sheaf_sections_restrict_restrict_eq_restrict_comp, h1, etale_sheaf_sections_restriction_of_zero_eq_zero]
  · rw [etale_sheaf_sections_map_restrict_comm, h2, etale_sheaf_sections_restriction_of_zero_eq_zero]
  · intro V
    rw [etale_sheaf_sections_restrict_restrict_eq_restrict_comp]
    congr 1
    rw [← cancel_mono X.topIso.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id, Scheme.topIso_hom,
      Scheme.homOfLE_ι]
end LateralTheory.CohomologicalPurity.Cl.Flq
