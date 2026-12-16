-- Prove2me | solution 1 for GlobalTheory.JR.UnitStep.submonoid_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T03:40:41.711545+00:00
-- url     : https://prove2.me/submissions/55211705-f78b-4741-b694-fdc7317e8e87

import Mathlib
import Definitions.hex_5f.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsTestRep
import Definitions.hex_a2.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetRallisUnitMatchStepOfOneLeNormStatement
import Definitions.hex_d8.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetRallisMatchOfDenseSeparableStatement
import Definitions.hex_3c.hex_35.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PartialFourierPreservesTestFixesUnitStatement
import Definitions.hex_15.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_Sl2GeneratedWeylUnipotentStatement
import Definitions.hex_fc.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWeilRepSL2GlBorderedBlockStatement
import Definitions.hex_86.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWeilRepSL2HermitianBlockStatement
import Definitions.hex_29.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedStandardAddCharConductorPropertiesStatement
import Definitions.hex_fd.hex_42.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetRallisMatchingAddStatement
import Definitions.hex_0d.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetRallisUnitMatchSucc
import Theorems.hex_a2.hex_b2.Thm_GlobalTheory_JR_UnitStep_wS_inv
import Theorems.hex_1e.hex_26.Thm_GlobalTheory_JR_UnitStep_nS_inv
import Theorems.hex_3b.hex_81.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mul_mem
import Theorems.hex_40.hex_31.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mul_mem
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_fc.hex_33.Thm_GlobalTheory_NormSignInert_norm_neg
import Theorems.hex_07.hex_21.Thm_GlobalTheory_PlaceModel_IsBichar_neg_mul
import Theorems.hex_82.hex_0f.Thm_GlobalTheory_T_closure_weyl_and_integral_unipotents_eq_univ
import Theorems.hex_98.hex_66.Thm_PI_PolynomialProperness_GN_mul_mem
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.JR Matrix MeasureTheory Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.JR GlobalTheory.JR.UnitStep
variable {F E : Type} [NontriviallyNormedField F] [NontriviallyNormedField E] [NormedAlgebra F E] [StarRing E]
variable (E)
namespace GlobalTheory.JR.UnitStep
theorem _root_.solution [Unram F E] (S : Submonoid (SpecialLinearGroup (Fin 2) F)) (hw : wS F ∈ S)
    (hn : ∀ t : F, (∀ y : F, ‖y‖ < 1 → ‖t * y‖ ≤ 1) → nS t ∈ S) (x : SpecialLinearGroup (Fin 2) F) : x ∈ S := by
  have hgen := GlobalTheory.T.closure_weyl_and_integral_unipotents_eq_univ F E
  have hx : x ∈ Subgroup.closure ({wS F} ∪ {g | ∃ t : F, (∀ y : F, ‖y‖ < 1 → ‖t * y‖ ≤ 1) ∧ g = nS t}) := by
    rw [hgen]; trivial
  rw [← Subgroup.mem_toSubmonoid, Subgroup.closure_toSubmonoid] at hx
  refine (Submonoid.closure_le (S := S)).2 ?_ hx
  rintro g ((hg | ⟨t, ht, rfl⟩) | hg)
  · rw [Set.mem_singleton_iff.1 hg]; exact hw
  · exact hn t ht
  · rcases hg with hg | ⟨t, ht, hg⟩
    · rw [Set.mem_singleton_iff] at hg
      rw [← inv_inv g, hg, wS_inv]; exact S.mul_mem (S.mul_mem hw hw) hw
    · rw [← inv_inv g, hg, nS_inv]
      exact hn (-t) (fun y hy => by rw [neg_mul, norm_neg]; exact ht y hy)
end GlobalTheory.JR.UnitStep
