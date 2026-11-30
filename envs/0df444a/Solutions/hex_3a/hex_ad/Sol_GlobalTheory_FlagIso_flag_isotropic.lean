-- Prove2me | solution 1 for GlobalTheory.FlagIso.flag_isotropic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T01:51:31.227647+00:00
-- url     : https://prove2.me/submissions/e0334eee-3b90-4093-b7b5-38c89d34712e

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_38.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualPropertiesStatement
import Definitions.hex_e4.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalLatticeFiltrationSizePropertiesStatement
import Definitions.hex_a1.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrthogonalCanonicalFiltrationStepsAutPointStatement
import Definitions.hex_78.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalLatticeFlagIsotropicSelfDual
import Theorems.hex_67.hex_25.Thm_GlobalTheory_FlagIso_exists_extension
import Theorems.hex_59.hex_46.Thm_GlobalTheory_FlagIso_hR_apply
import Theorems.hex_b7.hex_99.Thm_GlobalTheory_FlagIso_hform_star
import Theorems.hex_93.hex_b2.Thm_GlobalTheory_FlagIso_exists_hR_eq
import Theorems.hex_d4.hex_7a.Thm_GlobalTheory_FlagIso_star_mem_range
import Theorems.hex_ac.hex_bc.Thm_GlobalTheory_FlagIso_rkK_le_rkR
import Theorems.hex_a7.hex_be.Thm_GlobalTheory_FlagIso_mem_perpIn
import Theorems.hex_cd.hex_89.Thm_GlobalTheory_FlagIso_hform_span
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_00.hex_03.Thm_GlobalTheory_Count_PerpStep_star_mem_range
import Theorems.hex_54.hex_87.Thm_GlobalTheory_T_autPointLatticeIntersection_selfDual_properties
import Theorems.hex_0e.hex_17.Thm_GlobalTheory_T_canonicalLatticeFiltration_size_properties
import Theorems.hex_2c.hex_7d.Thm_GlobalTheory_T_orthogonal_canonicalFiltration_steps_autPoint
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
noncomputable section
open GlobalTheory GlobalTheory.FlagIso
variable (I : AutInst)
namespace GlobalTheory.FlagIso
theorem _root_.solution : ∀ (I : AutInst) (x : I.GA), (∀ y ∈ stepLt I x (1 / 2), ∀ z ∈ stepLt I x (1 / 2), Formalism.UG.hform (starRingEnd I.E) I.J y z = 0) ∧ (∀ v, rkK (stepLt I x (1 / 2)) ≤ rkR (I.ε v)) ∧ ∀ R : Submodule (𝓞 I.E) (Fin I.n → I.E), IsSat (Formalism.HermitianLatticesTheory.realize (bas I) (frm I x)) (lamX I x) R → R ≤ perpIn I x R → ∀ y ∈ Submodule.span I.E (perpIn I x R : Set (Fin I.n → I.E)), (∀ z ∈ perpIn I x R, Formalism.UG.hform (starRingEnd I.E) I.J z y ∈ (algebraMap (𝓞 I.E) I.E).range) → ∃ y' ∈ perpIn I x R, y - y' ∈ Submodule.span I.E (R : Set (Fin I.n → I.E)) := by
  intro I x
  obtain ⟨-, -, hd1, hd2⟩ := GlobalTheory.T.orthogonal_canonicalFiltration_steps_autPoint I x
  obtain ⟨-, hfg, hspan, hdual, -⟩ := GlobalTheory.T.autPointLatticeIntersection_selfDual_properties I x
  have hiso : ∀ y ∈ stepLt I x (1 / 2), ∀ z ∈ stepLt I x (1 / 2),
      Formalism.UG.hform (starRingEnd I.E) I.J y z = 0 := by
    intro y hy z hz
    obtain ⟨-, -, h1, h2, -⟩ := GlobalTheory.T.canonicalLatticeFiltration_size_properties I x (1 / 2) (by norm_num)
    obtain ⟨-, -, h3, -⟩ := GlobalTheory.T.canonicalLatticeFiltration_size_properties I x (1 / 2)⁻¹ (by norm_num)
    have h4 := h3 (h2 (1 / 2)⁻¹ (by norm_num) (h1 hz))
    rw [← (hd1 (1 / 2) (by norm_num)).2] at h4
    exact ((mem_perpIn I x _ z).1 h4).2 y hy
  refine ⟨hiso, rkK_le_rkR I _ hiso, fun R hR hRR y hy hint => ?_⟩
  obtain ⟨-, -, hpp, -⟩ := hd2 R R hR hR le_rfl
  obtain ⟨g, hg, hgf⟩ := exists_extension (lamX I x) (perpIn I x R) hfg hspan
    (fun c hc v hv h => by
      refine (mem_perpIn I x R v).2 ⟨hv, fun s hs => ?_⟩
      have h1 := ((mem_perpIn I x R _).1 h).2 s hs
      rw [← hR_apply, LinearMap.map_smul_of_tower] at h1
      exact (smul_eq_zero.1 h1).resolve_left hc)
    (FlagIso.hR I.J y) (fun z hz => by
      rw [hR_apply, ← hform_star _ I.J_herm]
      exact star_mem_range (hint z hz))
  obtain ⟨y', rfl⟩ := exists_hR_eq I.J I.J_det g
  have hy' : y' ∈ lamX I x := (hdual y').2 fun z hz => by
    rw [← hform_star _ I.J_herm]
    exact star_mem_range (hg z hz)
  have heq : ∀ z ∈ perpIn I x R, Formalism.UG.hform (starRingEnd I.E) I.J z y' =
      Formalism.UG.hform (starRingEnd I.E) I.J z y := fun z hz => by
    rw [← hform_star _ I.J_herm, ← hform_star _ I.J_herm y]
    exact congrArg star (hgf z ((mem_perpIn I x R z).1 hz).1 hz)
  refine ⟨y', (mem_perpIn I x R y').2 ⟨hy', fun s hs => ?_⟩, ?_⟩
  · rw [heq s (hRR hs)]
    exact hform_span I x R hy hs
  · have h1 : y - y' ∈ Submodule.span I.E (lamX I x : Set (Fin I.n → I.E)) := by rw [hspan]; trivial
    obtain ⟨c, hc⟩ := multiple_mem_span_of_mem_localization_span (nonZeroDivisors (𝓞 I.E)) I.E _ _ h1
    rw [Submodule.span_eq] at hc
    have hc' : (c : 𝓞 I.E) • (y - y') ∈ lamX I x := hc
    have h2 : (c : 𝓞 I.E) • (y - y') ∈ R := by
      rw [← hpp]
      refine (mem_perpIn I x _ _).2 ⟨hc', fun s hs => ?_⟩
      rw [← hR_apply, LinearMap.map_smul_of_tower, map_sub, hR_apply, hR_apply, heq s hs, sub_self, smul_zero]
    have hc0 : algebraMap (𝓞 I.E) I.E c ≠ 0 := by
      simpa using nonZeroDivisors.coe_ne_zero c
    have h3 := Submodule.smul_mem (Submodule.span I.E (R : Set (Fin I.n → I.E)))
      (algebraMap (𝓞 I.E) I.E c)⁻¹ (Submodule.subset_span h2)
    rwa [← algebraMap_smul I.E (c : 𝓞 I.E), smul_smul, inv_mul_cancel₀ hc0, one_smul] at h3
end GlobalTheory.FlagIso
