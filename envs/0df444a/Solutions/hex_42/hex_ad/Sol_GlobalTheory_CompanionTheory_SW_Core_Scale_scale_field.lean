-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.Core.Scale.scale_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:37:26.563371+00:00
-- url     : https://prove2.me/submissions/ed781e7d-5dfe-45ae-8ed9-3ce051cfe461

import Mathlib
import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_46.hex_a1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopologyStatement
import Definitions.hex_bc.hex_c2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicHaarMeasureScaling
import Theorems.hex_fc.hex_75.Thm_GlobalTheory_CompanionTheory_SW_Core_Scale_uF_val
import Theorems.hex_2c.hex_bc.Thm_GlobalTheory_CompanionTheory_SW_Core_Scale_isOpen_image_mul
import Theorems.hex_19.hex_67.Thm_GlobalTheory_CompanionTheory_SW_Core_Scale_scale_unit
import Theorems.hex_5c.hex_3c.Thm_GlobalTheory_CompanionTheory_SW_Core_Scale_mass_mul_int
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_9c.hex_0d.Thm_GlobalTheory_T_mem_Oh_iff_and_nat_mul_properties
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open NumberField IsDedekindDomain MeasureTheory Matrix Topology GlobalTheory.CompanionTheory.SW.Core
open scoped ENNReal NNReal MatrixGroups
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.Core GlobalTheory.CompanionTheory.SW.Core.Scale
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.SW.Core.Scale
theorem _root_.solution [MeasurableSpace (A F)] [BorelSpace (A F)] (lf : Measure (A F))
    (hlf : lf.IsAddHaarMeasure) (h1 : lf (Oh F) = 1) (c : F) (hc : c ≠ 0) (s : Set (A F))
    (hs : MeasurableSet s) :
    lf ((fun x => algebraMap F (A F) c * x) '' s) =
      ENNReal.ofReal (|((Algebra.norm ℚ c : ℚ) : ℝ)|⁻¹) * lf s := by
  have hOo := (GlobalTheory.T.mem_Oh_iff_and_nat_mul_properties F).2.2.2.2.1
  obtain ⟨x, y, hy, hxy⟩ := IsFractionRing.div_surjective (A := 𝓞 F) c
  have hxy' : (x : F) / (y : F) = c := hxy
  have hy0 : y ≠ 0 := nonZeroDivisors.ne_zero hy
  have hyF : (y : F) ≠ 0 := fun h => hy0 (RingOfIntegers.coe_injective (by simpa using h))
  have hxF : (x : F) ≠ 0 := by
    intro h
    rw [h, zero_div] at hxy'
    exact hc hxy'.symm
  have hx0 : x ≠ 0 := fun h => hxF (by simp [h])
  have hnx : (Algebra.norm ℤ x).natAbs ≠ 0 := by
    simpa [Algebra.norm_eq_zero_iff] using hx0
  have hny : (Algebra.norm ℤ y).natAbs ≠ 0 := by
    simpa [Algebra.norm_eq_zero_iff] using hy0
  have hcy : (fun z => algebraMap F (A F) (x : F) * z) '' Oh F =
      (fun z => algebraMap F (A F) c * z) ''
        ((fun z => algebraMap F (A F) (y : F) * z) '' Oh F) := by
    rw [Set.image_image]
    refine Set.image_congr fun z _ => ?_
    rw [← mul_assoc, ← map_mul, ← hxy']
    congr 2
    field_simp
  have hm : MeasurableSet ((fun z => algebraMap F (A F) (y : F) * z) '' Oh F) :=
    (isOpen_image_mul (uF (y : F) hyF) hOo).measurableSet
  have h2 := scale_unit lf hlf h1 (uF c hc) _ hm
  simp only [uF_val] at h2
  rw [← hcy, mass_mul_int lf hlf h1 x hxF, mass_mul_int lf hlf h1 y hyF] at h2
  have hφ : lf ((fun z => algebraMap F (A F) c * z) '' Oh F) =
      ENNReal.ofReal (|((Algebra.norm ℚ c : ℚ) : ℝ)|⁻¹) := by
    have hnorm : |((Algebra.norm ℚ c : ℚ) : ℝ)|⁻¹ =
        ((Algebra.norm ℤ y).natAbs : ℝ) / ((Algebra.norm ℤ x).natAbs : ℝ) := by
      have hmul : Algebra.norm ℚ c * Algebra.norm ℚ (y : F) = Algebra.norm ℚ (x : F) := by
        rw [← map_mul, ← hxy']
        congr 1
        field_simp
      rw [← Algebra.coe_norm_int, ← Algebra.coe_norm_int] at hmul
      have hmulR : ((Algebra.norm ℚ c : ℚ) : ℝ) * ((Algebra.norm ℤ y : ℤ) : ℝ) =
          ((Algebra.norm ℤ x : ℤ) : ℝ) := by
        exact_mod_cast congrArg (fun q : ℚ => (q : ℝ)) hmul
      have hYp : (0 : ℝ) < ((Algebra.norm ℤ y).natAbs : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hny
      have hXp : (0 : ℝ) < ((Algebra.norm ℤ x).natAbs : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hnx
      have habs : |((Algebra.norm ℚ c : ℚ) : ℝ)| * ((Algebra.norm ℤ y).natAbs : ℝ) =
          ((Algebra.norm ℤ x).natAbs : ℝ) := by
        rw [Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs, ← abs_mul, hmulR]
      rw [← habs]
      have hC : |((Algebra.norm ℚ c : ℚ) : ℝ)| ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at habs
        exact hXp.ne habs
      field_simp
    rw [hnorm, ENNReal.ofReal_div_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hnx),
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, div_eq_mul_inv]
    have hyne : (((Algebra.norm ℤ y).natAbs : ℝ≥0∞)) ≠ 0 := by exact_mod_cast hny
    have hyt : (((Algebra.norm ℤ y).natAbs : ℝ≥0∞)) ≠ ∞ := ENNReal.natCast_ne_top _
    rw [h2, mul_left_comm, ENNReal.mul_inv_cancel hyne hyt, mul_one]
  have h3 := scale_unit lf hlf h1 (uF c hc) s hs
  simp only [uF_val] at h3
  rw [h3, hφ]
end GlobalTheory.CompanionTheory.SW.Core.Scale
