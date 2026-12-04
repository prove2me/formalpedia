-- Prove2me | solution 1 for Formalism.L2.Col.ciGrp_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:05:01.424297+00:00
-- url     : https://prove2.me/submissions/5ee9ba3a-ce63-4999-a9f9-d73cd9433f36

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_18.hex_a3.Def_Formalism_LocalToGlobal_Columns_AtTOwedC
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
import Theorems.hex_d9.hex_6a.Thm_Formalism_L2_Col_ciQ_ne_zero
import Theorems.hex_61.hex_43.Thm_Formalism_L2_Col_ciIntAt_zero
import Theorems.hex_b0.hex_27.Thm_Formalism_L2_Col_ciIntAt_one
import Theorems.hex_fc.hex_15.Thm_Formalism_L2_Col_ciIntAt_sub
import Theorems.hex_4d.hex_0b.Thm_Formalism_L2_Col_redP_sum
import Theorems.hex_37.hex_3c.Thm_Formalism_L2_Col_ciMem_stdAt
import Theorems.hex_6f.hex_22.Thm_Formalism_L2_Col_ciInX_apply
import Theorems.hex_24.hex_ca.Thm_Formalism_L2_Col_ciInX_castAdd
import Theorems.hex_2b.hex_15.Thm_Formalism_L2_Col_ciFPos
import Theorems.hex_71.hex_f0.Thm_Formalism_L2_Col_ciFIdx
import Theorems.hex_07.hex_c7.Thm_Formalism_L2_Col_ciScE_lt
import Theorems.hex_36.hex_7c.Thm_Formalism_L2_Col_ciMem_flagG
import Theorems.hex_17.hex_18.Thm_Formalism_L2_Col_ciLift_one
import Theorems.hex_95.hex_5e.Thm_Formalism_L2_Col_ciLiftM_apply
import Theorems.hex_ab.hex_2f.Thm_Formalism_L2_Col_ciLiftM_det_ne
import Theorems.hex_7a.hex_27.Thm_Formalism_L2_Col_ciLiftM_int
import Theorems.hex_5e.hex_e9.Thm_Formalism_L2_Col_ciLiftM_red
import Theorems.hex_5a.hex_b5.Thm_Formalism_L2_Col_ciLiftM_inv_int
import Theorems.hex_af.hex_ac.Thm_Formalism_L2_Col_ciLiftM_blockTriangular
import Theorems.hex_bb.hex_31.Thm_Formalism_L2_Col_ciExtM_mul
import Theorems.hex_4d.hex_b4.Thm_Formalism_L2_Col_ciExtM_one
import Theorems.hex_43.hex_1f.Thm_Formalism_L2_Col_ciEquiv_apply
import Theorems.hex_5d.hex_8e.Thm_Formalism_L2_Col_ciEquiv_stab
import Theorems.hex_10.hex_db.Thm_Formalism_L2_Col_ciExtM_inX
import Theorems.hex_2e.hex_51.Thm_Formalism_L2_Col_ciExtM_fix
import Theorems.hex_81.hex_98.Thm_Formalism_L2_Col_ciExtM_maps
import Theorems.hex_43.hex_81.Thm_Formalism_L2_Col_extended_matrix_in_reduction
import Theorems.hex_02.hex_e9.Thm_Formalism_L2_Col_ciFine_zero
import Theorems.hex_df.hex_02.Thm_Formalism_L2_Col_ciHe_flag
import Theorems.hex_0d.hex_d9.Thm_Formalism_L2_Col_ciBvecG
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (hu : ((q : ℕ) : 𝓞 E) ∉ P.asIdeal ^ 2) {k₀ r0 t n c a : ℕ} {bl : List ℕ}
    (hfr : c = 0 ∨ k₀ = n) (hr0 : r0 ≤ n + c) (hsa : ∀ s, s < r0 → s < n → s < a)
    (hst : ∀ i, r0 + i * t ≤ a ∨ n ≤ r0 + i * t) (hbar : GL (Fin n) (𝓞 E ⧸ P.asIdeal))
    (hh : hbar ∈ uniUT n (𝓞 E ⧸ P.asIdeal) a bl) :
    ∃ g ∈ Loc.prX (Loc.Cbe (LocE.JG P q k₀ r0 t n c) 1), ∀ x ∈ stdAt E n P, redV P (g x) = hbar.1.mulVec (redV P x) := by
  have hq0 := ciQ_ne_zero hu
  set G := ciLiftM P hbar.1 with hGdef
  have hdet : IsUnit G.det := isUnit_iff_ne_zero.2 (ciLiftM_det_ne hbar)
  have hG1 : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G hdet
  have hG2 : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul G hdet
  have hE1 : ciExtM c G * ciExtM c G⁻¹ = 1 := by rw [← ciExtM_mul, hG1, ciExtM_one]
  have hE2 : ciExtM c G⁻¹ * ciExtM c G = 1 := by rw [← ciExtM_mul, hG2, ciExtM_one]
  have hbt : (hbar.1 : Matrix (Fin n) (Fin n) (𝓞 E ⧸ P.asIdeal)).BlockTriangular (fun i => fine a bl i.1) := hh.1
  have hdiag : ∀ i : Fin n, i.1 < a → (hbar.1 : Matrix (Fin n) (Fin n) (𝓞 E ⧸ P.asIdeal)) i i = 1 := hh.2
  have hGt : G.BlockTriangular (fun i => fine a bl i.1) := ciLiftM_blockTriangular hbt
  have : Invertible G := Matrix.invertibleOfIsUnitDet G hdet
  have hGit : G⁻¹.BlockTriangular (fun i => fine a bl i.1) := Matrix.blockTriangular_inv_of_blockTriangular hGt
  have hGi : ∀ i j, IntAt P (G i j) := ciLiftM_int _
  have hGii : ∀ i j, IntAt P (G⁻¹ i j) := ciLiftM_inv_int hbar
  have hsX : ∀ s, s < r0 ∨ (∃ i, s = r0 + i * t) → s ≤ a ∨ n ≤ s := by
    rintro s (hs | ⟨i, rfl⟩)
    · by_cases hsn : s < n
      · exact Or.inl (hsa s hs hsn).le
      · exact Or.inr (by omega)
    · exact hst i
  have hstab : ∀ s, s < r0 ∨ (∃ i, s = r0 + i * t) →
      ciEquiv (ciExtM c G) (ciExtM c G⁻¹) hE1 hE2 ∈ stabL E (n + c) (LocE.flagG P q k₀ n c s) := by
    intro s hs
    refine ciEquiv_stab (fun v hv => ?_) (fun v hv => ?_)
    · unfold LocE.flagG at hv ⊢
      exact ciExtM_maps hq0 G _ (ciHe_flag hfr G hGi hGt (hsX s hs)) v hv
    · unfold LocE.flagG at hv ⊢
      exact ciExtM_maps hq0 G⁻¹ _ (ciHe_flag hfr G⁻¹ hGii hGit (hsX s hs)) v hv
  refine ⟨ciEquiv G G⁻¹ hG1 hG2, ⟨ciEquiv (ciExtM c G) (ciExtM c G⁻¹) hE1 hE2, ⟨extended_matrix_in_reduction G G⁻¹ hE1 hE2, ?_⟩, fun x => ?_⟩,
    fun x hx => ?_⟩
  · simp only [inv_one]
    refine Subgroup.mem_inf.2 ⟨?_, ?_⟩
    · show _ ∈ stabL E (n + c) (LocE.sclLat P q (n + c) (LocE.scE n fun i => i + 1))
      have he : ∀ (A : Matrix (Fin n) (Fin n) E), (∀ i j, IntAt P (A i j)) → ∀ l l' : Fin n,
          IntAt P (A l l' * (q : E) ^ (LocE.scE n (fun i => i + 1) l'.1 - LocE.scE n (fun i => i + 1) l.1)) := by
        intro A hA l l'
        rw [ciScE_lt _ l.2, ciScE_lt _ l'.2, sub_self, zpow_zero, mul_one]
        exact hA _ _
      exact ciEquiv_stab (fun v hv => ciExtM_maps hq0 G _ (he G hGi) v hv) (fun v hv => ciExtM_maps hq0 G⁻¹ _ (he G⁻¹ hGii) v hv)
    · refine ⟨fun s hs => hstab s (Or.inr hs), fun s hs => ⟨hstab s (Or.inl hs), ?_⟩⟩
      by_cases hsn : s < n
      · have hb := ciBvecG (E := E) (q := q) (k₀ := k₀) (c := c) hfr ⟨s, hsn⟩
        simp only at hb
        rw [hb, ciEquiv_apply, ciExtM_inX, ← map_sub, ciMem_flagG]
        intro m
        refine Fin.addCases (fun l => ?_) (fun j => ?_) m
        · rw [ciInX_castAdd, Fin.val_castAdd, ciScE_lt _ l.2, ciFPos hfr (show l.1 < n + c by omega), zero_add]
          have hv : ((G.mulVec (Pi.single (⟨s, hsn⟩ : Fin n) (1 : E)) - Pi.single (⟨s, hsn⟩ : Fin n) (1 : E) : Fin n → E) l) =
              G l ⟨s, hsn⟩ - (Pi.single (⟨s, hsn⟩ : Fin n) (1 : E) : Fin n → E) l := by
            simp [Pi.single_apply]
          rw [hv]
          by_cases hsl : s ≤ l.1
          · rcases Nat.eq_or_lt_of_le hsl with h | h
            · have hl : l = ⟨s, hsn⟩ := Fin.ext h.symm
              subst hl
              rw [Pi.single_eq_same, hGdef, ciLiftM_apply, hdiag _ (hsa s hs hsn), ciLift_one, map_one, sub_self, mul_zero]
              exact ciIntAt_zero
            · have hl : l ≠ ⟨s, hsn⟩ := fun h' => by rw [h'] at h; simp at h
              rw [ciFine_zero hGt (show (⟨s, hsn⟩ : Fin n).1 < a from hsa s hs hsn) h, Pi.single_eq_of_ne hl, sub_zero, mul_zero]
              exact ciIntAt_zero
          · rw [if_neg hsl, zpow_zero, inv_one, one_mul]
            by_cases hl : l = ⟨s, hsn⟩
            · rw [hl, Pi.single_eq_same]; exact ciIntAt_sub (hGi _ _) ciIntAt_one
            · rw [Pi.single_eq_of_ne hl, sub_zero]; exact hGi _ _
        · rw [ciInX_apply, dif_neg (by simp), mul_zero]
          exact ciIntAt_zero
      · have hfix : ciEquiv (ciExtM c G) (ciExtM c G⁻¹) hE1 hE2 (LocE.bvecG E q k₀ n c s) = LocE.bvecG E q k₀ n c s := by
          rw [ciEquiv_apply, ciExtM_fix]
          intro l
          unfold LocE.bvecG Loc.eN
          rw [ciFIdx hfr (show s < n + c by omega), Pi.smul_apply, if_neg (by simp; omega), smul_zero]
        rw [hfix, sub_self]
        exact zero_mem _
  · rw [ciEquiv_apply, ciEquiv_apply, ciExtM_inX]
  · funext l
    have hx' := (ciMem_stdAt P x).1 hx
    simp only [redV, ciEquiv_apply, Matrix.mulVec, dotProduct]
    rw [redP_sum _ _ (fun l' _ => (hGi _ _).mul (hx' _))]
    refine Finset.sum_congr rfl fun l' _ => ?_
    rw [reduction_mul (hGi _ _) (hx' _), ciLiftM_red]
end Formalism.L2.Col
