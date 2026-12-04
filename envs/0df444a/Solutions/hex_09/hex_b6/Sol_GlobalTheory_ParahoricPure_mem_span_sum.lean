-- Prove2me | solution 1 for GlobalTheory.ParahoricPure.mem_span_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T11:58:22.885744+00:00
-- url     : https://prove2.me/submissions/a1381f36-665d-4135-9251-7945304bd9f6

import Mathlib
import Definitions.hex_41.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasShape
import Definitions.hex_39.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ParahoricSchwartzVanishOffTranslates
import Definitions.hex_15.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinsumCharDetFixHyperplaneEqZero
import Definitions.hex_3e.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ParahoricSchwartzMemSpanDatumTranslates
import Theorems.hex_ce.hex_8d.Thm_GlobalTheory_ParahoricPure_mem_ball_iff
import Theorems.hex_f4.hex_6e.Thm_GlobalTheory_ParahoricPure_map_diag
import Theorems.hex_10.hex_95.Thm_GlobalTheory_ParahoricPure_isUnit_diag
import Theorems.hex_66.hex_17.Thm_GlobalTheory_ParahoricPure_diag_mem_ball_iff
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_d5.hex_7c.Thm_GlobalTheory_LGrp_LeviDatum_IndSpace_law
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_a7.hex_e6.Thm_GlobalTheory_finsum_char_det_fix_hyperplane_eq_zero
import Theorems.hex_61.hex_90.Thm_GlobalTheory_parahoric_schwartz_mem_span_translates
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
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LFun.val_inv
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
open GlobalTheory.DownLift.GenFinite
open GlobalTheory.DownLift.SplitCoef
open GlobalTheory GlobalTheory.ParahoricPure
namespace GlobalTheory.ParahoricPure
theorem _root_.solution (O K : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Finite (IsLocalRing.ResidueField O)] [Field K] [Algebra O K] [IsFractionRing O K] (r t : ℕ)
    (ϖ : O) (hϖ : Irreducible ϖ) (ξ : (IsLocalRing.ResidueField O)ˣ →* ℂˣ) (hξ : ξ ≠ 1)
    (Φ Φ₀ : Matrix (Fin r ⊕ Fin t) (Fin r) K → ℂ)
    (H0 : ∀ (z : Matrix (Fin r ⊕ Fin t) (Fin r) O) (u : (IsLocalRing.ResidueField O)ˣ),
      (z.map (IsLocalRing.residue O)).toRows₂ = 0 →
      (u : IsLocalRing.ResidueField O) = (z.map (IsLocalRing.residue O)).toRows₁.det →
      Φ₀ (z.map (algebraMap O K)) = ((ξ u : ℂˣ) : ℂ)⁻¹)
    (H1 : ∀ m, Φ₀ m ≠ 0 → ∃ z : Matrix (Fin r ⊕ Fin t) (Fin r) O, m = z.map (algebraMap O K) ∧
      (z.map (IsLocalRing.residue O)).toRows₂ = 0 ∧ IsUnit (z.map (IsLocalRing.residue O)).toRows₁.det)
    (H2 : ∃ N : ℕ, (∀ m (z : Matrix (Fin r ⊕ Fin t) (Fin r) O), Φ (m + (ϖ ^ N • z).map (algebraMap O K)) = Φ m) ∧
      ∀ m, Φ m ≠ 0 → ∃ z : Matrix (Fin r ⊕ Fin t) (Fin r) O, algebraMap O K (ϖ ^ N) • m = z.map (algebraMap O K))
    (H3 : ∀ h : GL (Fin r ⊕ Fin t) O, (h.val.map (IsLocalRing.residue O)).toBlocks₂₁ = 0 →
      ∀ m m' : Matrix (Fin r ⊕ Fin t) (Fin r) K,
        Φ (h.val.map (algebraMap O K) * m) * Φ₀ m' = Φ m * Φ₀ (h.val.map (algebraMap O K) * m')) :
    Φ ∈ Submodule.span ℂ {Ψ | ∃ γ : GL (Fin r) K, Ψ = fun m => Φ₀ (m * γ.val)} := by
  classical
  have hm := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ
  set e : Matrix (Fin r ⊕ Fin t) (Fin r) O := Matrix.fromRows 1 0 with he
  have her : e.map (IsLocalRing.residue O) = Matrix.fromRows 1 0 :=
    (mem_ball_iff (K := K) hϖ e).1 ⟨0, by simp [he]⟩
  have law : ∀ h : GL (Fin r ⊕ Fin t) O, (h.val.map (IsLocalRing.residue O)).toBlocks₂₁ = 0 →
      ∀ u : (IsLocalRing.ResidueField O)ˣ,
        (u : IsLocalRing.ResidueField O) = (h.val.map (IsLocalRing.residue O)).toBlocks₁₁.det →
        ∀ m, Φ (h.val.map (algebraMap O K) * m) = ((ξ u : ℂˣ) : ℂ)⁻¹ * Φ m := by
    intro h hh u hu m
    have h1 := H3 h hh m (e.map (algebraMap O K))
    have h2 : (h.val * e).map (IsLocalRing.residue O) =
        Matrix.fromRows (h.val.map (IsLocalRing.residue O)).toBlocks₁₁ 0 := by
      rw [Matrix.map_mul, her]
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks (h.val.map (IsLocalRing.residue O)), Matrix.fromBlocks_mul_fromRows]
      simp [hh]
    rw [H0 e 1 (by simp [her]) (by simp [her]), ← Matrix.map_mul, H0 (h.val * e) u (by simp [h2]) (by simp [h2, hu])] at h1
    simpa [mul_comm] using h1
  have lawD : ∀ (L : Matrix (Fin r) (Fin r) O) (g : GL (Fin r) (IsLocalRing.ResidueField O)),
      L.map (IsLocalRing.residue O) = g.val → ∀ m,
      Φ ((Matrix.fromBlocks L 0 0 (1 : Matrix (Fin t) (Fin t) O)).map (algebraMap O K) * m) =
        ((ξ (Matrix.GeneralLinearGroup.det g) : ℂˣ) : ℂ)⁻¹ * Φ m := by
    intro L g hg m
    have := law (isUnit_diag (t := t) L g hg).unit (by rw [IsUnit.unit_spec, map_diag]; simp)
      (Matrix.GeneralLinearGroup.det g) (by rw [IsUnit.unit_spec, map_diag, hg]; simp) m
    rwa [IsUnit.unit_spec] at this
  have hspan := GlobalTheory.parahoric_schwartz_mem_span_translates O K r t ϖ hϖ Φ H2 ?_ ?_
  rotate_left
  · intro h ha hb x
    have := law h ?_ 1 ?_ x
    · simpa using this
    · ext a b
      simp only [Matrix.toBlocks₂₁, Matrix.of_apply, Matrix.map_apply, Matrix.zero_apply]
      rw [IsLocalRing.residue_eq_zero_iff, hm]; exact hb a b
    · have : (h.val.map (IsLocalRing.residue O)).toBlocks₁₁ = 1 := by
        ext a b
        have := ha a b
        rw [← hm, ← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero] at this
        simp only [Matrix.toBlocks₁₁, Matrix.of_apply, Matrix.map_apply, this]
        simp [Matrix.one_apply, apply_ite (IsLocalRing.residue O)]
      simp [this]
  · intro a ha lift hl x
    have h0 := GlobalTheory.finsum_char_det_fix_hyperplane_eq_zero (IsLocalRing.ResidueField O) r ξ⁻¹ (inv_ne_one.2 hξ) a ha
    rw [finsum_mem_congr rfl (fun g _ => lawD (lift g) g (hl g) x), ← finsum_mem_mul]
    simp only [MonoidHom.inv_apply, Units.val_inv_eq_inv_val] at h0
    rw [h0, zero_mul]
  have hsurj : ∀ g : GL (Fin r) (IsLocalRing.ResidueField O), ∃ L : Matrix (Fin r) (Fin r) O,
      L.map (IsLocalRing.residue O) = g.val := by
    intro g
    have hs' : ∀ i j, ∃ o : O, IsLocalRing.residue O o = g.val i j :=
      fun i j => IsLocalRing.residue_surjective _
    choose L hL using hs'
    exact ⟨Matrix.of L, by ext i j; exact hL i j⟩
  choose lift hl using hsurj
  letI : Fintype (GL (Fin r) (IsLocalRing.ResidueField O)) := Fintype.ofFinite _
  let D : GL (Fin r) (IsLocalRing.ResidueField O) → Matrix (Fin r ⊕ Fin t) (Fin r ⊕ Fin t) K := fun g =>
    (Matrix.fromBlocks (lift g) 0 0 (1 : Matrix (Fin t) (Fin t) O)).map (algebraMap O K)
  let A : (Matrix (Fin r ⊕ Fin t) (Fin r) K → ℂ) →ₗ[ℂ] (Matrix (Fin r ⊕ Fin t) (Fin r) K → ℂ) :=
    ∑ g, ((ξ (Matrix.GeneralLinearGroup.det g) : ℂˣ) : ℂ) • LinearMap.funLeft ℂ ℂ (fun x => D g * x)
  have hA : ∀ Ψ x, A Ψ x = ∑ g, ((ξ (Matrix.GeneralLinearGroup.det g) : ℂˣ) : ℂ) * Ψ (D g * x) := by
    intro Ψ x
    simp [A, LinearMap.sum_apply, Finset.sum_apply, LinearMap.funLeft_apply]
  have hAΦ : A Φ = (Fintype.card (GL (Fin r) (IsLocalRing.ResidueField O)) : ℂ) • Φ := by
    funext x
    rw [hA]
    simp only [D, lawD _ _ (hl _)]
    simp [← mul_assoc]
  have key : ∀ y : Matrix (Fin r ⊕ Fin t) (Fin r) K,
      ∑ g, ((ξ (Matrix.GeneralLinearGroup.det g) : ℂˣ) : ℂ) *
        (if ∃ z : Matrix (Fin r ⊕ Fin t) (Fin r) O, D g * y = (e + ϖ • z).map (algebraMap O K) then 1 else 0) = Φ₀ y := by
    intro y
    by_cases hy : ∃ g, ∃ z : Matrix (Fin r ⊕ Fin t) (Fin r) O, D g * y = (e + ϖ • z).map (algebraMap O K)
    · obtain ⟨g, hg⟩ := hy
      obtain ⟨w, rfl⟩ : ∃ w : Matrix (Fin r ⊕ Fin t) (Fin r) O, y = w.map (algebraMap O K) := by
        obtain ⟨z, hz⟩ := hg
        obtain ⟨U, hU⟩ := isUnit_diag (t := t) (lift g) g (hl g)
        refine ⟨(U⁻¹).val * (e + ϖ • z), ?_⟩
        rw [Matrix.map_mul, ← hz]
        simp only [D]
        rw [← hU, ← Matrix.mul_assoc, ← Matrix.map_mul, Units.inv_mul]
        simp [Matrix.map_one]
      have hg' := (diag_mem_ball_iff hϖ (lift g) w).1 hg
      rw [hl] at hg'
      rw [Finset.sum_eq_single g, if_pos hg, mul_one,
        H0 w (Matrix.GeneralLinearGroup.det g)⁻¹ hg'.2]
      · simp
      · have := congrArg Matrix.det hg'.1
        rw [Matrix.det_mul, Matrix.det_one] at this
        rw [Units.val_inv_eq_inv_val, Matrix.GeneralLinearGroup.val_det_apply]
        exact (eq_inv_of_mul_eq_one_right this).symm
      · intro g' _ hne
        rw [if_neg, mul_zero]
        intro h'
        have h2 := ((diag_mem_ball_iff hϖ (lift g') w).1 h').1
        rw [hl] at h2
        apply hne
        ext1
        exact Matrix.left_inv_eq_left_inv h2 hg'.1
      · simp
    · rw [Finset.sum_eq_zero (fun g _ => by rw [if_neg (fun h => hy ⟨g, h⟩), mul_zero])]
      by_contra h0
      obtain ⟨w, rfl, h2, h1⟩ := H1 y (Ne.symm h0)
      obtain ⟨g, hg⟩ := (Matrix.isUnit_iff_isUnit_det _).2 h1
      refine hy ⟨g⁻¹, (diag_mem_ball_iff hϖ (lift g⁻¹) w).2 ⟨?_, h2⟩⟩
      rw [hl, ← hg, Units.inv_mul]
  have hc : (Fintype.card (GL (Fin r) (IsLocalRing.ResidueField O)) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [← Submodule.smul_mem_iff _ hc, ← hAΦ]
  refine Submodule.mem_comap.1 ((Submodule.span_le (p := Submodule.comap A _)).2 ?_ hspan)
  rintro Ψ ⟨γ, rfl⟩
  refine Submodule.subset_span ⟨γ, ?_⟩
  funext x
  rw [hA, ← key]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [Set.indicator_apply, Set.mem_setOf_eq, Matrix.mul_assoc]
  congr
end GlobalTheory.ParahoricPure
