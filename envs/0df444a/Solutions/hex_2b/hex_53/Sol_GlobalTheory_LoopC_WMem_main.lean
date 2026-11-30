-- Prove2me | solution 1 for GlobalTheory.LoopC.WMem.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:11:16.179191+00:00
-- url     : https://prove2.me/submissions/1f63daba-3da7-4255-82ca-3d3b20fad88f

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_3f.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StandardBaseFlagComplementIntegralLatticeStatement
import Definitions.hex_fa.hex_2e.Def_Formalism_FlagUnipotentLattices_CardSubgroupsOfIndexLe
import Definitions.hex_98.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ImportsExtra
import Definitions.hex_0e.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FixedFramesPerpendicularVectors
import Theorems.hex_7b.hex_18.Thm_GlobalTheory_LoopC_WMem_exists_rep
import Theorems.hex_23.hex_60.Thm_GlobalTheory_LoopC_WMem_exists_smul_mem
import Theorems.hex_9d.hex_32.Thm_GlobalTheory_LoopC_WMem_mem_perpE
import Theorems.hex_c3.hex_59.Thm_GlobalTheory_LoopC_WMem_mem_orth
import Theorems.hex_e0.hex_6f.Thm_GlobalTheory_LoopC_WMem_hT_zero
import Theorems.hex_c6.hex_78.Thm_GlobalTheory_LoopC_WMem_hT_span
import Theorems.hex_96.hex_01.Thm_GlobalTheory_LoopC_WMem_iXY_mem
import Theorems.hex_4c.hex_b1.Thm_GlobalTheory_LoopC_WMem_mem_dual
import Theorems.hex_92.hex_14.Thm_GlobalTheory_LoopC_WMem_norm_cof
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_38.Thm_Formalism_HermitianLatticeCounting_Final_LatticeSumBounds_kernelRowSpace
import Theorems.hex_2f.hex_82.Thm_Formalism_L2_Pj_FJ_exists_smul_mem
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_45.hex_16.Thm_GlobalTheory_LoopC_Base_exists_rep
import Theorems.hex_5d.hex_44.Thm_GlobalTheory_T_standardBaseFlag_complement_integralLattice
import Theorems.hex_c9.hex_cf.Thm_GlobalTheory_UnimodQuot_exists_rep
import Theorems.hex_96.hex_63.Thm_GlobalTheory_UnimodQuot_exists_smul_mem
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
import Theorems.hex_82.hex_1c.Thm_UpperTheory_Reformulated_B_LocalSituation_exists_smul_mem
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
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.WMem
namespace GlobalTheory.LoopC.WMem
theorem _root_.solution : ∀ (D : D7) (u u' : D.what₂.Word) (F0 : Fb D u) (Λ : LatV D), Stand D u u' → IsBase D u F0 → IsRowLat D F0 Λ → IsSplit D F0 Λ → ∀ (P : LatW D) (φ : P →ₗ[𝓞 D.host.E] (hS D).V) (Z : GramM D), (∀ p, φ p ∈ XLam Λ (lf D F0)) → P ≤ L0X D Λ (lf D F0) → ∀ F' ∈ FixSet D Λ (lf D F0) ((Tu D u' : ℕ) : D.host.E) Z P φ, ∃ w : Fin (D.R.rS + 1) → (D.sp.X 0).V, (∀ b, IsWcomp D P (frame F' b) (w b) ∧ w b ∈ dualInH (D.sp.X 0).hT (perpW D (L0X D Λ (lf D F0)) P)) ∧ ((Tu D u : ℕ) : D.host.E) * (D.sp.X 0).hT (∑ b, Formalism.HermitianLatticeCounting.LatticeSumBounds.cofVec (Z.submatrix Fin.castSucc id) b • w b) (∑ b, Formalism.HermitianLatticeCounting.LatticeSumBounds.cofVec (Z.submatrix Fin.castSucc id) b • w b) = Gmat D ((Tu D u : ℕ) : D.host.E) ((Tu D u' : ℕ) : D.host.E) Z := by
  intro D u u' F0 Λ hst hb hrow hsp P φ Z hφ hP F' hF'
  obtain ⟨hW, -, hpos, hlat, -, -, -⟩ := GlobalTheory.T.standardBaseFlag_complement_integralLattice D u u' F0 Λ hst hb hrow
  obtain ⟨hlift, he', hZ, horth⟩ := hF'
  have hiso := D.sp.iXY_isom 0 (by have := D.R.two_le_m; omega)
  have han : ∀ x, (D.sp.X 0).hT x x = 0 → x = 0 := by
    intro x hx
    by_contra h0
    obtain ⟨τ⟩ : Nonempty (D.host.E →+* ℂ) := inferInstance
    have := hpos τ x h0
    simp [hx] at this
  have hex : ∀ b, ∃ w, IsWcomp D P (frame F' b) w := fun b => by
    obtain ⟨w, hw, hw'⟩ := exists_rep (D.sp.X 0).hT han (perpE D P)
      (((hS D).hT.flip (frame F' b)).comp (D.sp.iXY 0))
    exact ⟨w, hw, hw'⟩
  choose w hw using hex
  have hfΛ : ∀ b, frame F' b ∈ Λ := fun b => by
    induction b using Fin.lastCases with
    | last => simpa [FlagG.fvec] using hlift.1
    | cast j => simpa [FlagG.fvec] using he' j
  refine ⟨w, fun b => ⟨hw b, ?_, ?_⟩, ?_⟩
  · refine (mem_dual _ _ _).2 fun σ hσ => ?_
    rw [← (hw b).2 σ hσ.2]
    have huni : Formalism.HermitianLatticesTheory.dual (hS D).hT Λ = Λ := hrow.2.1.2.1
    exact (mem_dual _ _ _).1 (huni.symm ▸ hfΛ b) _ (iXY_mem D F0 Λ hb.1 hsp σ hσ.1)
  · obtain ⟨c, hc, hcw⟩ := exists_smul_mem (L0X D Λ (lf D F0)) (w b)
      (by rw [hlat.span_eq_top]; trivial)
    have hc1 : algebraMap (𝓞 D.host.E) D.host.E c ≠ 0 := by simpa using hc
    have hm : c • w b ∈ perpW D (L0X D Λ (lf D F0)) P :=
      ⟨hcw, ((perpE D P).restrictScalars (𝓞 D.host.E)).smul_mem c (hw b).1⟩
    have := Submodule.smul_mem (Submodule.span D.host.E
      (perpW D (L0X D Λ (lf D F0)) P : Set (D.sp.X 0).V)) (algebraMap (𝓞 D.host.E) D.host.E c)⁻¹
      (Submodule.subset_span hm)
    rw [← algebraMap_smul D.host.E c, smul_smul, inv_mul_cancel₀ hc1, one_smul] at this
    exact this
  · have hZ' : Zhat F0 F'.fl = Z := hZ
    subst hZ'
    set κ := Formalism.HermitianLatticeCounting.LatticeSumBounds.cofVec ((Zhat F0 F'.fl).submatrix Fin.castSucc id) with hκ
    set om : (hS D).V := ∑ b, κ b • F'.fl.fvec b with hom
    have hT0 : ((Tu D u : ℕ) : D.host.E) ≠ 0 := by
      have := hst.2.2.2.1
      exact Nat.cast_ne_zero.2 (by omega)
    have hE : ∀ a, (hS D).hT (F0.e a) om = 0 := fun a => by
      have h := congrFun (Formalism.HermitianLatticeCounting.Final.LatticeSumBounds.kernelRowSpace _ _
        ((Zhat F0 F'.fl).submatrix Fin.castSucc id)).1 a
      rw [hom, map_sum]
      simp only [map_smul, smul_eq_mul]
      rw [← hκ] at h
      simpa [Matrix.mulVec, dotProduct, Zhat, brS, FlagG.fvec, mul_comm] using h
    have hXom : ∀ x ∈ F0.X, (hS D).hT x om = 0 := fun x hx =>
      hT_span _ hx (by rintro _ ⟨a, rfl⟩; exact hE a)
    have hXz : ∀ x ∈ F0.X, (hS D).hT x F0.z = 0 := fun x hx =>
      hT_span _ hx (by rintro _ ⟨a, rfl⟩; exact F0.z_orth a)
    set ζ : D.host.E := -((hS D).hT F0.z om) / ((Tu D u : ℕ) : D.host.E) with hζ
    have hperp : om - ζ • F0.z ∈ orth (hS D) (Xplus (lf D F0)) := by
      refine (mem_orth _ _ _).2 fun v hv => ?_
      obtain ⟨x, hx, t, ht, rfl⟩ := Submodule.mem_sup.1 hv
      have h1 : (hS D).hT x (om - ζ • F0.z) = 0 := by
        rw [map_sub, map_smul, hXom x hx, hXz x hx]; simp
      have h2 : (hS D).hT t (om - ζ • F0.z) = 0 := by
        refine hT_span _ ht ?_
        rintro _ rfl
        rw [map_sub, map_smul, F0.z_norm, hζ, smul_eq_mul]
        field_simp
        ring
      rw [map_add, LinearMap.add_apply, h1, h2, add_zero]
    rw [← hW.1] at hperp
    obtain ⟨_, ⟨y, rfl⟩, x, hx, hyx⟩ := Submodule.mem_sup.1 hperp
    have hWp : ∀ (σ : (D.sp.X 0).V), ∀ v ∈ Xplus (lf D F0), (hS D).hT v (D.sp.iXY 0 σ) = 0 := fun σ =>
      (mem_orth _ _ _).1 (by rw [← hW.1]; exact Submodule.mem_sup_left ⟨σ, rfl⟩)
    have hzp : F0.z ∈ Xplus (lf D F0) := Submodule.mem_sup_right (Submodule.subset_span rfl)
    have hdec : om = x + D.sp.iXY 0 y + ζ • F0.z := by
      rw [add_comm x, hyx]; abel
    have hσom : ∀ σ, (hS D).hT (D.sp.iXY 0 σ) om = (D.sp.X 0).hT σ y := fun σ => by
      rw [hdec, map_add, map_add, map_smul, hT_zero _ (hWp σ x (Submodule.mem_sup_left hx)),
        hT_zero _ (hWp σ _ hzp), hiso]
      simp
    have hyP : y ∈ perpE D P := by
      refine (mem_perpE D P y).2 fun p hp => ?_
      have h1 : (hS D).hT (D.sp.iXY 0 p + φ ⟨p, hp⟩) om = 0 := by
        rw [hom, map_sum]
        refine Finset.sum_eq_zero fun b _ => ?_
        rw [map_smul, horth ⟨p, hp⟩ b, smul_zero]
      rwa [map_add, LinearMap.add_apply, hXom _ (hφ ⟨p, hp⟩).2, add_zero, hσom] at h1
    have hy : y = ∑ b, κ b • w b := by
      have hd : y - ∑ b, κ b • w b ∈ perpE D P :=
        sub_mem hyP (Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (hw b).1)
      refine sub_eq_zero.1 (han _ ?_)
      have h1 : ∀ σ ∈ perpE D P, (D.sp.X 0).hT σ (y - ∑ b, κ b • w b) = 0 := fun σ hσ => by
        rw [map_sub, ← hσom, hom, map_sum, map_sum, sub_eq_zero]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [map_smul, map_smul, ← (hw b).2 σ hσ]
      exact h1 _ hd
    rw [← hy, ← hiso]
    refine norm_cof F0 F'.fl hT0 x (D.sp.iXY 0 y) ζ hx (fun a => hWp y _ ?_) hdec
    induction a using Fin.lastCases with
    | last => simpa [FlagG.fvec] using hzp
    | cast j =>
      have : F0.fvec j.castSucc = F0.e j := by simp [FlagG.fvec]
      rw [this]
      exact Submodule.mem_sup_left (Submodule.subset_span ⟨j, rfl⟩)
end GlobalTheory.LoopC.WMem
