-- Prove2me | solution 2 for GlobalTheory.VolAt.mem_closure_iff_map_mem_homLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:30:19.022872+00:00
-- url     : https://prove2.me/submissions/d175cb69-bb09-4f24-82ac-19f9820a1bd2

import Mathlib
import Definitions.hex_93.hex_ca.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FdOfCharts
import Definitions.hex_0b.hex_da.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesLaw
import Definitions.hex_5a.hex_71.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesTrivial
import Definitions.hex_24.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace
import Definitions.hex_dd.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHomLat
import Definitions.hex_96.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemClosureIffMapMemMatrixHomLatticeCompletion
import Theorems.hex_21.hex_5d.Thm_GlobalTheory_VolAt_ClosureLat_exists_pow_smul_mem_homLat
import Theorems.hex_c7.hex_89.Thm_GlobalTheory_VolAt_ClosureLat_exists_pow_smul_of_mem_homLat
import Theorems.hex_98.hex_a4.Thm_GlobalTheory_VolAt_ClosureLat_approx_of_mem_span
import Theorems.hex_e9.hex_31.Thm_GlobalTheory_VolAt_ClosureLat_exists_doubleIndex_box_subset_nhds_const_of_antitone
import Theorems.hex_0c.hex_c1.Thm_Formalism_FG_InjVAux_HasOrd_add
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_4a.hex_e7.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TmLin_apply
import Theorems.hex_64.hex_3b.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TminusLin_apply
import Theorems.hex_8f.hex_d5.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TtLinF_apply
import Theorems.hex_4f.hex_7c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TtLin_apply
import Theorems.hex_ab.hex_c8.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TtuLin_apply
import Theorems.hex_ae.hex_1c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ZopLin_apply
import Theorems.hex_27.hex_da.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ecalLin_apply
import Theorems.hex_df.hex_d7.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_yvLin_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_79.hex_2d.Thm_GlobalTheory_TwU_DatLoc_add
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
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TmLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TminusLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TtLinF_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TtLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TtuLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.ZopLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.ecalLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.yvLin_apply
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
noncomputable section
open GlobalTheory GlobalTheory.VolAt
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Matrix
open ClosureLat
namespace GlobalTheory.VolAt
theorem _root_.solution {E : Type} [Field E] [NumberField E] (P : HeightOneSpectrum (𝓞 E)) {W Qq : Type}
    [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq] [Algebra W Qq] [IsFractionRing W Qq] (p : ℕ)
    (hp : Irreducible (p : W)) (ρ : E →+* Qq)
    (h2 : ∀ (y : W) (n : ℕ), ∃ (x : 𝓞 E) (z : W), ρ x = algebraMap W Qq (y + (p : W) ^ n * z))
    (φ : P.adicCompletion E ≃+* Qq) (hφ : ∀ x : E, φ (algebraMap E (P.adicCompletion E) x) = ρ x)
    (hop : ∀ n : ℕ, IsOpen {z : P.adicCompletion E | ∃ w : W, φ z = algebraMap W Qq ((p : W) ^ n * w)})
    (hnb : ∀ U ∈ nhds (0 : P.adicCompletion E), ∃ n : ℕ,
      {z : P.adicCompletion E | ∃ w : W, φ z = algebraMap W Qq ((p : W) ^ n * w)} ⊆ U)
    {k k' : ℕ} (Y : Submodule (𝓞 E) (Matrix (Fin k') (Fin k) E)) (a : Matrix (Fin k) (Fin k) Qq)
    (b : Matrix (Fin k') (Fin k') Qq) (ha : IsUnit a.det) (hb : IsUnit b.det)
    (hY : ∀ A ∈ Y, A.map ρ ∈ homLat W (colSpan W a) (colSpan W b))
    (hT : homLat W (colSpan W a) (colSpan W b) ≤ Submodule.span W
      ((fun A : Matrix (Fin k') (Fin k) E => A.map ρ) '' (Y : Set (Matrix (Fin k') (Fin k) E))))
    (y : Matrix (Fin k') (Fin k) (P.adicCompletion E)) :
    y ∈ (Y.toAddSubgroup.map ((algebraMap E (P.adicCompletion E)).toAddMonoidHom.mapMatrix)).topologicalClosure ↔
      y.map φ ∈ homLat W (colSpan W a) (colSpan W b) := by
  obtain ⟨N, hN⟩ := exists_pow_smul_mem_homLat (W := W) hp a b hb
  obtain ⟨m, hm⟩ := exists_pow_smul_of_mem_homLat (W := W) hp a b ha
  constructor
  · intro hy
    let S : AddSubgroup (Matrix (Fin k') (Fin k) (P.adicCompletion E)) :=
      (homLat W (colSpan W a) (colSpan W b)).toAddSubgroup.comap
        ((φ : P.adicCompletion E →+* Qq).toAddMonoidHom.mapMatrix)
    have hS : ∀ d, d ∈ S ↔ d.map φ ∈ homLat W (colSpan W a) (colSpan W b) := fun d => Iff.rfl
    let U : Set (Matrix (Fin k') (Fin k) (P.adicCompletion E)) :=
      ⋂ i, ⋂ j, (fun d : Matrix (Fin k') (Fin k) (P.adicCompletion E) => d i j) ⁻¹'
        {z : P.adicCompletion E | ∃ w : W, φ z = algebraMap W Qq ((p : W) ^ N * w)}
    have hU : IsOpen U := isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      (hop N).preimage (continuous_id.matrix_elem i j)
    have h0 : (0 : Matrix (Fin k') (Fin k) (P.adicCompletion E)) ∈ U := by
      simp only [U, Set.mem_iInter]
      exact fun i j => ⟨0, by simp⟩
    have hUS : U ⊆ S := by
      intro d hd
      simp only [U, Set.mem_iInter, Set.mem_preimage, Set.mem_setOf_eq] at hd
      choose w hw using hd
      refine (hS d).2 ?_
      have : d.map φ = algebraMap W Qq ((p : W) ^ N) • (Matrix.of w).map (algebraMap W Qq) := by
        ext i j
        simp [hw i j]
      rw [this]
      exact hN _
    have hopen : IsOpen (S : Set (Matrix (Fin k') (Fin k) (P.adicCompletion E))) :=
      AddSubgroup.isOpen_of_mem_nhds S (Filter.mem_of_superset (hU.mem_nhds h0) hUS)
    have hle : Y.toAddSubgroup.map ((algebraMap E (P.adicCompletion E)).toAddMonoidHom.mapMatrix) ≤ S := by
      rintro _ ⟨A, hA, rfl⟩
      rw [hS]
      have : (((algebraMap E (P.adicCompletion E)).toAddMonoidHom.mapMatrix A).map φ) = A.map ρ := by
        ext i j
        simp [hφ]
      rw [this]
      exact hY A hA
    exact (hS y).1 (AddSubgroup.topologicalClosure_minimal _ hle (AddSubgroup.isClosed_of_isOpen S hopen) hy)
  · intro hy
    rw [← SetLike.mem_coe, AddSubgroup.topologicalClosure_coe, mem_closure_iff_nhds]
    intro U hU
    have hV : (fun d : Matrix (Fin k') (Fin k) (P.adicCompletion E) => y + d) ⁻¹' U ∈
        nhds (0 : Matrix (Fin k') (Fin k) (P.adicCompletion E)) :=
      (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds (by simpa using hU)
    have hanti : Antitone fun n : ℕ => {z : P.adicCompletion E | ∃ w : W, φ z = algebraMap W Qq ((p : W) ^ n * w)} := by
      intro n n' hnn z hz
      obtain ⟨w, hw⟩ := hz
      refine ⟨(p : W) ^ (n' - n) * w, ?_⟩
      rw [hw, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hnn]
    obtain ⟨n, hn⟩ := exists_doubleIndex_box_subset_nhds_const_of_antitone (ι := Fin k') (κ := Fin k) (0 : P.adicCompletion E)
      (fun n : ℕ => {z : P.adicCompletion E | ∃ w : W, φ z = algebraMap W Qq ((p : W) ^ n * w)}) hanti hnb _ hV
    obtain ⟨A, hAY, M, hM⟩ := approx_of_mem_span (ϖ := (p : W)) ρ h2 Y m (fun A hA => hm _ (hY A hA)) (hT hy) n
    refine ⟨(algebraMap E (P.adicCompletion E)).toAddMonoidHom.mapMatrix A, ?_, ⟨A, hAY, rfl⟩⟩
    have hd : (algebraMap E (P.adicCompletion E)).toAddMonoidHom.mapMatrix A - y ∈
        (fun d : Matrix (Fin k') (Fin k) (P.adicCompletion E) => y + d) ⁻¹' U := by
      refine hn fun i j => ⟨-M i j, ?_⟩
      have e1 := congrFun (congrFun hM i) j
      simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at e1
      have e2 : φ (((algebraMap E (P.adicCompletion E)).toAddMonoidHom.mapMatrix A - y) i j) =
          ρ (A i j) - φ (y i j) := by
        simp [hφ]
      refine e2.trans ?_
      simp only [map_mul, map_neg] at e1 ⊢
      linear_combination -e1
    simpa using hd
end GlobalTheory.VolAt
