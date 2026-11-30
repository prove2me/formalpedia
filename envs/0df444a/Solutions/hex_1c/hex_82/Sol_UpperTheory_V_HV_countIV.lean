-- Prove2me | solution 1 for UpperTheory.V.HV.countIV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:56:13.628975+00:00
-- url     : https://prove2.me/submissions/66fc5b73-9c16-4b41-a171-a549b37a4e0a

import Definitions.hex_0c.hex_a7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_LayerLe
import Definitions.hex_fb.hex_6d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_IvField
import Definitions.hex_bd.hex_6a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_HostOdd
import Definitions.hex_43.hex_39.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_BchiFacts
import Definitions.hex_7a.hex_99.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_LossLe
import Definitions.hex_1e.hex_c6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_HostIndex
import Definitions.hex_93.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_LiftGens
import Definitions.hex_2d.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_H0LocalCardBoundedOfClsKerLeKer
import Definitions.hex_59.hex_8b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_FactLeLog
import Definitions.hex_01.hex_75.Def_Formalism_GaloisCohomology_GaloisCohomologyProofs_LdataNonempty
import Definitions.hex_e8.hex_c5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CountIV
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_1a.hex_d4.Thm_Formalism_GaloisCohomology_ldata_nonempty
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ef.hex_47.Thm_GlobalTheory_CycInertial_coe_gen
import Theorems.hex_ad.hex_bf.Thm_P2M_UpperTheory_V_Chr_V__le_V_2b4a0b8d1ec7
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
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
import Theorems.hex_af.hex_38.Thm_UpperTheory_V_Chr_H0_local_card_bounded_of_cls_ker_le_ker
import Theorems.hex_28.hex_d2.Thm_UpperTheory_V_Chr_nuSum
import Theorems.hex_e7.hex_e8.Thm_UpperTheory_V_Chr_upV
import Theorems.hex_84.hex_f5.Thm_UpperTheory_V_HV_bchiFacts
import Theorems.hex_18.hex_3e.Thm_UpperTheory_V_HV_hostIndex
import Theorems.hex_68.hex_61.Thm_UpperTheory_V_HV_hostOdd
import Theorems.hex_f5.hex_da.Thm_UpperTheory_V_HV_ivField
import Theorems.hex_67.hex_c5.Thm_UpperTheory_V_HV_lossLe
import Theorems.hex_9f.hex_ae.Thm_UpperTheory_V_prime_of_mem_Bchi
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
attribute [local simp] GlobalTheory.CycInertial.coe_gen
attribute [local simp] P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
attribute [local simp] P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
attribute [local simp] P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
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


section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.Top UpperTheory.V.HV
private theorem sum_le (n N t : ℕ) (hN : 1 ≤ N) (ht : 2 ≤ t) :
    ∑ e ∈ Finset.Ico 1 t, n * (2 * N * e) ≤ (N * t) ^ (n + 3) := by
  have h1 : ∀ m : ℕ, 2 * m ≤ 2 ^ (m + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h2 : 2 ≤ 2 ^ (m + 1) :=
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [pow_succ 2 (m + 1)]
      omega
  have hNt : 2 ≤ N * t := by nlinarith
  have h2 : 2 ^ (n + 1) ≤ (N * t) ^ (n + 1) := Nat.pow_le_pow_left hNt _
  have h3 : N * t ^ 2 ≤ (N * t) ^ 2 := by nlinarith
  calc ∑ e ∈ Finset.Ico 1 t, n * (2 * N * e) ≤ ∑ e ∈ Finset.Ico 1 t, n * (2 * N * t) :=
        Finset.sum_le_sum fun e he => by
          have := (Finset.mem_Ico.1 he).2
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this.le)
    _ = (t - 1) * (n * (2 * N * t)) := by simp [Finset.sum_const, Nat.card_Ico]
    _ ≤ t * (n * (2 * N * t)) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    _ = (2 * n) * (N * t ^ 2) := by ring
    _ ≤ (N * t) ^ (n + 1) * (N * t) ^ 2 := Nat.mul_le_mul (le_trans (h1 n) h2) h3
    _ = (N * t) ^ (n + 3) := by rw [← pow_add]
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.Top UpperTheory.V.HV
namespace UpperTheory.V.HV
theorem _root_.solution :
    CountIV := by
  intro χ l _ j hlB
  obtain ⟨hlp, hl2⟩ := prime_of_mem_Bchi hlB
  refine ⟨l * χ.N * l ^ j + 3, ?_⟩
  intro h hχ t ht hbig B hLay Ω _ _ _ c ψ hψ hodd
  haveI := c.dvr
  haveI := c.fin
  have hNpos : 0 < h.N := Host.N_pos h
  have hN16 := (hostIndex h).2.2.1
  have hN2 : 2 ≤ h.N := le_trans (by norm_num) (Nat.le_of_dvd hNpos hN16)
  have hbf := bchiFacts h t hbig
  have hlB' : l ∈ Bchi h.chi := by rw [hχ]; exact hlB
  have hlq1 : l ≠ h.q1 := (hbf.1 l hlB').1.ne
  have hld : l ≠ h.d := (hbf.1 l hlB').2.ne
  have hcond : ψ.conductor ∣ χ.N := by
    have := ((hostOdd h c.O ψ hψ).2 l hlp hl2 hlq1 hld hodd).1
    rw [← hχ]
    exact this
  obtain ⟨L₀, _, _, L₁, _, _, _, _, _, _, hAb, hLayer, hdeg, hker⟩ := ivField χ l j hl2 Ω
  have hgal := hker c.O h.N ψ hcond
  obtain ⟨D⟩ := ldata_nonempty (F := L₁) (Ω := Ω) l
  have hVV := hLay L₀ hAb L₁ hLayer Ω D
  have hT : Subgroup.closure ((Finset.univ : Finset (L₁ ≃ₐ[ℚ] L₁)) : Set (L₁ ≃ₐ[ℚ] L₁)) = ⊤ := by simp
  have hcard : (Finset.univ : Finset (L₁ ≃ₐ[ℚ] L₁)).card ≤ l * χ.N * l ^ j := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
    exact hdeg
  have hclsker : (Chr.cls ℚ Ω h.N).ker ≤ (Chr.dirG ℚ Ω ψ).ker := by
    intro σ hσ
    rw [MonoidHom.mem_ker] at hσ ⊢
    simp [Chr.dirG, hσ]
  have hb : ∑ e ∈ Finset.Ico 1 t, (Finset.univ : Finset (L₁ ≃ₐ[ℚ] L₁)).card * LDataCardLeFinrank.nuBound l h.N e
      ≤ (h.N * t) ^ (l * χ.N * l ^ j + 3) := by
    calc _ ≤ ∑ e ∈ Finset.Ico 1 t, (Finset.univ : Finset (L₁ ≃ₐ[ℚ] L₁)).card * (2 * h.N * e) :=
          Finset.sum_le_sum fun e he => Nat.mul_le_mul_left _
            (lossLe l h.N 0 e hlp hl2 hN2 (Nat.zero_le _) (Finset.mem_Ico.1 he).1).2
      _ ≤ (h.N * t) ^ ((Finset.univ : Finset (L₁ ≃ₐ[ℚ] L₁)).card + 3) := sum_le _ h.N t (by omega) ht
      _ ≤ _ := Nat.pow_le_pow_right (Nat.mul_pos hNpos (by omega)) (by omega)
  refine Chr.nuSum.2 l c.O (fun e => Vlen Ω c e ψ) (fun e => shaLen D (e : ℤ))
    (fun e => (Finset.univ : Finset (L₁ ≃ₐ[ℚ] L₁)).card * LDataCardLeFinrank.nuBound l h.N e) t B _ ?_ hVV.2 ?_
  · intro e he1 he2
    refine ⟨hVV.1 e he1 he2, ?_⟩
    have h1 := Chr.V'_le_V (k := ℚ) (Ω := Ω) l h.N e (Chr.dirG ℚ Ω ψ)
    have h2 := Chr.upV ℚ Ω L₁ l c.O D e (Chr.dirG ℚ Ω ψ) hgal Finset.univ hT
    have h3 := (Chr.H0_local_card_bounded_of_cls_ker_le_ker Ω l c.O h.N e (Chr.dirG ℚ Ω ψ) he1.ne' hclsker).2
    calc Vlen Ω c e ψ ≤ Chr.V l e (Chr.dirG ℚ Ω ψ) := h1
      _ ≤ _ := h2
      _ ≤ shaLen D (e : ℤ) * eO l c.O + ((Finset.univ : Finset (L₁ ≃ₐ[ℚ] L₁)).card : ℕ∞) *
            ((LDataCardLeFinrank.nuBound l h.N e : ℕ∞) * eO l c.O) := by gcongr
      _ = _ := by push_cast; ring
  · exact_mod_cast hb
end UpperTheory.V.HV
