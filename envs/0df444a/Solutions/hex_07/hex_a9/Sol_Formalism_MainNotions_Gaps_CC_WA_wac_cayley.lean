-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.CC.WA.wac_cayley
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:44:31.962411+00:00
-- url     : https://prove2.me/submissions/074dfe86-9616-4d45-8592-846739cef354

import Mathlib
import Definitions.hex_1c.hex_5e.Def_Formalism_SatakeDualWeyl_StatementC
import Definitions.hex_b3.hex_c0.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelv
import Definitions.hex_04.hex_38.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelaf
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_c5.hex_de.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountConv
import Definitions.hex_bc.hex_f7.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountGenIn
import Theorems.hex_44.hex_a1.Thm_Formalism_MainNotions_Gaps_CC_WA_wac_cT_add
import Theorems.hex_c2.hex_84.Thm_Formalism_MainNotions_Gaps_CC_WA_wac_cT_sub
import Theorems.hex_6a.hex_34.Thm_Formalism_MainNotions_Gaps_CC_WA_wac_cT_smul
import Theorems.hex_4c.hex_d8.Thm_Formalism_MainNotions_Gaps_CC_WA_wac_cT_cT
import Theorems.hex_4c.hex_0e.Thm_Formalism_MainNotions_Gaps_CC_WA_wac_sm_mono
import Theorems.hex_5e.hex_be.Thm_Formalism_MainNotions_Gaps_CC_WA_wac_sm_sub
import Theorems.hex_53.hex_51.Thm_Formalism_MainNotions_Gaps_CC_WA_wac_sm_neg
import Theorems.hex_cf.hex_ab.Thm_Formalism_MainNotions_Gaps_CC_WA_wac_sm_mul_left
import Theorems.hex_6e.hex_67.Thm_Formalism_MainNotions_Gaps_CC_WA_wac_sm_mul_right
import Theorems.hex_cd.hex_34.Thm_Formalism_MainNotions_Gaps_CC_WA_wac_sm_smul
import Theorems.hex_2e.hex_49.Thm_Formalism_MainNotions_Gaps_CC_WA_wac_sm_cT
import Theorems.hex_aa.hex_7c.Thm_Formalism_MainNotions_Gaps_CC_WA_wac_inv_one_sub
import Theorems.hex_2b.hex_7d.Thm_Formalism_MainNotions_Gaps_CC_WA_wac_den_matrix
import Theorems.hex_2c.hex_06.Thm_Formalism_MainNotions_Gaps_CC_WA_wac_cT_map
import Theorems.hex_12.hex_3d.Thm_Formalism_MainNotions_Gaps_CC_WA_wac_map_one
import Theorems.hex_d8.hex_4a.Thm_Formalism_FrobeniusOrbits_Cond_fix
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
noncomputable section
open Matrix
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.CC Formalism.MainNotions.Gaps.CC.WA
open Formalism.UG
variable {E A O : Type} [Field E] [CommRing A] [CommRing O] [IsDomain O]
  {n : Type} [Fintype n] [DecidableEq n]
variable {ι : E →+* A} {σ : E →+* E} {τ : A →+* A} {S : Subring A} {d : O →+* E}
namespace Formalism.MainNotions.Gaps.CC.WA
theorem _root_.solution (H : WacCtx ι σ τ S d) (J : Matrix n n E) (hJ : cT σ J = J)
    (hJd : IsUnit J.det) (G : Matrix n n A) (hG : cT τ G * J.map ι * G = J.map ι)
    (hP : IsUnit (1 + G).det) (r : O) (hr : r ≠ 0) :
    ∃ Γ : Matrix n n E, cT σ Γ * J * Γ = J ∧ WacSm S (ι (d r)) (G - Γ.map ι) := by
  have := H.nontriv
  set J' := J.map ι with hJ'
  set P := 1 + G with hPdef
  set B := P⁻¹ with hBdef
  have hPB : P * B = 1 := Matrix.mul_nonsing_inv _ hP
  have hBP : B * P = 1 := Matrix.nonsing_inv_mul _ hP
  have hcPB : cT τ B * cT τ P = 1 := by rw [← cT_mul, hPB, cT_one]
  have hcP : cT τ P = 1 + cT τ G := by rw [hPdef, wac_cT_add, cT_one]
  have h1 : J' * P + cT τ P * J' = cT τ P * J' * P := by
    rw [hcP, hPdef]
    have e : (1 + cT τ G) * J' * (1 + G) = J' + J' * G + cT τ G * J' + cT τ G * J' * G := by
      noncomm_ring
    rw [e, hG]; noncomm_ring
  have hC : cT τ B * J' + J' * B = J' := by
    calc cT τ B * J' + J' * B = cT τ B * (J' * P + cT τ P * J') * B := by
          rw [mul_add, add_mul,
            show cT τ B * (J' * P) * B = cT τ B * J' * (P * B) by simp only [Matrix.mul_assoc],
            show cT τ B * (cT τ P * J') * B = (cT τ B * cT τ P) * J' * B by
              simp only [Matrix.mul_assoc], hPB, hcPB, Matrix.mul_one, Matrix.one_mul]
      _ = cT τ B * (cT τ P * J' * P) * B := by rw [h1]
      _ = (cT τ B * cT τ P) * J' * (P * B) := by simp only [Matrix.mul_assoc]
      _ = J' := by rw [hPB, hcPB, Matrix.one_mul, Matrix.mul_one]
  set Ji := J⁻¹ with hJidef
  have hJJi : J * Ji = 1 := Matrix.mul_nonsing_inv _ hJd
  have hJiJ : Ji * J = 1 := Matrix.nonsing_inv_mul _ hJd
  set J'i := Ji.map ι with hJ'i
  have hJ'1 : J'i * J' = 1 := by rw [hJ'i, hJ', ← Matrix.map_mul, hJiJ, wac_map_one]
  set c2 := ι (2⁻¹) with hc2
  have h22 : c2 * 2 = 1 := by
    rw [hc2, show (2 : A) = ι 2 from (map_ofNat ι 2).symm, ← map_mul, inv_mul_cancel₀ H.two, map_one]
  have hB : B = c2 • (B - J'i * cT τ B * J' + 1) := by
    have e1 : J'i * cT τ B * J' = 1 - B := by
      have e0 : cT τ B * J' = J' - J' * B := eq_sub_of_add_eq hC
      rw [Matrix.mul_assoc, e0, Matrix.mul_sub, hJ'1, ← Matrix.mul_assoc, hJ'1, Matrix.one_mul]
    rw [e1]
    calc B = (c2 * 2) • B := by rw [h22, one_smul]
      _ = c2 • (B - (1 - B) + 1) := by
          rw [mul_smul]; congr 1; rw [two_smul]; abel
  obtain ⟨rP, hrP0, hrP⟩ := wac_den_matrix H P
  obtain ⟨rJ, hrJ0, hrJ⟩ := wac_den_matrix H J'
  obtain ⟨rJi, hrJi0, hrJi⟩ := wac_den_matrix H J'i
  obtain ⟨r2, hr20, hr2⟩ := H.den c2
  obtain ⟨w, hw0, hjac⟩ := H.jac
  set R := w * r * rP * rP with hR
  set R' := R * r2 * rJ * rJi with hR'
  have hR'0 : R' ≠ 0 := by
    simp only [hR', hR]
    repeat' apply mul_ne_zero
    all_goals assumption
  choose b s hs hb using fun i j => H.dense (B i j) R' hR'0
  set B0' : Matrix n n E := Matrix.of b with hB0'
  set Δ' := B - B0'.map ι with hΔ'def
  have hΔ' : WacSm S (ι (d R')) Δ' := fun i j => ⟨s i j, hs i j, by
    simpa [hΔ'def, hB0'] using hb i j⟩
  set B0 : Matrix n n E := (2⁻¹ : E) • (B0' - Ji * cT σ B0' * J + 1) with hB0
  have hιB0 : B0.map ι = c2 • (B0'.map ι - J'i * cT τ (B0'.map ι) * J' + 1) := by
    rw [hB0, Matrix.map_smul' _ _ _ (map_mul ι), wac_cT_map H]
    congr 1
    rw [Matrix.map_add _ (map_add ι), Matrix.map_sub _ (map_sub ι), Matrix.map_mul, Matrix.map_mul, wac_map_one]
  set Δ := B - B0.map ι with hΔdef
  have hΔ : Δ = c2 • (Δ' - J'i * cT τ Δ' * J') := by
    calc Δ = c2 • (B - J'i * cT τ B * J' + 1) -
          c2 • (B0'.map ι - J'i * cT τ (B0'.map ι) * J' + 1) := by rw [← hB, ← hιB0]
      _ = c2 • (Δ' - J'i * cT τ Δ' * J') := by
          rw [← smul_sub]; congr 1
          rw [hΔ'def, wac_cT_sub, Matrix.mul_sub, Matrix.sub_mul]; abel
  have hfixδ : ∀ x : O, τ (ι (d x)) = ι (d x) := fun x => by rw [H.comm, H.fix]
  have hR'eq : ι (d R') = ι (d R) * ι (d r2) * ι (d rJ) * ι (d rJi) := by
    simp only [hR', map_mul]
  have hΔsm : WacSm S (ι (d R)) Δ := by
    rw [hΔ]
    apply wac_sm_smul S (ι (d R)) (ι (d r2)) c2 hr2
    apply wac_sm_sub
    · apply wac_sm_mono S _ (ι (d rJ)) (H.dS _)
      apply wac_sm_mono S _ (ι (d rJi)) (H.dS _)
      rw [← hR'eq]; exact hΔ'
    · apply wac_sm_mul_right S _ (ι (d rJ)) J' hrJ
      apply wac_sm_mul_left S _ (ι (d rJi)) J'i hrJi
      rw [← hR'eq]
      exact wac_sm_cT S τ H.tS _ (hfixδ _) hΔ'
  have hΔP : WacSm S (ι (d (w * r * rP))) (Δ * P) := by
    apply wac_sm_mul_right S _ (ι (d rP)) P hrP
    rw [← map_mul, ← map_mul]; exact hΔsm
  have hΔPw : WacSm S (ι (d w)) (Δ * P) := by
    apply wac_sm_mono S _ (ι (d (r * rP))) (H.dS _)
    rw [← map_mul, ← map_mul, ← mul_assoc]; exact hΔP
  have hPΔP : WacSm S (ι (d r)) (P * (Δ * P)) := by
    apply wac_sm_mono S _ (ι (d w)) (H.dS _)
    apply wac_sm_mul_left S _ (ι (d rP)) P hrP
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, mul_comm r w]; exact hΔP
  obtain ⟨W', hW'S, hW'⟩ := wac_inv_one_sub S (ι (d w)) (H.dS w) hjac hΔPw
  have hιB0' : B0.map ι = (1 - Δ * P) * B := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hPB, Matrix.mul_one, hΔdef, sub_sub_cancel]
  have hinv : B0.map ι * (P * W') = 1 := by
    rw [hιB0', Matrix.mul_assoc, ← Matrix.mul_assoc B, hBP, Matrix.one_mul, hW']
  have hB0d : B0.det ≠ 0 := by
    intro h0
    have hu : IsUnit (B0.map ι).det := Matrix.isUnit_det_of_right_inverse hinv
    have e : (B0.map ι).det = ι B0.det := by
      rw [RingHom.map_det]; rfl
    rw [e, h0, map_zero] at hu
    exact not_isUnit_zero hu
  have hB0u : IsUnit B0.det := IsUnit.mk0 _ hB0d
  set B0i := B0⁻¹ with hB0idef
  have hB0B0i : B0 * B0i = 1 := Matrix.mul_nonsing_inv _ hB0u
  have hB0iB0 : B0i * B0 = 1 := Matrix.nonsing_inv_mul _ hB0u
  have hιB0i : B0i.map ι = P * W' := by
    calc B0i.map ι = B0i.map ι * (B0.map ι * (P * W')) := by rw [hinv, Matrix.mul_one]
      _ = (B0i.map ι * B0.map ι) * (P * W') := (Matrix.mul_assoc _ _ _).symm
      _ = P * W' := by rw [← Matrix.map_mul, hB0iB0, wac_map_one, Matrix.one_mul]
  have hcJi : cT σ Ji = Ji := by
    have e : cT σ Ji * J = 1 := by
      calc cT σ Ji * J = cT σ Ji * cT σ J := by rw [hJ]
        _ = cT σ (J * Ji) := (cT_mul _ _ _).symm
        _ = 1 := by rw [hJJi, cT_one]
    calc cT σ Ji = cT σ Ji * (J * Ji) := by rw [hJJi, Matrix.mul_one]
      _ = (cT σ Ji * J) * Ji := (Matrix.mul_assoc _ _ _).symm
      _ = Ji := by rw [e, Matrix.one_mul]
  have hcB0 : cT σ B0 = (2⁻¹ : E) • (cT σ B0' - J * (B0' * Ji) + 1) := by
    rw [hB0, wac_cT_smul, wac_cT_add, wac_cT_sub, cT_mul, cT_mul, wac_cT_cT σ H.ss, hJ, hcJi, cT_one,
      map_inv₀, map_ofNat]
  have hC0 : cT σ B0 * J + J * B0 = J := by
    have e1 : (cT σ B0' - J * (B0' * Ji) + 1) * J = cT σ B0' * J - J * B0' + J := by
      rw [Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul]
      simp only [Matrix.mul_assoc, hJiJ, Matrix.mul_one]
    have e2 : J * (B0' - Ji * cT σ B0' * J + 1) = J * B0' - cT σ B0' * J + J := by
      rw [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        hJJi, Matrix.one_mul]
    rw [hcB0, Matrix.smul_mul, e1]
    conv_lhs => rw [hB0]
    rw [Matrix.mul_smul, e2, ← smul_add]
    have e3 : cT σ B0' * J - J * B0' + J + (J * B0' - cT σ B0' * J + J) = (2 : E) • J := by
      rw [two_smul]; abel
    rw [e3, smul_smul, inv_mul_cancel₀ H.two, one_smul]
  set Γ := B0i - 1 with hΓdef
  have hΓB : Γ * B0 = 1 - B0 := by rw [hΓdef, Matrix.sub_mul, hB0iB0, Matrix.one_mul]
  have hkey : cT σ B0 * (cT σ Γ * J * Γ) * B0 = cT σ B0 * J * B0 := by
    calc cT σ B0 * (cT σ Γ * J * Γ) * B0 = cT σ (Γ * B0) * J * (Γ * B0) := by
          rw [cT_mul]; simp only [Matrix.mul_assoc]
      _ = (1 - cT σ B0) * J * (1 - B0) := by rw [hΓB, wac_cT_sub, cT_one]
      _ = J - (cT σ B0 * J + J * B0) + cT σ B0 * J * B0 := by noncomm_ring
      _ = cT σ B0 * J * B0 := by rw [hC0]; abel
  have hcB0i : cT σ B0i * cT σ B0 = 1 := by rw [← cT_mul, hB0B0i, cT_one]
  have hΓ : cT σ Γ * J * Γ = J := by
    calc cT σ Γ * J * Γ = (cT σ B0i * cT σ B0) * (cT σ Γ * J * Γ) * (B0 * B0i) := by
          rw [hcB0i, hB0B0i, Matrix.one_mul, Matrix.mul_one]
      _ = cT σ B0i * (cT σ B0 * (cT σ Γ * J * Γ) * B0) * B0i := by simp only [Matrix.mul_assoc]
      _ = cT σ B0i * (cT σ B0 * J * B0) * B0i := by rw [hkey]
      _ = (cT σ B0i * cT σ B0) * J * (B0 * B0i) := by simp only [Matrix.mul_assoc]
      _ = J := by rw [hcB0i, hB0B0i, Matrix.one_mul, Matrix.mul_one]
  refine ⟨Γ, hΓ, ?_⟩
  have hW'' : W' = 1 + Δ * P * W' := by
    have e := hW'
    rw [Matrix.sub_mul, Matrix.one_mul] at e
    exact eq_add_of_sub_eq e
  have hfin : G - Γ.map ι = -(P * (Δ * P) * W') := by
    have e1 : Γ.map ι = P * W' - 1 := by
      rw [hΓdef, Matrix.map_sub _ (map_sub ι), hιB0i, wac_map_one]
    have e2 : G = P - 1 := by rw [hPdef]; abel
    rw [e1, e2]
    conv_lhs => rw [hW'']
    rw [Matrix.mul_add, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
    abel
  rw [hfin]
  apply wac_sm_neg
  apply wac_sm_mul_right S _ 1 W' (by simpa using hW'S)
  rw [mul_one]; exact hPΔP
end Formalism.MainNotions.Gaps.CC.WA
