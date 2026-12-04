-- Prove2me | solution 1 for Formalism.IndefR.Eqv.shifted_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:16:09.775513+00:00
-- url     : https://prove2.me/submissions/140d122b-bc33-4b09-92fc-663a547cb6e4

import Definitions.hex_c0.hex_82.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_MdTendstoSeq
import Definitions.hex_e2.hex_3c.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ShiftedBound
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_01.hex_a6.Thm_Formalism_IndefR_Eqv_Gf_smooth
import Theorems.hex_9a.hex_fa.Thm_Formalism_IndefR_Eqv_beta_poly
import Theorems.hex_e7.hex_9a.Thm_Formalism_IndefR_Eqv_cont_dH
import Theorems.hex_b6.hex_5d.Thm_Formalism_IndefR_Eqv_continuous_symplOH_right
import Theorems.hex_0f.hex_12.Thm_Formalism_IndefR_Eqv_dH_bdd
import Theorems.hex_5b.hex_6e.Thm_Formalism_IndefR_Eqv_mlin_norm_le
import Theorems.hex_7f.hex_e0.Thm_Formalism_IndefR_Eqv_natCast_lt_inf
import Theorems.hex_e2.hex_b0.Thm_Formalism_IndefR_Eqv_norm_iter_exp
import Theorems.hex_dc.hex_6f.Thm_Formalism_IndefR_Eqv_psi_real
import Theorems.hex_12.hex_bb.Thm_Formalism_IndefR_Eqv_symplOH_add_left
import Theorems.hex_bb.hex_14.Thm_Formalism_IndefR_Eqv_symplOH_add_right
import Theorems.hex_a2.hex_a2.Thm_Formalism_IndefR_Eqv_symplOH_snd
import Theorems.hex_7e.hex_08.Thm_Formalism_IndefR_Eqv_wo_real_iff
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_59.hex_11.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_mul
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
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
  IsDedekindDomain NumberField Filter Topology
open scoped TensorProduct ContDiff ENNReal
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {S T : HSp D} {k : ℕ}
namespace Formalism.IndefR.Eqv
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsStdChar D ψ (-1)) {f : WO S T → ℂ}
    (hf : IsThetaFunO ψ S T f) {M : (Fin k → ℝ) →+ WO S T} {P : WO S T →+ (Fin k → ℝ)} (hM : IsRealFrame M)
    (hPc : Continuous P) (hMP : ∀ w, M (P w) = eInf D • w) (n : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    ∃ B, ∀ y t, ‖t‖ ≤ R → ‖iteratedFDeriv ℝ n (Gf ψ M f y) t‖ ≤ B := by
  obtain ⟨Λ, hΛ, hψΛ⟩ := psi_real ψ hψ
  have hψu : ∀ a, ‖ψ a‖ = 1 := hψ.1.2.1
  have hs : ∀ x, ContDiff ℝ ∞ (Gf ψ M f x) := Gf_smooth hΛ hψΛ hM hf
  have hbd : ∀ (m : ℕ) (l : Fin m → Fin k), ∃ C, ∀ x, ‖dH ψ M l f x‖ ≤ C := fun m l =>
    dH_bdd hψu hf hs l (cont_dH hψ hf hM hPc hMP l)
  choose Cb hCb using hbd
  set Bd : ℝ := ∑ m ∈ Finset.range (n + 1), ∑ l : Fin m → Fin k, Cb m l
  set b : Fin k → Fin k → ℂ := fun i j => Λ (symplOH S T (M (ev i)) (M (ev j))).1
  set Bb : ℝ := ∑ i, ∑ j, ‖b i j‖
  have hBb : 0 ≤ Bb := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (Bb * R) ^ i * Bd, fun y t ht => ?_⟩

  let c : (Fin k → ℝ) →+ ℂ := AddMonoidHom.mk' (fun u => -Λ (symplOH S T (M t) (M u)).1) (fun a a' => by
    simp only [map_add, symplOH_add_right]; rw [show ∀ p q : AF D.host.F, (p + q).1 = p.1 + q.1 from fun _ _ => rfl,
      map_add]; ring)
  have hc : Continuous c := by
    have h1 : Continuous fun u => symplOH S T (M t) (M u) := (continuous_symplOH_right _).comp hM.1
    exact (hΛ.comp (continuous_fst.comp h1)).neg
  set ℓ := AddMonoidHom.toRealLinearMap c hc
  have hℓ : ‖ℓ‖ ≤ Bb * R := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
    show ‖-Λ (symplOH S T (M t) (M u)).1‖ ≤ Bb * R * ‖u‖
    rw [norm_neg, beta_poly Λ hΛ M hM.1 t u]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i, ‖∑ j, (t i : ℂ) * (u j : ℂ) * b i j‖ ≤ ∑ i, ∑ j, ‖t‖ * ‖u‖ * ‖b i j‖ := by
          refine Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real]
          gcongr
          · exact norm_le_pi_norm t i
          · exact norm_le_pi_norm u j
      _ = ‖t‖ * ‖u‖ * Bb := by simp only [Bb, Finset.mul_sum]
      _ = ‖t‖ * (‖u‖ * Bb) := by ring
      _ ≤ R * (‖u‖ * Bb) := mul_le_mul_of_nonneg_right ht (mul_nonneg (norm_nonneg u) hBb)
      _ = Bb * R * ‖u‖ := by ring

  have hid : (fun u => Gf ψ M f y (u + t)) =
      fun u => ψ (symplOH S T y (M t)) • (Complex.exp (ℓ u) * Gf ψ M f (y + M t) u) := by
    funext u
    have hru : eInf D • M u = M u := (wo_real_iff _).mp (hM.2.1 u)
    have hneg : ψ (-(symplOH S T (M t) (M u))) = Complex.exp (ℓ u) := by
      rw [hψΛ _ (by show -(symplOH S T (M t) (M u)).2 = 0; rw [symplOH_snd _ _ hru, neg_zero])]
      rw [show (-(symplOH S T (M t) (M u))).1 = -(symplOH S T (M t) (M u)).1 from rfl, map_neg]
      rfl
    simp only [Gf, heisO, smul_eq_mul, map_add]
    rw [← hneg, symplOH_add_right, symplOH_add_left, show y + (M u + M t) = y + M t + M u by abel]
    rw [← mul_assoc, ← mul_assoc, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 2
    abel
  have e1 : iteratedFDeriv ℝ n (Gf ψ M f y) t = iteratedFDeriv ℝ n (fun u => Gf ψ M f y (u + t)) 0 := by
    rw [iteratedFDeriv_comp_add_right, zero_add]
  rw [e1, hid]
  have h2 : ContDiff ℝ ∞ fun u => Complex.exp (ℓ u) * Gf ψ M f (y + M t) u :=
    ((Complex.contDiff_exp (𝕜 := ℝ)).comp ℓ.contDiff).mul (hs _)
  have e2 : (fun u => ψ (symplOH S T y (M t)) • (Complex.exp (ℓ u) * Gf ψ M f (y + M t) u)) =
      ψ (symplOH S T y (M t)) • fun u => Complex.exp (ℓ u) * Gf ψ M f (y + M t) u := rfl
  have h2' : ContDiff ℝ n fun u => Complex.exp (ℓ u) * Gf ψ M f (y + M t) u := h2.of_le (natCast_lt_inf n).le
  rw [e2]
  first
    | rw [iteratedFDeriv_const_smul_apply h2']
    | rw [iteratedFDeriv_const_smul_apply h2'.contDiffAt]
  rw [norm_smul, hψu, one_mul]
  have h1 : ContDiff ℝ ∞ fun u => Complex.exp (ℓ u) := (Complex.contDiff_exp (𝕜 := ℝ)).comp ℓ.contDiff
  refine (norm_iteratedFDeriv_mul_le h1 (hs _) 0 (natCast_lt_inf n).le).trans (Finset.sum_le_sum fun i hi => ?_)
  have he : ‖iteratedFDeriv ℝ i (fun u => Complex.exp (ℓ u)) 0‖ ≤ (Bb * R) ^ i := by
    refine (norm_iter_exp ℓ i 0).trans ?_
    rw [map_zero, Complex.exp_zero, norm_one, one_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) hℓ i
  have hg : ‖iteratedFDeriv ℝ (n - i) (Gf ψ M f (y + M t)) 0‖ ≤ Bd := by
    refine (mlin_norm_le _).trans ?_
    have hmi : n - i ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    calc ∑ l : Fin (n - i) → Fin k, ‖iteratedFDeriv ℝ (n - i) (Gf ψ M f (y + M t)) 0 (fun j => ev (l j))‖
        ≤ ∑ l : Fin (n - i) → Fin k, Cb (n - i) l := Finset.sum_le_sum fun l _ => hCb (n - i) l _
      _ ≤ Bd := Finset.single_le_sum (f := fun m => ∑ l : Fin m → Fin k, Cb m l)
          (fun m _ => Finset.sum_nonneg fun l _ => (norm_nonneg _).trans (hCb m l 0)) hmi
  have hc0 : (0 : ℝ) ≤ n.choose i := Nat.cast_nonneg _
  calc (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun u => Complex.exp (ℓ u)) 0‖ *
        ‖iteratedFDeriv ℝ (n - i) (Gf ψ M f (y + M t)) 0‖
      ≤ (n.choose i : ℝ) * (Bb * R) ^ i * Bd := by
        gcongr
end Formalism.IndefR.Eqv
