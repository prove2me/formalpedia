-- Prove2me | solution 1 for Formalism.L2.Col.ctl_tgt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T17:38:01.943181+00:00
-- url     : https://prove2.me/submissions/e98becb0-84f3-49d4-9a98-a842a8dc05b0

import Definitions.hex_51.hex_75.Def_Formalism_LocalToGlobal_Columns_LastRowColLevSym
import Definitions.hex_ef.hex_01.Def_Formalism_LocalToGlobal_Columns_ReductionExistsInLatticeStabilizerHolds
import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
import Definitions.hex_c9.hex_43.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_SymLevEnt
import Definitions.hex_ab.hex_e3.Def_Formalism_LocalToGlobal_Columns_RecLevelSymF
import Definitions.hex_59.hex_11.Def_Formalism_LocalToGlobal_Columns_TiedGlMat
import Definitions.hex_77.hex_01.Def_Formalism_LocalToGlobal_Columns_ChainTopLaw
import Theorems.hex_13.hex_67.Thm_Formalism_L2_Col_ctl_red_symm
import Theorems.hex_92.hex_38.Thm_Formalism_L2_Col_ctl_ent
import Theorems.hex_eb.hex_81.Thm_Formalism_L2_Col_ctl_mem_JGsym
import Theorems.hex_d0.hex_97.Thm_Formalism_L2_Col_ctl_TL_mem
import Theorems.hex_fc.hex_fc.Thm_Formalism_L2_Col_ctl_lift
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_88.hex_29.Thm_Formalism_L2_Th1_A_IsDer_map_natCast
import Theorems.hex_f2.hex_62.Thm_Formalism_L2_Th1_A_IsDer_map_neg
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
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
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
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


section
open NumberField IsDedekindDomain Module Matrix
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
section Red
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)}
private theorem intAt_add_columns {a b : E} (ha : IntAt P a) (hb : IntAt P b) : IntAt P (a + b) := by
  obtain ⟨r, s, hs, h⟩ := ha
  obtain ⟨r', s', hs', h'⟩ := hb
  refine ⟨r * s' + s * r', s * s', fun hm => ?_, ?_⟩
  · rcases P.isPrime.mem_or_mem hm with h1 | h1
    · exact hs h1
    · exact hs' h1
  · simp only [map_add, map_mul]
    linear_combination (algebraMap (𝓞 E) E s') * h + (algebraMap (𝓞 E) E s) * h'
private theorem intAt_neg_columns {a : E} (ha : IntAt P a) : IntAt P (-a) := by
  obtain ⟨r, s, hs, h⟩ := ha
  exact ⟨-r, s, hs, by rw [mul_neg, h, map_neg]⟩
end Red
section Congr
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
end Congr
section Pat
variable {κ : Type} [CommRing κ]
end Pat
section FinalTheorems
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
end FinalTheorems
section Tgt
variable {κ : Type} [CommRing κ]
end Tgt
section TgtE
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
private theorem exists_intAt_eq_q_mul_of_redP_eq_zero (hq : ((q : ℕ) : 𝓞 E) ∈ P.asIdeal) (hu : ((q : ℕ) : 𝓞 E) ∉ P.asIdeal ^ 2) {x : E}
    (hx : IntAt P x) (h0 : redP P x = 0) : ∃ d, IntAt P d ∧ x = (q : E) * d := by
  obtain ⟨r, s, hs, h⟩ := hx
  have hr : r ∈ P.asIdeal := by
    have h1 := reduction_spec P hs h
    rw [h0, mul_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem] at h1
    exact h1
  have hdvd : P.asIdeal ∣ Ideal.span {((q : ℕ) : 𝓞 E)} :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hq)
  obtain ⟨J, hJ⟩ := hdvd
  have hJP : ¬ J ≤ P.asIdeal := by
    intro hle
    apply hu
    have h2 : Ideal.span {((q : ℕ) : 𝓞 E)} ≤ P.asIdeal ^ 2 := by
      rw [hJ, pow_two]
      exact Ideal.mul_mono_right hle
    exact h2 (Ideal.mem_span_singleton_self _)
  obtain ⟨s', hs'J, hs'P⟩ := SetLike.not_le_iff_exists.mp hJP
  have hmem : r * s' ∈ Ideal.span {((q : ℕ) : 𝓞 E)} := by
    rw [hJ]
    exact Ideal.mul_mem_mul hr hs'J
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hmem
  have hinj := IsFractionRing.injective (𝓞 E) E
  have hsE : algebraMap (𝓞 E) E s ≠ 0 := fun h3 =>
    hs (by rw [(map_eq_zero_iff _ hinj).mp h3]; exact P.asIdeal.zero_mem)
  have hs'E : algebraMap (𝓞 E) E s' ≠ 0 := fun h3 =>
    hs'P (by rw [(map_eq_zero_iff _ hinj).mp h3]; exact P.asIdeal.zero_mem)
  have hcE : algebraMap (𝓞 E) E c * (q : E) = algebraMap (𝓞 E) E r * algebraMap (𝓞 E) E s' := by
    have h4 := congrArg (algebraMap (𝓞 E) E) hc
    simp only [map_mul, map_natCast] at h4
    exact h4
  refine ⟨algebraMap (𝓞 E) E c / (algebraMap (𝓞 E) E s * algebraMap (𝓞 E) E s'), ⟨c, s * s', ?_, ?_⟩, ?_⟩
  · intro hm
    rcases P.isPrime.mem_or_mem hm with h5 | h5
    · exact hs h5
    · exact hs'P h5
  · rw [map_mul, mul_div_assoc', mul_comm (_ * _) _, mul_div_assoc, div_self (mul_ne_zero hsE hs'E), mul_one]
  · rw [eq_comm, mul_div_assoc', div_eq_iff (mul_ne_zero hsE hs'E)]
    linear_combination hcE - (algebraMap (𝓞 E) E s') * h
private theorem eN_eq_pi_single {N l : ℕ} (hl : l < N) : (Loc.eN E N l : Sp E N) = Pi.single (⟨l, hl⟩ : Fin N) 1 := by
  funext m
  simp [Loc.eN, Pi.single_apply, Fin.ext_iff]
end TgtE
section abelian₂
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
end abelian₂
section Cmp
variable {κ : Type} [CommRing κ]
end Cmp
section DetE
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)}
end DetE
end Formalism.L2.Col
end
end

set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (hq : ((q : ℕ) : 𝓞 E) ∈ P.asIdeal) (hu : ((q : ℕ) : 𝓞 E) ∉ P.asIdeal ^ 2) {N' k₀ r t m rS : ℕ}
    (hN' : N' = r + m * t) (hrN : r ≤ N' + 1) (hr' : r ≤ N') (hr : k₀ + rS < r) (hkN : k₀ ≤ N') (ht : 0 < t)
    {κ' : Sp E (N' + 1) ≃ₗ[E] Sp E (N' + 1)} (hκ' : κ' ∈ GLint E (N' + 1) P) {H' : GL (Fin (N' + 1)) (𝓞 E ⧸ P.asIdeal)}
    (hH' : H' ∈ HJsym (𝓞 E ⧸ P.asIdeal) (N' + 1) k₀ r t m rS hrN)
    (hA : ∀ p : Fin N', (H' : Matrix (Fin (N' + 1)) (Fin (N' + 1)) (𝓞 E ⧸ P.asIdeal)) (Fin.castSucc p) (Fin.last N') = 0)
    (hA' : ∀ p : Fin N', ((H'⁻¹ : GL (Fin (N' + 1)) (𝓞 E ⧸ P.asIdeal)) : Matrix (Fin (N' + 1)) (Fin (N' + 1)) (𝓞 E ⧸ P.asIdeal))
      (Fin.castSucc p) (Fin.last N') = 0)
    (hred : ∀ x ∈ stdAt E (N' + 1) P, redV P (κ' x) = (H'⁻¹).1.mulVec (redV P x)) :
    ∃ γ : Sp E N' ≃ₗ[E] Sp E N', γ ∈ GLint E N' P ∧ γ ∈ LocE.JGsym P q k₀ rS r t N' 0 ∧
      (∀ x ∈ stdAt E N' P, redV P (γ x) = ((ctlTLGL H' hA hA')⁻¹).1.mulVec (redV P x)) ∧
      (∀ p l, p < N' → l < N' → ∃ d, IntAt P d ∧
        Loc.atN (κ'.symm.toLinearMap (Loc.eN E (N' + 1) l)) p = Loc.atN (γ.symm.toLinearMap (Loc.eN E N' l)) p + (q : E) * d) ∧
      (∀ p, p < N' → ∃ d, IntAt P d ∧ Loc.atN (κ'.symm.toLinearMap (Loc.eN E (N' + 1) N')) p = (q : E) * d) := by
  have hTL := ctl_TL_mem hrN hr' hH' hA hA'
  have hBJ := inv_mem hTL
  obtain ⟨γ, hγ, hγred, hγsred⟩ := ctl_lift ((ctlTLGL H' hA hA')⁻¹)
  have hJ := ctl_mem_JGsym hq hu hr hkN hr' ht hN'.le hγ hBJ hγred
  have hκ'm : ∀ y, κ' y ∈ stdAt E (N' + 1) P ↔ y ∈ stdAt E (N' + 1) P := hκ'
  have hκs : ∀ x ∈ stdAt E (N' + 1) P, κ'.symm.toLinearMap x ∈ stdAt E (N' + 1) P := fun x hx =>
    (hκ'm _).mp (by rw [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]; exact hx)
  have hκred := ctl_red_symm hκ' hred
  have hEκ := fun l j => ctl_ent (g := κ'.symm.toLinearMap) hκs hκred l j
  have hγm : ∀ y, γ y ∈ stdAt E N' P ↔ y ∈ stdAt E N' P := hγ
  have hγs : ∀ x ∈ stdAt E N' P, γ.symm.toLinearMap x ∈ stdAt E N' P := fun x hx =>
    (hγm _).mp (by rw [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]; exact hx)
  rw [inv_inv] at hγsred
  have hEγ := fun l j => ctl_ent (g := γ.symm.toLinearMap) hγs hγsred l j
  refine ⟨γ, hγ, hJ, hγred, ?_, ?_⟩
  · intro p l hp hl
    have hp1 : p < N' + 1 := by omega
    have hl1 : l < N' + 1 := by omega
    rw [eN_eq_pi_single hl1, eN_eq_pi_single hl]
    unfold Loc.atN
    rw [dif_pos hp1, dif_pos hp]
    obtain ⟨ia, ra⟩ := hEκ ⟨p, hp1⟩ ⟨l, hl1⟩
    obtain ⟨ib, rb⟩ := hEγ ⟨p, hp⟩ ⟨l, hl⟩
    have hsub := intAt_add_columns ia (intAt_neg_columns ib)
    rw [← sub_eq_add_neg] at hsub
    have hred0 : redP P (κ'.symm.toLinearMap (Pi.single ⟨l, hl1⟩ 1) ⟨p, hp1⟩ -
        γ.symm.toLinearMap (Pi.single ⟨l, hl⟩ 1) ⟨p, hp⟩) = 0 := by
      have h1 := reduction_add hsub ib
      rw [sub_add_cancel, ra, rb] at h1
      have h2 : (H' : Matrix (Fin (N' + 1)) (Fin (N' + 1)) (𝓞 E ⧸ P.asIdeal)) ⟨p, hp1⟩ ⟨l, hl1⟩ =
          ((ctlTLGL H' hA hA' : GL (Fin N') (𝓞 E ⧸ P.asIdeal)) : Matrix (Fin N') (Fin N') (𝓞 E ⧸ P.asIdeal)) ⟨p, hp⟩ ⟨l, hl⟩ := rfl
      rw [h2] at h1
      linear_combination -h1
    obtain ⟨d, hd, hdeq⟩ := exists_intAt_eq_q_mul_of_redP_eq_zero hq hu hsub hred0
    exact ⟨d, hd, by rw [← hdeq]; ring⟩
  · intro p hp
    have hp1 : p < N' + 1 := by omega
    rw [eN_eq_pi_single (by omega : N' < N' + 1)]
    unfold Loc.atN
    rw [dif_pos hp1]
    obtain ⟨ia, ra⟩ := hEκ ⟨p, hp1⟩ ⟨N', by omega⟩
    have h0 : redP P (κ'.symm.toLinearMap (Pi.single ⟨N', by omega⟩ 1) ⟨p, hp1⟩) = 0 := by
      rw [ra]
      exact hA ⟨p, hp⟩
    exact exists_intAt_eq_q_mul_of_redP_eq_zero hq hu ia h0
end Formalism.L2.Col
