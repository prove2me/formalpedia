-- Prove2me | solution 1 for Formalism.L2.GenusGluing.Gen.cayleyStep_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T13:17:17.458744+00:00
-- url     : https://prove2.me/submissions/d45aee4d-b449-4fba-97f2-beb9ad37c11f

import Definitions.hex_68.hex_ad.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_FactsW
import Definitions.hex_36.hex_e8.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_IdempotentCalculationHolds
import Definitions.hex_b6.hex_3f.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_GlueSmulSame
import Definitions.hex_ed.hex_2b.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_Cayley
import Theorems.hex_84.hex_ec.Thm_Formalism_L2_GenusGluing_Gen_cay_cT_apply
import Theorems.hex_75.hex_73.Thm_Formalism_L2_GenusGluing_Gen_IntM_add
import Theorems.hex_37.hex_6b.Thm_Formalism_L2_GenusGluing_Gen_IntM_mul
import Theorems.hex_e1.hex_70.Thm_Formalism_L2_GenusGluing_Gen_IntM_smul
import Theorems.hex_55.hex_da.Thm_Formalism_L2_GenusGluing_Gen_IntM_one
import Theorems.hex_c1.hex_39.Thm_Formalism_L2_GenusGluing_Gen_cayleyUnitary_holds
import Theorems.hex_65.hex_bf.Thm_Formalism_L2_GenusGluing_Gen_cayleyRational_holds
import Theorems.hex_45.hex_ea.Thm_Formalism_L2_GenusGluing_Gen_cay_denom
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_7c.hex_f8.Thm_Formalism_L2_DIV_sigR_sigR
import Theorems.hex_e8.hex_c6.Thm_Formalism_L2_GenusGluing_Gen_eP_congr
import Theorems.hex_b8.hex_8a.Thm_Formalism_L2_GenusGluing_Gen_eP_mem
import Theorems.hex_cd.hex_88.Thm_Formalism_L2_GenusGluing_Gen_iA_algebraMap
import Theorems.hex_b2.hex_44.Thm_Formalism_L2_GenusGluing_Gen_iA_algebraMap_mem
import Theorems.hex_00.hex_1a.Thm_Formalism_L2_GenusGluing_Gen_idempotentCalculation_holds
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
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
open Formalism Formalism.L2 Formalism.L2.GenusGluing Formalism.L2.GenusGluing.Gen
open NumberField IsDedekindDomain Matrix Formalism.L2.Col
open scoped TensorProduct
namespace Formalism.L2.GenusGluing.Gen
theorem _root_.solution : EAtNeZero → ApproxA → UnitNear → CayleyStep := by
  intro hE hAp hUN F E _ _ _ _ _ _ hc n v x hx hPu
  classical
  set σA := Formalism.UG.sigR hc.sig (Formalism.L2.Herm.Af F) with hσA
  set σE : E →+* E := (hc.sig : E →+* E) with hσE
  have hσσ : ∀ a, σA (σA a) = a := Formalism.L2.DIV.sigR_sigR hc
  have hσEE : ∀ a, σE (σE a) = a := fun a => star_star a
  have hσι : ∀ a : E, σA (iA F E a) = iA F E (σE a) := fun a => rfl
  have hσD : ∀ r : 𝓞 F, σA (iA F E (algebraMap (𝓞 F) E r)) = iA F E (algebraMap (𝓞 F) E r) := by
    intro r; rw [iA_algebraMap]; simp [σA, Formalism.UG.sigR]
  have hσS : ∀ a ∈ Formalism.L2.Herm.intAf F E, σA a ∈ Formalism.L2.Herm.intAf F E :=
    fun a ha => (Formalism.L2.DIV.sigS hc ⟨a, ha⟩).2

  have hmul := (idempotentCalculation_holds F E).2.1
  have hev : eAt E v * eAt E v = eAt E v := by
    show eP E _ * eP E _ = eP E _
    rw [hmul]; exact eP_congr (fun u => and_self_iff)
  have heS : eAt E v ∈ Formalism.L2.Herm.intAf F E := eP_mem _
  have he0 : eAt E v ≠ 0 := hE F E v

  have hJ : (1 : Matrix (Fin n) (Fin n) E).map (Formalism.UG.inclE (F := F) (Formalism.L2.Herm.Af F)) = 1 :=
    Matrix.map_one _ (map_zero _) (map_one _)
  have hx' : x ∈ Formalism.UG.UJ σA (1 : Matrix (Fin n) (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) := by
    have h := hx
    change _ ∈ Formalism.UG.UJ σA ((1 : Matrix (Fin n) (Fin n) E).map (Formalism.UG.inclE (F := F) (Formalism.L2.Herm.Af F))) at h
    rwa [hJ] at h
  set P : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F) := hPu.unit with hPdef
  have hPv : P.val = 1 + x.val := hPu.unit_spec
  have hQ := cayleyRational_holds _ σA hσσ n x hx' P hPv
  set Pm : Matrix (Fin n) (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F) := P.val with hPm
  set Q : Matrix (Fin n) (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F) := (P⁻¹).val with hQd
  set X : Matrix (Fin n) (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F) := x.val with hX
  set Xi : Matrix (Fin n) (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F) := (x⁻¹).val with hXi
  have hQP : Q * Pm = 1 := by rw [hQd, hPm, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hXiX : Xi * X = 1 := by rw [hX, hXi, ← Units.val_mul, inv_mul_cancel, Units.val_one]

  obtain ⟨d1, hd1, hI1⟩ := cay_denom (F := F) (E := E) (Xi * Pm)
  obtain ⟨d2, hd2, hI2⟩ := cay_denom (F := F) (E := E) Pm
  obtain ⟨p0, hp0v, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
  set D : 𝓞 F := p0 * d1 * d2 with hDd
  have hD0 : D ≠ 0 := mul_ne_zero (mul_ne_zero hp0 hd1) hd2
  have h20 : (2 : 𝓞 F) ≠ 0 := by
    intro h
    have h' := congrArg (algebraMap (𝓞 F) F) h
    rw [map_ofNat, map_zero] at h'
    exact two_ne_zero h'

  have happ := fun i j => hAp F E (2 * D) (mul_ne_zero h20 hD0) (Q i j)
  choose b s' hs' hb using happ
  set Q0 : Matrix (Fin n) (Fin n) E :=
    Matrix.of fun i j => (2 : E)⁻¹ * (b i j - σE (b j i) + (1 : Matrix (Fin n) (Fin n) E) i j) with hQ0d
  set s : Matrix (Fin n) (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F) := Matrix.of fun i j => s' i j - σA (s' j i) with hsd
  have hs : IntM (Formalism.L2.Herm.intAf F E) s := fun i j => by
    rw [hsd, Matrix.of_apply]; exact sub_mem (hs' i j) (hσS _ (hs' j i))
  have hδE : ∀ i j : Fin n, σE ((1 : Matrix (Fin n) (Fin n) E) j i) = (1 : Matrix (Fin n) (Fin n) E) i j := by
    intro i j
    by_cases h : i = j
    · subst h; simp
    · rw [Matrix.one_apply_ne h, Matrix.one_apply_ne (Ne.symm h), map_zero]
  have hδA : ∀ i j : Fin n, (1 : Matrix (Fin n) (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) i j =
      iA F E ((1 : Matrix (Fin n) (Fin n) E) i j) := by
    intro i j
    by_cases h : i = j
    · subst h; simp
    · rw [Matrix.one_apply_ne h, Matrix.one_apply_ne h, map_zero]
  have hQ0 : Q0 + Formalism.UG.cT σE Q0 = 1 := by
    ext i j
    rw [Matrix.add_apply, cay_cT_apply, hQ0d, Matrix.of_apply, Matrix.of_apply]
    simp only [map_mul, map_sub, map_add, map_inv₀, map_ofNat, hσEE, hδE]
    have h2 : (2 : E)⁻¹ * 2 = 1 := inv_mul_cancel₀ two_ne_zero
    linear_combination ((1 : Matrix (Fin n) (Fin n) E) i j) * h2
  have hι2 : iA F E (2 : E)⁻¹ * 2 = 1 := by
    have h2 : iA F E 2 = 2 := map_ofNat _ 2
    rw [← h2, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]
  have hι2D : iA F E (algebraMap (𝓞 F) E (2 * D)) = 2 * iA F E (algebraMap (𝓞 F) E D) := by
    rw [map_mul, map_mul, map_ofNat, map_ofNat]
  have hQrep : Q = Q0.map (iA F E) + iA F E (algebraMap (𝓞 F) E D) • s := by
    ext i j
    have e1 := hb i j
    have e2 : σA (Q j i) = iA F E (σE (b j i)) + 2 * iA F E (algebraMap (𝓞 F) E D) * σA (s' j i) := by
      rw [hb j i, map_add, map_mul, hσι, hσD, hι2D]
    have e3 : Q i j + σA (Q j i) = iA F E ((1 : Matrix (Fin n) (Fin n) E) i j) := by
      have h := congrFun (congrFun hQ i) j
      rw [Matrix.add_apply, cay_cT_apply, hδA] at h
      exact h
    rw [hι2D] at e1
    rw [Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, hQ0d, hsd, Matrix.of_apply,
      Matrix.of_apply, map_mul, map_add, map_sub]
    linear_combination iA F E (2 : E)⁻¹ * e1 - iA F E (2 : E)⁻¹ * e2 + iA F E (2 : E)⁻¹ * e3 -
      (Q i j - iA F E (algebraMap (𝓞 F) E D) * s' i j + iA F E (algebraMap (𝓞 F) E D) * σA (s' j i)) * hι2

  set ι1 := iA F E (algebraMap (𝓞 F) E d1) with hι1
  set ι2 := iA F E (algebraMap (𝓞 F) E d2) with hι2
  set ιp := iA F E (algebraMap (𝓞 F) E p0) with hιp
  set e := eAt E v with he
  have hDf : iA F E (algebraMap (𝓞 F) E D) = ιp * (ι1 * ι2) := by
    rw [hDd, map_mul, map_mul, map_mul, map_mul, mul_assoc]
  set s'' : Matrix (Fin n) (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F) := ι1 • ((ι2 • Pm) * s) with hs''d
  have hs'' : IntM (Formalism.L2.Herm.intAf F E) s'' :=
    IntM.smul (iA_algebraMap_mem _) (IntM.mul hI2 hs)
  have h5 : Q0.map (iA F E) = Q * (1 - ιp • s'') := by
    have h := eq_sub_of_add_eq hQrep.symm
    rw [h, Matrix.mul_sub, Matrix.mul_one, hs''d, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, ← Matrix.mul_assoc, hQP, Matrix.one_mul, smul_smul, smul_smul, hDf, mul_assoc]
  obtain ⟨R, hR, hRe⟩ := hUN F E hc v p0 hp0v n s'' hs''
  have h7 : e • (Q0.map (iA F E) * (R * Pm)) = e • 1 := by
    have h : Q0.map (iA F E) * (R * Pm) = Q * ((1 - ιp • s'') * R) * Pm := by
      rw [h5]; simp only [Matrix.mul_assoc]
    rw [h, ← Matrix.smul_mul, ← Matrix.mul_smul, hRe, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQP]

  have hdet : Q0.det ≠ 0 := by
    intro h0
    apply he0
    have hd := congrArg Matrix.det h7
    rw [Matrix.det_smul, Matrix.det_smul, Matrix.det_mul, Matrix.det_one, mul_one] at hd
    have hz : (Q0.map (iA F E)).det = 0 := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
    rw [hz, zero_mul, mul_zero, Fintype.card_fin] at hd
    have hpow : ∀ k : ℕ, e ^ (k + 1) = e := by
      intro k
      induction k with
      | zero => rw [zero_add, pow_one]
      | succ k ih => rw [pow_succ, ih, hev]
    rcases n with _ | k
    · rw [pow_zero] at hd
      rw [← mul_one e, ← hd, mul_zero]
    · rw [← hpow k]; exact hd.symm
  have hQ0u : IsUnit Q0 := (Matrix.isUnit_iff_isUnit_det Q0).2 (isUnit_iff_ne_zero.2 hdet)
  set Q0' : GL (Fin n) E := hQ0u.unit with hQ0'd
  have hQ0'v : Q0'.val = Q0 := hQ0u.unit_spec
  obtain ⟨γ, hγ, hγv⟩ := cayleyUnitary_holds E σE hσEE n Q0' (by rw [hQ0'v]; exact hQ0)
  refine ⟨γ, hγ, ?_⟩
  set G : Matrix (Fin n) (Fin n) E := (Q0'⁻¹).val with hGd
  have hGQ : G * Q0 = 1 := by rw [hGd, ← hQ0'v, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hGι : G.map (iA F E) * Q0.map (iA F E) = 1 := by
    rw [← Matrix.map_mul, hGQ, Matrix.map_one _ (map_zero _) (map_one _)]
  have h10 : e • G.map (iA F E) = e • (R * Pm) := by
    calc e • G.map (iA F E) = G.map (iA F E) * (e • 1) := by rw [Matrix.mul_smul, Matrix.mul_one]
      _ = G.map (iA F E) * (e • (Q0.map (iA F E) * (R * Pm))) := by rw [h7]
      _ = e • (R * Pm) := by rw [Matrix.mul_smul, ← Matrix.mul_assoc, hGι, Matrix.one_mul]
  have hγι : (Formalism.UG.bc (iA F E) γ).val = G.map (iA F E) - 1 := by
    show γ.val.map (iA F E) = _
    rw [hγv]
    ext i j
    rw [Matrix.map_apply, Matrix.sub_apply, Matrix.sub_apply, map_sub, hδA, Matrix.map_apply]
  have hRe' : e • R = e • 1 + (e * ιp) • (s'' * R) := by
    rw [Matrix.sub_mul, Matrix.one_mul, smul_sub, Matrix.smul_mul, smul_smul] at hRe
    exact sub_eq_iff_eq_add.mp hRe
  have hXiP : Xi * Pm = Xi + 1 := by rw [hPv, Matrix.mul_add, Matrix.mul_one, hXiX]
  have hW : Xi * s'' * R * Pm = (ι1 • (Xi * Pm)) * s * R * (ι2 • Pm) := by
    rw [hs''d]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    rw [mul_comm ι1 ι2]
  have hmain : e • (Xi * (G.map (iA F E) - 1)) = e • 1 + (e * ιp) • ((ι1 • (Xi * Pm)) * s * R * (ι2 • Pm)) := by
    rw [← hW]
    calc e • (Xi * (G.map (iA F E) - 1)) = Xi * (e • G.map (iA F E)) - e • Xi := by
          rw [Matrix.mul_sub, smul_sub, Matrix.mul_smul, Matrix.mul_one]
      _ = Xi * ((e • R) * Pm) - e • Xi := by rw [h10, Matrix.smul_mul]
      _ = e • (Xi * Pm) + (e * ιp) • (Xi * s'' * R * Pm) - e • Xi := by
          rw [hRe', Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.mul_smul, Matrix.one_mul, Matrix.mul_assoc Xi, Matrix.mul_assoc Xi, Matrix.mul_assoc s'']
      _ = e • 1 + (e * ιp) • (Xi * s'' * R * Pm) := by
          rw [hXiP, smul_add]; abel
  intro i j
  have hint : IntM (Formalism.L2.Herm.intAf F E) (e • (Xi * (G.map (iA F E) - 1))) := by
    rw [hmain]
    exact IntM.add (IntM.smul heS IntM.one)
      (IntM.smul (mul_mem heS (iA_algebraMap_mem _)) (IntM.mul (IntM.mul (IntM.mul hI1 hs) hR) hI2))
  have := hint i j
  rw [Matrix.smul_apply, smul_eq_mul] at this
  rw [Units.val_mul, hγι]
  exact this
end Formalism.L2.GenusGluing.Gen
