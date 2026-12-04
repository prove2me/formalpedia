-- Prove2me | solution 1 for GlobalTheory.Hk3.CayleyPhase.cayley_phase
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:17:43.189701+00:00
-- url     : https://prove2.me/submissions/c8441350-0331-49f0-a8e7-9488f27cec8d

import Mathlib
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_42.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemIntMat
import Definitions.hex_c5.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MulSelfEqOneIffOfLinearOrderedCommGroupWithZero
import Definitions.hex_74.hex_55.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MatrixLatticeIndexIntegralTranslationInvariance
import Definitions.hex_2a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CayleyTransformTrivialPhaseSkewHermitian
import Theorems.hex_4a.hex_98.Thm_GlobalTheory_Hk3_CayleyPhase_mem_int
import Theorems.hex_9d.hex_f3.Thm_GlobalTheory_Hk3_CayleyPhase_isIntM_mul
import Theorems.hex_0e.hex_15.Thm_GlobalTheory_Hk3_CayleyPhase_isIntM_add
import Theorems.hex_aa.hex_61.Thm_GlobalTheory_Hk3_CayleyPhase_isIntM_neg
import Theorems.hex_f1.hex_ff.Thm_GlobalTheory_Hk3_CayleyPhase_isIntM_smul
import Theorems.hex_44.hex_25.Thm_GlobalTheory_Hk3_CayleyPhase_isIntM_of_small
import Theorems.hex_45.hex_b2.Thm_GlobalTheory_Hk3_CayleyPhase_int_mul_small
import Theorems.hex_a0.hex_07.Thm_GlobalTheory_Hk3_CayleyPhase_small_smul
import Theorems.hex_4a.hex_77.Thm_GlobalTheory_Hk3_CayleyPhase_isIntM_cT
import Theorems.hex_83.hex_e2.Thm_GlobalTheory_Hk3_CayleyPhase_trace_mem
import Theorems.hex_1f.hex_c6.Thm_GlobalTheory_Hk3_CayleyPhase_inv_one_sub
import Theorems.hex_6a.hex_ad.Thm_GlobalTheory_Hk3_CayleyPhase_inv_one_add
import Theorems.hex_a3.hex_8e.Thm_GlobalTheory_Hk3_CayleyPhase_mem_GLint_of_int
import Theorems.hex_4b.hex_13.Thm_GlobalTheory_Hk3_CayleyPhase_cayley_ring
import Theorems.hex_5e.hex_86.Thm_GlobalTheory_Hk3_CayleyPhase_cayley_unitary_ring
import Theorems.hex_9f.hex_36.Thm_GlobalTheory_Hk3_CayleyPhase_cT_add
import Theorems.hex_dc.hex_c3.Thm_GlobalTheory_Hk3_CayleyPhase_cT_sub
import Theorems.hex_8a.hex_f3.Thm_GlobalTheory_Hk3_CayleyPhase_cT_smul
import Theorems.hex_66.hex_d3.Thm_GlobalTheory_Hk3_CayleyPhase_cT_herm
import Theorems.hex_7b.hex_65.Thm_GlobalTheory_Hk3_CayleyPhase_cT_skew
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_50.hex_91.Thm_GlobalTheory_Hk3_HoweDuality_entry_mem_of_mem_GLint
import Theorems.hex_54.hex_0c.Thm_GlobalTheory_Hk3_Inh_v_two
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
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.CayleyPhase
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
namespace GlobalTheory.Hk3.CayleyPhase
theorem _root_.solution : ∀ (L : Type) [Field L] [CharZero L] [Valued L (WithZero (Multiplicative ℤ))] (ϖ : L) (σ : L →+* L) (q : ℕ) (δ : L)
    (n n' : ℕ) (JS : GL (Fin n) L) (JT : GL (Fin n') L) (ψ : AddChar L ℂ),
    Formalism.UG.IsUnramInv ϖ σ q → Odd q → JS ∈ Formalism.UG.GLint (Fin n) (Formalism.UG.intL L) → JT ∈ Formalism.UG.GLint (Fin n') (Formalism.UG.intL L) →
    (∀ i j, σ ((JS : Matrix (Fin n) (Fin n) L) i j) = (JS : Matrix (Fin n) (Fin n) L) j i) →
    (∀ i j, σ ((JT : Matrix (Fin n') (Fin n') L) i j) = (JT : Matrix (Fin n') (Fin n') L) j i) →
    (Valued.v δ = 1 ∧ σ δ = -δ) → (∀ a ∈ Formalism.UG.intL L, σ a = a → ψ a = 1) → ∀ x : Matrix (Fin n') (Fin n) L,
    (∀ h : Formalism.UG.UJ σ (JT : Matrix (Fin n') (Fin n') L), (h : GL (Fin n') L) ∈ Formalism.UG.GLint (Fin n') (Formalism.UG.intL L) →
      (∀ i j, (((h : GL (Fin n') L) : Matrix (Fin n') (Fin n') L) * x - x) i j ∈ Formalism.UG.intL L) →
      ψ ((GlobalTheory.Hk3.locH σ δ JS JT x (((h : GL (Fin n') L) : Matrix (Fin n') (Fin n') L) * x - x) + σ (GlobalTheory.Hk3.locH σ δ JS JT x (((h : GL (Fin n') L) : Matrix (Fin n') (Fin n') L) * x - x))) / 2) = 1) →
    ∀ C : Matrix (Fin n') (Fin n') L, (∀ i j, σ (C i j) = - C j i) → (∀ i j, Valued.v (C i j) < 1) →
    (∀ i j, (C * x) i j ∈ Formalism.UG.intL L) →
    ψ ((δ * Matrix.trace (C * (x * ((JS⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) * Matrix.transpose (x.map σ))) + σ (δ * Matrix.trace (C * (x * ((JS⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) * Matrix.transpose (x.map σ))))) / 2) = 1 := by
  intro L _ _ _ ϖ σ q δ n n' JS JT ψ hU hq hJS hJT _hermS hermT hδ hψ x hyp C hskew hsmall hCx
  have h2 : Valued.v (2 : L) = 1 := GlobalTheory.Hk3.Inh.v_two hU hq
  have hσσ := hU.1
  have hσv := hU.2.1
  have hhalf : Valued.v ((2 : L)⁻¹) ≤ 1 := by rw [map_inv₀, h2, inv_one]
  have hσhalf : σ ((2 : L)⁻¹) = 2⁻¹ := by rw [map_inv₀, map_ofNat]
  have hδI : δ ∈ Formalism.UG.intL L := le_of_eq hδ.1
  set Jt : Matrix (Fin n') (Fin n') L := (JT : Matrix (Fin n') (Fin n') L) with hJt
  set Jti : Matrix (Fin n') (Fin n') L := ((JT⁻¹ : GL (Fin n') L) : Matrix (Fin n') (Fin n') L) with hJti
  set JSi : Matrix (Fin n) (Fin n) L := ((JS⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) with hJSi
  have hJtiI : IsIntM Jti := GlobalTheory.Hk3.HoweDuality.entry_mem_of_mem_GLint (inv_mem hJT)
  have hJSiI : IsIntM JSi := GlobalTheory.Hk3.HoweDuality.entry_mem_of_mem_GLint (inv_mem hJS)
  have hJJi : Jt * Jti = 1 := by rw [hJt, hJti, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hcJt : Formalism.UG.cT σ Jt = Jt := cT_herm σ hermT
  have hcC : Formalism.UG.cT σ C = -C := cT_skew σ hskew
  have hcJti : Formalism.UG.cT σ Jti * Jt = 1 := by
    calc Formalism.UG.cT σ Jti * Jt = Formalism.UG.cT σ Jti * Formalism.UG.cT σ Jt := by rw [hcJt]
      _ = Formalism.UG.cT σ (Jt * Jti) := (Formalism.UG.cT_mul σ _ _).symm
      _ = 1 := by rw [hJJi, Formalism.UG.cT_one]
  set Y : Matrix (Fin n') (Fin n') L := Jti * C with hYdef
  have hY : Formalism.UG.cT σ Y * Jt = -C := by rw [hYdef, Formalism.UG.cT_mul, hcC, Matrix.mul_assoc, hcJti, Matrix.mul_one]
  have hJY : Jt * Y = C := by rw [hYdef, ← Matrix.mul_assoc, hJJi, Matrix.one_mul]
  set Z : Matrix (Fin n') (Fin n') L := (2⁻¹ : L) • Y with hZdef
  have hZZ : Z + Z = Y := by
    rw [hZdef, ← add_smul]
    have : (2⁻¹ + 2⁻¹ : L) = 1 := by
      have h2ne : (2 : L) ≠ 0 := fun h => by rw [h, map_zero] at h2; exact zero_ne_one h2
      field_simp; norm_num
    rw [this, one_smul]
  have hZ : Formalism.UG.cT σ Z * Jt = -(Jt * Z) := by
    rw [hZdef, cT_smul, hσhalf, Matrix.smul_mul, hY, Matrix.mul_smul, hJY, smul_neg]
  have hYsmall : IsSmallM Y := int_mul_small hJtiI hsmall
  have hZsmall : IsSmallM Z := small_smul hhalf hYsmall
  obtain ⟨hPdet, hPiI⟩ := inv_one_sub hZsmall
  obtain ⟨hQdet, hQiI⟩ := inv_one_add hZsmall
  set Pi := (1 - Z)⁻¹ with hPi
  set Qi := (1 + Z)⁻¹ with hQi
  have hP1 : Pi * (1 - Z) = 1 := Matrix.nonsing_inv_mul _ hPdet
  have hP2 : (1 - Z) * Pi = 1 := Matrix.mul_nonsing_inv _ hPdet
  have hQ1 : Qi * (1 + Z) = 1 := Matrix.nonsing_inv_mul _ hQdet
  have hQ2 : (1 + Z) * Qi = 1 := Matrix.mul_nonsing_inv _ hQdet
  have hPs : Formalism.UG.cT σ Pi * (1 - Formalism.UG.cT σ Z) = 1 := by
    rw [← Formalism.UG.cT_one σ, ← cT_sub, ← Formalism.UG.cT_mul, hP2]
  let k : GL (Fin n') L := ⟨Pi * (1 + Z), Qi * (1 - Z), by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (1 + Z), hQ2, Matrix.one_mul, hP1], by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (1 - Z), hP2, Matrix.one_mul, hQ1]⟩
  have hkU : k ∈ Formalism.UG.UJ σ Jt := by
    show Formalism.UG.cT σ (Pi * (1 + Z)) * Jt * (Pi * (1 + Z)) = Jt
    rw [Formalism.UG.cT_mul, cT_add, Formalism.UG.cT_one]
    exact cayley_unitary_ring hZ hP1 hP2 hQ1 hQ2 hPs
  have hIZ : IsIntM (1 + Z) := isIntM_add (fun i j => by
    rw [Matrix.one_apply]; split_ifs
    · exact one_mem _
    · exact zero_mem _) (isIntM_of_small hZsmall)
  have hIZ' : IsIntM (1 - Z) := by
    rw [sub_eq_add_neg]
    exact isIntM_add (fun i j => by
      rw [Matrix.one_apply]; split_ifs
      · exact one_mem _
      · exact zero_mem _) (isIntM_neg (isIntM_of_small hZsmall))
  have hkI : k ∈ Formalism.UG.GLint (Fin n') (Formalism.UG.intL L) :=
    mem_GLint_of_int (isIntM_mul hPiI hIZ) (isIntM_mul hQiI hIZ')
  obtain ⟨hr1, hr2⟩ := cayley_ring hP1 hP2
  set u := Pi * (Z * x) with hudef
  have hYxI : IsIntM (Y * x) := by rw [hYdef, Matrix.mul_assoc]; exact isIntM_mul hJtiI hCx
  have huI : IsIntM u := by
    rw [hudef, hZdef, Matrix.smul_mul]; exact isIntM_mul hPiI (isIntM_smul hhalf hYxI)
  have hkx : Pi * (1 + Z) * x - x = Y * x + Y * u := by
    have e1 : Pi * (1 + Z) * x - x = (Pi * (1 + Z) - 1) * x := by rw [Matrix.sub_mul, Matrix.one_mul]
    have e2 : Pi = 1 + Pi * Z := by rw [← hr2]; abel
    rw [e1, hr1, hZZ]
    calc Y * Pi * x = Y * (1 + Pi * Z) * x := by rw [← e2]
      _ = Y * x + Y * u := by simp only [hudef, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc]
  have hkxI : ∀ i j, (Pi * (1 + Z) * x - x : Matrix (Fin n') (Fin n) L) i j ∈ Formalism.UG.intL L := by
    rw [hkx]; exact isIntM_add hYxI (isIntM_mul (isIntM_of_small hYsmall) huI)
  have h3 := hyp ⟨k, hkU⟩ hkI hkxI
  change ψ ((GlobalTheory.Hk3.locH σ δ JS JT x (Pi * (1 + Z) * x - x) + σ (GlobalTheory.Hk3.locH σ δ JS JT x (Pi * (1 + Z) * x - x))) / 2) = 1 at h3
  have hY' : ∀ {p : Type} (M : Matrix (Fin n') p L), Formalism.UG.cT σ Y * (Jt * M) = -(C * M) := by
    intro p M; rw [← Matrix.mul_assoc, hY, Matrix.neg_mul]
  have hb : GlobalTheory.Hk3.locH σ δ JS JT x (Y * x + Y * u) =
      -(δ * Matrix.trace (C * (x * JSi * Matrix.transpose (x.map σ)))) +
        δ * Matrix.trace (JSi * Formalism.UG.cT σ u * (-(C * x))) := by
    unfold GlobalTheory.Hk3.locH
    change δ * Matrix.trace (JSi * Formalism.UG.cT σ (Y * x + Y * u) * Jt * x) = _
    rw [cT_add, Formalism.UG.cT_mul σ Y x, Formalism.UG.cT_mul σ Y u]
    have e : JSi * (Formalism.UG.cT σ x * Formalism.UG.cT σ Y + Formalism.UG.cT σ u * Formalism.UG.cT σ Y) * Jt * x =
        -((JSi * Formalism.UG.cT σ x) * (C * x)) + JSi * Formalism.UG.cT σ u * (-(C * x)) := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, hY', Matrix.mul_neg, Matrix.neg_mul]
    rw [e, Matrix.trace_add, Matrix.trace_neg, Matrix.trace_mul_comm (JSi * Formalism.UG.cT σ x), mul_add, mul_neg]
    simp only [Matrix.mul_assoc, Formalism.UG.cT]
  rw [hkx, hb] at h3
  set a := δ * Matrix.trace (C * (x * JSi * Matrix.transpose (x.map σ))) with ha
  set b' := δ * Matrix.trace (JSi * Formalism.UG.cT σ u * (-(C * x))) with hb'
  have hb'I : b' ∈ Formalism.UG.intL L :=
    mul_mem hδI (trace_mem (isIntM_mul (isIntM_mul hJSiI (isIntM_cT hσv huI)) (isIntM_neg hCx)))
  have hσb'I : σ b' ∈ Formalism.UG.intL L := by rw [mem_int, hσv]; exact hb'I
  have hc : ψ ((b' + σ b') / 2) = 1 := by
    apply hψ
    · rw [div_eq_mul_inv]; exact mul_mem (add_mem hb'I hσb'I) hhalf
    · rw [map_div₀, map_add, hσσ, map_ofNat, add_comm]
  have e3 : (-a + b' + σ (-a + b')) / 2 = -((a + σ a) / 2) + (b' + σ b') / 2 := by
    rw [map_add, map_neg]; ring
  rw [e3, AddChar.map_add_eq_mul, hc, mul_one] at h3
  calc ψ ((a + σ a) / 2) = ψ ((a + σ a) / 2) * ψ (-((a + σ a) / 2)) := by rw [h3, mul_one]
    _ = 1 := by rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
end GlobalTheory.Hk3.CayleyPhase
