-- Prove2me | Definitions.hex_8e.hex_9d.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_LocalCentralUnits_IsSemisimpleInducedParam
-- name    : Development_AutomorphicArithmetic_Foundations_LocalLanglands_LocalCentralUnits_IsSemisimpleInducedParam
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T02:37:11.178949+00:00
-- url     : https://prove2.me/theorems/8e9de34e-5dc2-5981-ad42-6ffde3d6d071
-- title:
--   Is Semisimple Induced Param
-- statement:
--   Definitions and structural lemmas for Is Semisimple Induced Param, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/LocalLanglands/LocalCentralUnits/IsSemisimpleInducedParam.lean

import Definitions.hex_72.hex_39.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_RecTTransport
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_ff.hex_45.Thm_GlobalTheory_GLp_ParLabel_key
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_WeilDeligne_qPow_zero
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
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
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
import Theorems.hex_a1.hex_9b.Thm_Reformulated_TransposeInverseTheory_coe_transposeInv
import Theorems.hex_69.hex_6f.Thm_Reformulated_TransposeInverseTheory_transposeInv_symm
import Theorems.hex_3a.hex_fb.Thm_Reformulated_TransposeInverseTheory_transposeInv_transposeInv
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
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CuspRep.lie_apply
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpChar_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_lpSp
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDual_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpSum_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk
attribute [local simp] GlobalTheory.WeilDeligne.coe_qPow
attribute [local simp] GlobalTheory.WeilDeligne.deg_ineIncl
attribute [local simp] GlobalTheory.WeilDeligne.qPow_zero
attribute [local simp] GlobalTheory.WeilDeligne.unrChar_apply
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
attribute [local simp] Reformulated.TransposeInverseTheory.coe_transposeInv
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_symm
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_transposeInv


set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
namespace UpperTheory.Zero.LLC.InducedExistence
def per (n : ℕ) (b : ℂ) : Submodule ℂ (ℤ → ℂ) where
  carrier := {f | ∀ j, f (j + n) = b * f j}
  add_mem' := fun {f g} hf hg j => by simp only [Pi.add_apply, hf j, hg j]; ring
  zero_mem' := fun j => by simp
  smul_mem' := fun c f hf j => by simp only [Pi.smul_apply, hf j, smul_eq_mul]; ring
theorem per_add_mul {n : ℕ} {b : ℂ} (hb : b ≠ 0) {f : ℤ → ℂ} (hf : f ∈ per n b) (m j : ℤ) :
    f (j + m * n) = b ^ m * f j := by
  induction m using Int.induction_on generalizing j with
  | zero => simp
  | succ m ih =>
    have := hf (j + m * n)
    rw [ih] at this
    rw [show j + ((m : ℤ) + 1) * n = j + m * n + n by ring, this, zpow_add_one₀ hb]
    ring
  | pred m ih =>
    have h1 := hf (j + (-(m : ℤ) - 1) * n)
    rw [show j + (-(m : ℤ) - 1) * n + n = j + (-(m : ℤ)) * n by ring, ih] at h1
    rw [zpow_sub_one₀ hb]
    field_simp
    rw [h1]
    field_simp
def perExt (n : ℕ) (hn : 0 < n) (b : ℂ) (g : Fin n → ℂ) (j : ℤ) : ℂ :=
  b ^ (j / n) * g ⟨(j % n).toNat, by
    have h1 : 0 ≤ j % n := Int.emod_nonneg _ (by omega)
    have h2 : j % n < n := Int.emod_lt_of_pos _ (by omega)
    omega⟩
theorem perExt_mem {n : ℕ} (hn : 0 < n) {b : ℂ} (hb : b ≠ 0) (g : Fin n → ℂ) :
    perExt n hn b g ∈ per n b := fun j => by
  have hn' : (n : ℤ) ≠ 0 := by omega
  have h1 : (j + n) / n = j / n + 1 := Int.add_ediv_of_dvd_right (dvd_refl _) |>.trans (by rw [Int.ediv_self hn'])
  have h2 : (j + n) % n = j % n := Int.add_emod_right _ _
  simp only [perExt, h1, h2, zpow_add_one₀ hb]
  ring
theorem perExt_coe {n : ℕ} (hn : 0 < n) (b : ℂ) (g : Fin n → ℂ) (i : Fin n) :
    perExt n hn b g (i : ℕ) = g i := by
  have h1 : ((i : ℕ) : ℤ) / n = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
  have h2 : ((i : ℕ) : ℤ) % n = (i : ℕ) := Int.emod_eq_of_lt (by omega) (by omega)
  simp only [perExt, h1, h2, zpow_zero, one_mul, Int.toNat_natCast]
def perEquiv (n : ℕ) (hn : 0 < n) {b : ℂ} (hb : b ≠ 0) : per n b ≃ₗ[ℂ] (Fin n → ℂ) where
  toFun f i := f.1 (i : ℕ)
  map_add' f g := rfl
  map_smul' c f := rfl
  invFun g := ⟨perExt n hn b g, perExt_mem hn hb g⟩
  left_inv f := Subtype.ext (funext fun j => by
    have hn' : (n : ℤ) ≠ 0 := by omega
    have h0 : 0 ≤ j % n := Int.emod_nonneg _ hn'
    have h1 : (((j % n).toNat : ℕ) : ℤ) = j % n := Int.toNat_of_nonneg h0
    have h2 := per_add_mul hb f.2 (j / n) (j % n)
    have h3 : j % n + j / n * n = j := by
      have := Int.emod_add_mul_ediv j n
      linarith
    rw [h3] at h2
    simp only [perExt]
    rw [h2, h1])
  right_inv g := funext fun i => perExt_coe hn b g i
@[simp] theorem perEquiv_apply {n : ℕ} {hn : 0 < n} {b : ℂ} {hb : b ≠ 0} (f : per n b) (i : Fin n) :
    perEquiv n hn hb f i = f.1 (i : ℕ) := rfl
section Weil
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
def cj (φ : Weil h) (m : ℤ) (t : Ine (F := E) A) : Ine (F := E) A :=
  ⟨((φ ^ m * ineIncl h t * (φ ^ m)⁻¹ : Weil h) : G E Ω), deg_eq_zero_iff.mp (by simp)⟩
theorem ineIncl_cj (φ : Weil h) (m : ℤ) (t : Ine (F := E) A) :
    ineIncl h (cj φ m t) = φ ^ m * ineIncl h t * (φ ^ m)⁻¹ := rfl
theorem eta_cj {φ : Weil h} {η : ℤ → (Ine (F := E) A →* ℂˣ)}
    (h1 : ∀ (j : ℤ) (t t' : Ine (F := E) A), ineIncl h t' = φ * ineIncl h t * φ⁻¹ → η j t' = η (j + 1) t)
    (m j : ℤ) (t : Ine (F := E) A) : η (j + m) t = η j (cj φ m t) := by
  induction m using Int.induction_on generalizing j t with
  | zero =>
    have : cj φ 0 t = t := Subtype.ext (by simp [cj])
    simp [this]
  | succ m ih =>
    have e1 : j + ((m : ℤ) + 1) = (j + 1) + m := by ring
    rw [e1, ih (j + 1) t]
    refine (h1 j (cj φ m t) (cj φ (m + 1) t) ?_).symm
    rw [ineIncl_cj, ineIncl_cj]
    group
  | pred m ih =>
    have e1 : j + (-(m : ℤ) - 1) = (j - 1) + (-(m : ℤ)) := by ring
    rw [e1, ih (j - 1) t]
    have := h1 (j - 1) (cj φ (-(m : ℤ) - 1) t) (cj φ (-(m : ℤ)) t) (by
      rw [ineIncl_cj, ineIncl_cj]
      group)
    rw [this, sub_add_cancel]
def tau {φ : Weil h} (hφ : deg φ = 1) (σ : Weil h) : Ine (F := E) A :=
  ⟨(((φ ^ deg σ)⁻¹ * σ : Weil h) : G E Ω), deg_eq_zero_iff.mp (by simp [hφ])⟩
theorem tau_mul {φ : Weil h} (hφ : deg φ = 1) (σ σ' : Weil h) :
    tau hφ (σ * σ') = cj φ (-deg σ') (tau hφ σ) * tau hφ σ' := by
  have key : (φ ^ deg (σ * σ'))⁻¹ * (σ * σ') =
      (φ ^ (-deg σ') * ((φ ^ deg σ)⁻¹ * σ) * (φ ^ (-deg σ'))⁻¹) * ((φ ^ deg σ')⁻¹ * σ') := by
    rw [deg_mul, zpow_add]
    group
  exact Subtype.ext (congrArg (Subtype.val : Weil h → G E Ω) key)
theorem tau_zpow {φ : Weil h} (hφ : deg φ = 1) (m : ℤ) : tau hφ (φ ^ m) = 1 :=
  Subtype.ext (by simp [tau, hφ])
def act {φ : Weil h} (hφ : deg φ = 1) (η : ℤ → (Ine (F := E) A →* ℂˣ)) (σ : Weil h) :
    Module.End ℂ (ℤ → ℂ) where
  toFun f j := ((η (j + deg σ) (tau hφ σ) : ℂˣ) : ℂ) * f (j + deg σ)
  map_add' f g := funext fun j => by simp [mul_add]
  map_smul' c f := funext fun j => by simp; ring
theorem act_mem {φ : Weil h} (hφ : deg φ = 1) {η : ℤ → (Ine (F := E) A →* ℂˣ)} {n : ℕ} {b : ℂ}
    (h2 : ∀ j j' : ℤ, η j = η j' ↔ (n : ℤ) ∣ j - j') (σ : Weil h) {f : ℤ → ℂ} (hf : f ∈ per n b) :
    act hφ η σ f ∈ per n b := fun j => by
  have e1 : η (j + n + deg σ) = η (j + deg σ) := (h2 _ _).2 ⟨1, by ring⟩
  show ((η (j + n + deg σ) (tau hφ σ) : ℂˣ) : ℂ) * f (j + n + deg σ) =
    b * (((η (j + deg σ) (tau hφ σ) : ℂˣ) : ℂ) * f (j + deg σ))
  rw [e1, show j + n + deg σ = j + deg σ + n by ring, hf]
  ring
def rho0 {φ : Weil h} (hφ : deg φ = 1) {η : ℤ → (Ine (F := E) A →* ℂˣ)} {n : ℕ} (b : ℂ)
    (h1 : ∀ (j : ℤ) (t t' : Ine (F := E) A), ineIncl h t' = φ * ineIncl h t * φ⁻¹ → η j t' = η (j + 1) t)
    (h2 : ∀ j j' : ℤ, η j = η j' ↔ (n : ℤ) ∣ j - j') : Representation ℂ (Weil h) (per n b) where
  toFun σ := (act hφ η σ).restrict fun f hf => act_mem hφ h2 σ hf
  map_one' := LinearMap.ext fun f => Subtype.ext (funext fun j => by
    show ((η (j + deg (1 : Weil h)) (tau hφ 1) : ℂˣ) : ℂ) * f.1 (j + deg (1 : Weil h)) = f.1 j
    have : tau hφ (1 : Weil h) = 1 := by simpa using tau_zpow hφ 0
    rw [this, deg_one]
    simp)
  map_mul' σ σ' := LinearMap.ext fun f => Subtype.ext (funext fun j => by
    show ((η (j + deg (σ * σ')) (tau hφ (σ * σ')) : ℂˣ) : ℂ) * f.1 (j + deg (σ * σ')) =
      ((η (j + deg σ) (tau hφ σ) : ℂˣ) : ℂ) *
        (((η (j + deg σ + deg σ') (tau hφ σ') : ℂˣ) : ℂ) * f.1 (j + deg σ + deg σ'))
    have e1 := eta_cj h1 (-deg σ') (j + deg σ + deg σ') (tau hφ σ)
    rw [show j + deg σ + deg σ' + -deg σ' = j + deg σ by ring] at e1
    rw [tau_mul, map_mul, deg_mul, ← add_assoc, ← e1, Units.val_mul]
    ring)
section Rho
variable {φ : Weil h} (hφ : deg φ = 1) {η : ℤ → (Ine (F := E) A →* ℂˣ)} {n : ℕ} {b : ℂ}
  (h1 : ∀ (j : ℤ) (t t' : Ine (F := E) A), ineIncl h t' = φ * ineIncl h t * φ⁻¹ → η j t' = η (j + 1) t)
  (h2 : ∀ j j' : ℤ, η j = η j' ↔ (n : ℤ) ∣ j - j')
end Rho
end Weil
end UpperTheory.Zero.LLC.InducedExistence
end


