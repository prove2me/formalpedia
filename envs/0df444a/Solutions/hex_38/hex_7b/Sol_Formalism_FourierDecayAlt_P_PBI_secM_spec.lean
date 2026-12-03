-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBI.secM_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:00:05.9189+00:00
-- url     : https://prove2.me/submissions/563a4281-3dc8-4e35-92f2-a8f1011abbd2

import Definitions.hex_fb.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SqrtDivMulEqSqrtMul
import Definitions.hex_26.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffAtSecondCoordinate
import Definitions.hex_31.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsMeasurableSection
import Theorems.hex_a0.hex_61.Thm_Formalism_FourierDecayAlt_P_PBI_ysco_xco
import Theorems.hex_8a.hex_26.Thm_Formalism_FourierDecayAlt_P_PBI_xco_ysco
import Theorems.hex_f3.hex_4b.Thm_Formalism_FourierDecayAlt_P_PBI_ysco_ysco
import Theorems.hex_cc.hex_fb.Thm_Formalism_FourierDecayAlt_P_PBI_ph_ne
import Theorems.hex_91.hex_5b.Thm_Formalism_FourierDecayAlt_P_PBI_nco_xco
import Theorems.hex_e7.hex_34.Thm_Formalism_FourierDecayAlt_P_PBI_nco_ysco
import Theorems.hex_e2.hex_84.Thm_Formalism_FourierDecayAlt_P_PBI_nco_self
import Theorems.hex_27.hex_84.Thm_Formalism_FourierDecayAlt_P_PBI_herm_x_cvec
import Theorems.hex_84.hex_62.Thm_Formalism_FourierDecayAlt_P_PBI_prW_cvec
import Theorems.hex_b9.hex_f4.Thm_Formalism_FourierDecayAlt_P_B2x4_herm_smul_right
import Theorems.hex_18.hex_68.Thm_Formalism_FourierDecayAlt_P_B2x5_herm_neg_right
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_88.hex_d6.Thm_Formalism_FourierDecayAlt_P_B2x6_herm_smul_right
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_3d.hex_80.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_cast_or_last
import Theorems.hex_07.hex_04.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_fvec_cs
import Theorems.hex_66.hex_cd.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_fvec_lastI
import Theorems.hex_39.hex_bc.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_herm_m0_mulVec_invariant
import Theorems.hex_4d.hex_0c.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_herm_neg_right
import Theorems.hex_21.hex_68.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_herm_self_alt
import Theorems.hex_62.hex_65.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_mul_UH
import Theorems.hex_4b.hex_a0.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_orthoProj_m0_intertwine
import Theorems.hex_1d.hex_a6.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_reduced_matrix_of_stabilizer
import Theorems.hex_e5.hex_62.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_sig_UH
import Theorems.hex_f8.hex_66.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_sig_fix
import Theorems.hex_7b.hex_93.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_sig_u
import Theorems.hex_95.hex_ce.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_fvec_cs
import Theorems.hex_f0.hex_12.Thm_Formalism_FourierDecayAlt_P_HermitianProjections_herm_smul_right
import Theorems.hex_35.hex_ec.Thm_Formalism_FourierDecayAlt_P_Mx8_z_mem
import Theorems.hex_53.hex_36.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_det_ne_of_gPoly
import Theorems.hex_ab.hex_da.Thm_Formalism_FourierDecayAlt_P_PBI_cvec_add
import Theorems.hex_10.hex_69.Thm_Formalism_FourierDecayAlt_P_PBI_cvec_smul
import Theorems.hex_e0.hex_ed.Thm_Formalism_FourierDecayAlt_P_PBI_cvec_sum
import Theorems.hex_f8.hex_03.Thm_Formalism_FourierDecayAlt_P_PBI_hco_symm
import Theorems.hex_ba.hex_ea.Thm_Formalism_FourierDecayAlt_P_PBI_herm_cvec
import Theorems.hex_a8.hex_93.Thm_Formalism_FourierDecayAlt_P_PBI_mul_kap
import Theorems.hex_bb.hex_76.Thm_Formalism_FourierDecayAlt_P_PBI_ph_conj
import Theorems.hex_50.hex_8c.Thm_Formalism_FourierDecayAlt_P_PBI_sum_kap_be
import Theorems.hex_5f.hex_00.Thm_Formalism_FourierDecayAlt_P_PBI_xco_fco
import Theorems.hex_df.hex_ec.Thm_Formalism_FourierDecayAlt_P_PBI_xco_gram
import Theorems.hex_62.hex_16.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_sum
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_55.hex_70.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_add
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_6b.hex_2e.Thm_Formalism_FourierDecayAlt_P_S6x6_conj_conj
import Theorems.hex_cd.hex_53.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_herm_smul_right
import Theorems.hex_6e.hex_4b.Thm_Formalism_FourierDecayAlt_P_unitary_group_closed
import Theorems.hex_ec.hex_32.Thm_Formalism_FourierDecayAlt_Q_EabGlW_hinv
import Theorems.hex_a5.hex_f4.Thm_Formalism_FourierDecayAlt_Q_EabGlW_hsq
import Theorems.hex_fa.hex_cf.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_hinv
import Theorems.hex_fa.hex_b6.Thm_P2M_Formalism_FourierDecayAlt_P_Dx2_DF_herm_z__54032ba00121
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBI
open Finset Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.Dx2.DF
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
namespace Formalism.FourierDecayAlt.P.PBI
theorem _root_.solution (S : B.RealPlaceData k r Wp Wq) (ν' : Fin (2 * r + k + 1) → ℂ) (m₀ : B.Mat k r)
    (hbase : D.IsBaseFrame S ν' m₀) (Zm : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)
    (hG : 0 < gPoly (Tz k r S.z * Tz k r S.z') Zm) :
    secM S.z' ν' m₀ (Tz k r S.z) (Tz k r S.z') Zm ∈ B.GV k r ∧
      Zhat k r S.z S.z' (secM S.z' ν' m₀ (Tz k r S.z) (Tz k r S.z') Zm) = Zm ∧
      D.IsDFrame S ν' m₀ (secM S.z' ν' m₀ (Tz k r S.z) (Tz k r S.z') Zm) := by
  obtain ⟨hν, hνz, hνν, ⟨hmU, hmfix⟩, hmz⟩ := hbase
  have hme : ∀ a : Fin r, m₀ *ᵥ ee k r a = ee k r a := fun a => (hmfix a a.isLt).1
  have hms : ∀ a : Fin r, m₀ *ᵥ es k r a = es k r a := fun a => (hmfix a a.isLt).2
  have hz := S.z_mem
  have hz' := S.z'_mem
  have hT := S.T_pos
  have hT' := S.T'_pos
  set T := Tz k r S.z with hTdef
  set T' := Tz k r S.z' with hT'def
  set s := Real.sqrt T' with hsdef
  have hs : 0 < s := Real.sqrt_pos.2 hT'
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hs2 : s ^ 2 = T' := Real.sq_sqrt hT'.le
  have hzz : herm (Hpk k r) S.z' S.z' = -((s : ℂ) ^ 2) := by
    rw [herm_self_alt]; congr 1; exact_mod_cast hs2.symm
  have hzzT : herm (Hpk k r) S.z' S.z' = -((T' : ℝ) : ℂ) := herm_self_alt
  have hzz0 : herm (Hpk k r) S.z' S.z' ≠ 0 := by rw [hzz]; simpa using hs'
  have hzν : herm (Hpk k r) S.z' ν' = 0 := herm_zν hνz
  set μ := Real.sqrt (T' / T) with hμdef
  have hμ : 0 < μ := Real.sqrt_pos.2 (div_pos hT' hT)
  have hμ' : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ.ne'
  have hdet : Zm.det ≠ 0 := Sm.det_ne_of_gPoly (T := T) (T' := T') hT hT' hG
  have hdn : (‖Zm.det‖ : ℝ) ≠ 0 := norm_ne_zero_iff.mpr hdet
  have hdn' : 0 < ‖Zm.det‖ := norm_pos_iff.mpr hdet
  set Y := Yv S.z' ν' T T' Zm with hYdef
  set σ := smat (Hpk k r) (uB S.z' ν') (wB S.z' ν' s) Y with hσdef
  have hcv : ∀ c d : Co r, herm (Hpk k r) (cvec k S.z' ν' c) (cvec k S.z' ν' d) = hco T' c d :=
    herm_cvec hz' hν hνz hνν
  show m₀ * σ ∈ B.GV k r ∧ Zhat k r S.z S.z' (m₀ * σ) = Zm ∧ D.IsDFrame S ν' m₀ (m₀ * σ)

  have hxx := xco_gram T T' Zm hT hT' hdet hG
  have hxy := xco_ysco T T' Zm hT hT' hdet hG
  have hyx := ysco_xco T T' Zm hT hT' hdet hG
  have hyy := ysco_ysco T T' Zm hT hT' hdet hG
  have hnx := nco_xco T T' Zm hT hT' hdet hG
  have hny := nco_ysco T T' Zm hT hT' hdet hG
  have hnn := nco_self T T' Zm hT hT' hdet hG
  have hxn : ∀ d, hco T' (xco T T' Zm d) (nco T T' Zm) = 0 := fun d => by rw [hco_symm, hnx]; simp
  have hyn : ∀ e, hco T' (ysco T T' Zm e) (nco T T' Zm) = 0 := fun e => by rw [hco_symm, hny]; simp
  have h3 : ∀ i j, herm (Hpk k r) (Y i) (Y j) = herm (Hpk k r) (uB S.z' ν' i) (uB S.z' ν' j) := by
    intro i j
    rcases i with ((b | b) | i) <;> rcases j with ((c | c) | j)
    all_goals try fin_cases i
    all_goals try fin_cases j
    all_goals simp only [hYdef, Yv, uB, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, hcv]
    all_goals simp [hxx, hxy, hyx, hyy, hnx, hny, hnn, hxn, hyn, Ap, Fin.castSucc_inj, Fin.castSucc_ne_last,
      h_w_ee hz', h_w_ee hν, h_w_es hz', h_w_es hν, h_ee_w hz', h_ee_w hν, h_es_w hz', h_es_w hν, hzz, hνz,
      hνν, hzν, hs2]
    all_goals first
      | (intro h; exact Fin.castSucc_ne_last _ h.symm)
      | (split_ifs <;> simp_all)
      | (exact_mod_cast hs2.symm)
      | (simp only [hT'def, ← hs2]; push_cast; ring)
  have h4 : ∀ x, (∀ j, herm (Hpk k r) x (uB S.z' ν' j) = 0) → ∀ i, herm (Hpk k r) x (Y i) = 0 := by
    intro x hx i
    have he : ∀ a, herm (Hpk k r) x (ee k r a) = 0 := fun a => hx (Sum.inl (Sum.inl a))
    have hs0 : ∀ a, herm (Hpk k r) x (es k r a) = 0 := fun a => hx (Sum.inl (Sum.inr a))
    have hz0 : herm (Hpk k r) x S.z' = 0 := by simpa [uB] using hx (Sum.inr 0)
    have hn0 : herm (Hpk k r) x ν' = 0 := by simpa [uB] using hx (Sum.inr 1)
    obtain ⟨c, hc⟩ : ∃ c, Y i = cvec k S.z' ν' c := by
      rcases i with ((b | b) | j)
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · fin_cases j
        · exact ⟨xco T T' Zm (Fin.last r), rfl⟩
        · exact ⟨nco T T' Zm, rfl⟩
    rw [hc, herm_x_cvec]
    simp [he, hs0, hz0, hn0]
  have hσU : σ ∈ UH (Hpk k r) := sig_UH Y hz' hν hs hzz hνz hνν h3 h4
  have hσu : ∀ i, σ *ᵥ uB S.z' ν' i = Y i := sig_u Y hz' hν hs hzz hνz hνν
  have hγ : m₀ * σ ∈ UH (Hpk k r) := mul_UH hmU hσU
  have hγu : IsUnit (m₀ * σ).det := (Formalism.FourierDecayAlt.P.unitary_group_closed k r).unit _ hγ
  have hm0u : IsUnit m₀.det := (Formalism.FourierDecayAlt.P.unitary_group_closed k r).unit _ hmU
  have hσf : ∀ b, σ *ᵥ fvec k r S.z' b = cvec k S.z' ν' (xco T T' Zm b) := by
    intro b
    rcases cast_or_last b with hb | ⟨b', rfl⟩
    · subst hb; rw [fvec_lastI]; exact hσu (Sum.inr 0)
    · rw [fvec_cs]; exact hσu (Sum.inl (Sum.inl b'))
  have hσc : ∀ d : Co r, σ *ᵥ cvec k S.z' ν' d = cvec k S.z' ν' ((∑ a, d.1 a • xco T T' Zm a.castSucc) +
      (∑ b, d.2.1 b • ysco T T' Zm b) + d.2.2.1 • xco T T' Zm (Fin.last r) + d.2.2.2 • nco T T' Zm) := by
    intro d
    simp only [cvec_add, cvec_sum, cvec_smul]
    simp only [cvec, Matrix.mulVec_add, Matrix.mulVec_sum, Matrix.mulVec_smul]
    have e1 : ∀ a, σ *ᵥ ee k r a = cvec k S.z' ν' (xco T T' Zm a.castSucc) := fun a => hσu (Sum.inl (Sum.inl a))
    have e2 : ∀ a, σ *ᵥ es k r a = cvec k S.z' ν' (ysco T T' Zm a) := fun a => hσu (Sum.inl (Sum.inr a))
    have e3 : σ *ᵥ S.z' = cvec k S.z' ν' (xco T T' Zm (Fin.last r)) := hσu (Sum.inr 0)
    have e4 : σ *ᵥ ν' = cvec k S.z' ν' (nco T T' Zm) := hσu (Sum.inr 1)
    simp only [e1, e2, e3, e4, cvec]

  have hsq : (μ : ℂ)⁻¹ = ((Real.sqrt (T / T') : ℝ) : ℂ) := by
    rw [hμdef, ← Complex.ofReal_inv, ← Real.sqrt_inv, inv_div]
  have hff : ∀ a, fvec k r ((μ : ℂ)⁻¹ • S.z') a = cvec k S.z' ν' (fco T T' a) := by
    intro a
    rcases cast_or_last a with ha | ⟨a', rfl⟩
    · subst ha
      rw [fvec_lastI, hsq]
      simp [cvec, fco, Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm]
    · rw [fvec_cs]
      simp [cvec, fco, Fin.castSucc_ne_last, Fin.castSucc_inj, Pi.single_apply, ite_smul]
  have hZ : Zhat k r S.z S.z' (m₀ * σ) = Zm := by
    ext a b
    rw [reduced_matrix_of_stabilizer m₀ σ hmU hme μ hμ.ne' hmz a b, hσf, hff, hcv, xco_fco T T' Zm hT hT' hdet]
  refine ⟨hγ, hZ, ?_, ?_, ?_⟩
  ·
    have hsG : 0 < sGT T T' Zm := Real.sqrt_pos.2 (div_pos hG hT)
    refine ⟨sGT T T' Zm / ‖Zm.det‖, div_pos hsG hdn', ?_⟩
    have hcof : D.cofR S (m₀ * σ) = m₀ *ᵥ cvec k S.z' ν' (∑ b, kap Zm b • xco T T' Zm b) := by
      unfold D.cofR
      rw [hZ, cvec_sum, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [← Matrix.mulVec_mulVec, hσf, cvec_smul, Matrix.mulVec_smul, kap]
    rw [hcof, orthoProj_m0_intertwine m₀ hmU hme hms hz hz' μ hμ.ne' hmz hzz0, prW_cvec hz' hν hνz hzz0, Matrix.mulVec_smul, hZ]
    congr 1
    have hsum : (∑ b, kap Zm b • xco T T' Zm b).2.2.2 = ∑ b, kap Zm b * be T T' Zm b := by
      simp [Prod.snd_sum, xco]
    rw [hsum, sum_kap_be T T' Zm hdet, ph]
    push_cast
    field_simp
  ·
    have hsG : 0 < sGT' T T' Zm := Real.sqrt_pos.2 (div_pos hG hT')
    have hsG0 : ((sGT' T T' Zm : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsG.ne'
    have hph := ph_ne Zm hdet
    refine ⟨sGT' T T' Zm / ‖Zm.det‖, div_pos hsG hdn', ?_⟩
    have hfz : ∀ a, fvec k r S.z a = m₀ *ᵥ cvec k S.z' ν' (fco T T' a) := by
      intro a
      rw [← hff]
      rcases cast_or_last a with ha | ⟨a', rfl⟩
      · subst ha
        rw [fvec_lastI, fvec_lastI, Matrix.mulVec_smul, hmz, smul_smul, inv_mul_cancel₀ hμ', one_smul]
      · rw [fvec_cs, fvec_cs, hme]
    have hcofL : D.cofL S (m₀ * σ) = m₀ *ᵥ cvec k S.z' ν' (cofco T T' Zm) := by
      unfold D.cofL
      rw [hZ, cofco, cvec_sum, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [hfz, cvec_smul, Matrix.mulVec_smul]
    set d : Co r := (fun c => hco T' (cofco T T' Zm) (ysco T T' Zm c),
      fun b => hco T' (cofco T T' Zm) (xco T T' Zm b.castSucc),
      -(hco T' (cofco T T' Zm) (xco T T' Zm (Fin.last r)) / ((T' : ℝ) : ℂ)),
      ((sGT' T T' Zm : ℝ) : ℂ) / ph Zm) with hddef
    have hσd : σ *ᵥ cvec k S.z' ν' d = cvec k S.z' ν' (cofco T T' Zm) := by
      rw [hσc]
      congr 1
      have hn : (((sGT' T T' Zm : ℝ) : ℂ) / ph Zm) • nco T T' Zm = pco T T' Zm := by
        rw [nco, smul_smul, div_mul_div_comm, mul_comm (ph Zm), div_self (mul_ne_zero hsG0 hph), one_smul]
      simp only [hddef]
      rw [hn, pco]
      simp only [neg_smul, neg_div]
      abel
    have hinv : (m₀ * σ)⁻¹ *ᵥ D.cofL S (m₀ * σ) = cvec k S.z' ν' d := by
      have : (m₀ * σ) *ᵥ cvec k S.z' ν' d = D.cofL S (m₀ * σ) := by
        rw [← Matrix.mulVec_mulVec, hσd, hcofL]
      rw [← this, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hγu, Matrix.one_mulVec]
    rw [hinv, prW_cvec hz' hν hνz hzz0, hZ]
    congr 1
    simp only [hddef]
    have hpc := ph_conj Zm hdet
    have hph' : ph Zm = Zm.det / ((‖Zm.det‖ : ℝ) : ℂ) := rfl
    have hnorm : Zm.det * conj Zm.det = ((‖Zm.det‖ : ℝ) : ℂ) ^ 2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
    have hdn'' : ((‖Zm.det‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hdn
    rw [hph']
    push_cast
    field_simp
    first | exact hnorm.symm | linear_combination -hnorm | linear_combination (-(((sGT' T T' Zm : ℝ) : ℂ))) * hnorm
  ·
    intro u hu
    set v := m₀⁻¹ *ᵥ u with hvdef
    have hmv : m₀ *ᵥ v = u := by
      rw [hvdef, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hm0u, Matrix.one_mulVec]
    have hv1 : ∀ a : Fin r, herm (Hpk k r) v (ee k r a) = 0 := by
      intro a; have := (hu a.castSucc).1; rw [fvec_cs, ← hmv, ← hme a, herm_m0_mulVec_invariant m₀ hmU] at this; exact this
    have hzeq : S.z = (μ : ℂ)⁻¹ • (m₀ *ᵥ S.z') := by rw [hmz, smul_smul, inv_mul_cancel₀ hμ', one_smul]
    have hv2 : herm (Hpk k r) v S.z' = 0 := by
      have := (hu (Fin.last r)).1
      rw [fvec_lastI, ← hmv, hzeq, B2x4.herm_smul_right, herm_m0_mulVec_invariant m₀ hmU] at this
      simpa [hμ'] using this
    have hvY : ∀ b, herm (Hpk k r) v (cvec k S.z' ν' (xco T T' Zm b)) = 0 := by
      intro b; have := (hu b).2; rw [← hmv, ← Matrix.mulVec_mulVec, herm_m0_mulVec_invariant m₀ hmU, hσf] at this; exact this
    set t : Fin r → ℂ := fun a => herm (Hpk k r) v (es k r a) with htdef
    set tn : ℂ := herm (Hpk k r) v ν' with htndef
    have hlin : ∀ b, (∑ a, Zm a.castSucc b * conj (t a)) + be T T' Zm b * conj tn = 0 := by
      intro b
      have h := hvY b
      rw [herm_x_cvec] at h
      simp only [hv1, hv2, mul_zero, Finset.sum_const_zero, zero_add, add_zero, xco] at h
      have h' := congrArg conj h
      simp only [map_add, map_sum, map_mul, Complex.conj_conj, map_zero] at h'
      rw [← h']
    have htn : tn = 0 := by
      have hsum : ∑ b, kap Zm b * ((∑ a, Zm a.castSucc b * conj (t a)) + be T T' Zm b * conj tn) = 0 := by
        simp [hlin]
      have hsplit : ∑ b, kap Zm b * ((∑ a, Zm a.castSucc b * conj (t a)) + be T T' Zm b * conj tn) =
          (∑ a, conj (t a) * ∑ b, Zm a.castSucc b * kap Zm b) + conj tn * ∑ b, kap Zm b * be T T' Zm b := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by ring))
        · exact Finset.sum_congr rfl (fun b _ => by ring)
      rw [hsplit] at hsum
      simp only [mul_kap, Fin.castSucc_ne_last, if_false, mul_zero, Finset.sum_const_zero, zero_add,
        sum_kap_be T T' Zm hdet] at hsum
      have hsG : 0 < sGT T T' Zm := Real.sqrt_pos.2 (div_pos hG hT)
      have hsG0 : ((sGT T T' Zm : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsG.ne'
      have := mul_eq_zero.1 hsum
      rcases this with h | h
      · simpa using h
      · exfalso; exact mul_ne_zero hsG0 (ph_ne Zm hdet) h
    have ht : ∀ a, t a = 0 := by
      set w : Fin (r + 1) → ℂ := Fin.lastCases 0 (fun a => conj (t a)) with hwdef
      have hw : Matrix.vecMul w Zm = 0 := by
        ext b
        simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_castSucc, hwdef, Fin.lastCases_castSucc,
          Fin.lastCases_last, zero_mul, add_zero, Pi.zero_apply]
        have := hlin b
        rw [htn] at this
        simpa [mul_comm] using this
      have hw0 : w = 0 := by
        have hu' : IsUnit Zm.det := isUnit_iff_ne_zero.mpr hdet
        have : w = Matrix.vecMul (Matrix.vecMul w Zm) Zm⁻¹ := by
          rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hu', Matrix.vecMul_one]
        rw [this, hw, Matrix.zero_vecMul]
      intro a
      have := congrFun hw0 a.castSucc
      simp only [hwdef, Fin.lastCases_castSucc, Pi.zero_apply, map_eq_zero] at this
      exact this
    have hfix : σ *ᵥ v = v := by
      apply sig_fix Y v
      intro i
      rcases i with ((b | b) | i)
      · exact ht b
      · exact hv1 b
      · fin_cases i
        · simp [wB, B2x4.herm_smul_right, herm_neg_right, hv2]
        · simpa [wB] using htn
    have hinv : (m₀ * σ)⁻¹ *ᵥ u = v := by
      have : (m₀ * σ) *ᵥ v = u := by rw [← Matrix.mulVec_mulVec, hfix, hmv]
      rw [← this, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hγu, Matrix.one_mulVec]
    rw [hinv, ← hmv, orthoProj_m0_intertwine m₀ hmU hme hms hz hz' μ hμ.ne' hmz hzz0]
end Formalism.FourierDecayAlt.P.PBI
