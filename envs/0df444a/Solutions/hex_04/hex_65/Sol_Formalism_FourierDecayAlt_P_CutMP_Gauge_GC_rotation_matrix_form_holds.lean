-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.rotation_matrix_form_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:02:41.710035+00:00
-- url     : https://prove2.me/submissions/122453aa-8f7d-4cad-945f-f615a987cae8

import Definitions.hex_55.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRRotCut
import Definitions.hex_b1.hex_cc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCHolPhaseRel
import Definitions.hex_a7.hex_db.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRRMatFrom
import Theorems.hex_b8.hex_0e.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_RRMat_normSq_rot
import Theorems.hex_e3.hex_39.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_RRMat_wR_rot
import Theorems.hex_d2.hex_91.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_RRMat_exists_ann
import Theorems.hex_7b.hex_44.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_RRMat_hsVec_zero
import Theorems.hex_d9.hex_fc.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_RRMat_rotA_sum
import Theorems.hex_16.hex_f9.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_RRMat_rotA_smul
import Theorems.hex_2f.hex_b0.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_RRMat_ann_tz
import Theorems.hex_d8.hex_b4.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_RRMat_rot_eqv
import Theorems.hex_c1.hex_90.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_RRMat_rot_fib
import Theorems.hex_90.hex_a8.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_RRMat_rotA_add
import Theorems.hex_97.hex_4e.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_RRMat_rotA_zero
import Theorems.hex_19.hex_fd.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_RRMat_rotA_two_pi
import Theorems.hex_19.hex_f8.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_RRMat_hasDerivAt_pair
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_05.hex_dd.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_SSTr_exists_tr
import Theorems.hex_b9.hex_43.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_SSTr_hsVec_sum
import Theorems.hex_20.hex_af.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_SSTr_radBase
import Theorems.hex_43.hex_88.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_SSTr_trR_apply
import Theorems.hex_a4.hex_dc.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_SSTr_trR_inj
import Theorems.hex_cc.hex_ce.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_SSTr_wR_pos
import Theorems.hex_05.hex_86.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_actA_kap
import Theorems.hex_0e.hex_3b.Thm_Formalism_FourierDecayAlt_P_Dx2_Split_posL
import Theorems.hex_ad.hex_27.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_pi
import Theorems.hex_cc.hex_e1.Thm_Formalism_FourierDecayAlt_P_Fr9_zc
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_b6.hex_46.Thm_Formalism_FourierDecayAlt_P_LieListProducts_hsum
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_fa.hex_e2.Thm_Formalism_FourierDecayAlt_P_NFRadRedA_mem_domR
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_86.hex_95.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cc
import Theorems.hex_e1.hex_f0.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cl
import Theorems.hex_9f.hex_a9.Thm_Formalism_FourierDecayAlt_P_S3x7_border_lc
import Theorems.hex_9a.hex_eb.Thm_Formalism_FourierDecayAlt_P_S3x7_border_ll
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_ab.hex_22.Thm_PI_UnitaryGroupMassFormula_QmBorderFull_Four_inner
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
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cl
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_lc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_ll
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open RRMat
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
theorem _root_.solution : GTRRMatFrom := by
  intro hC hS hO Wp Wq _ _ _ _ _ _ P Bs X d hyp hsec e he hk hc Rt s hRK hRt
  obtain ⟨hpl, hk2, -⟩ := hyp
  have hB := SSTr.radBase P Bs hpl
  obtain ⟨ζ₀, hζ₀⟩ := exists_ann P
  set c₀ : Fin P.r → ℂ := fun _ => 1 with hc₀def
  have hc₀ : c₀ ∈ OmX P.r := fun _ => one_ne_zero
  set E : M.Ty P → (Wq →L[ℂ] Wp) := fun σ => e σ 0 with hEdef
  have heE : ∀ σ ζ, e σ ζ = E σ := fun σ ζ => hc σ ζ 0
  set w₀ : ℂ := ((wR P.k P.TT ζ₀ : ℝ) : ℂ) with hw₀def
  have hw₀ : w₀ ≠ 0 := by simp only [hw₀def]; exact_mod_cast (SSTr.wR_pos P hζ₀).ne'

  have hex : ∀ ρ' : M.Ty P, ∃ Φ : Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π',
      trR P Bs e Φ = (fun τ => if τ = ρ' then (1 : MA.SmQ P.r P.TT) else 0) ∧
      ∀ q : MA.Qp P.r P.TT, (Φ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) q.1.1 (NF.muZ P.k P.r Bs.μsec q.1.2) =
        ∑ ρ, ((((wR P.k P.TT q.1.2)⁻¹ : ℝ) : ℂ) *
          ((if ρ = ρ' then (1 : MA.SmQ P.r P.TT) else 0 : MA.SmQ P.r P.TT) : MA.Qp P.r P.TT → ℂ) q) • e ρ q.1.2 :=
    fun ρ' => SSTr.exists_tr P Bs hpl hk2 e he _
  choose Φ hΦtr hΦv using hex

  have hval : ∀ ρ' (φ : ℝ), (Φ ρ' : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) c₀
      (NF.muZ P.k P.r Bs.μsec (ζ₀ * Complex.exp ((φ : ℂ) * Complex.I))) = w₀⁻¹ • E ρ' := by
    intro ρ' φ
    have hq : ((c₀, ζ₀ * Complex.exp ((φ : ℂ) * Complex.I)) : MA.E P.r) ∈ MA.Qset P.r P.TT :=
      ⟨hc₀, by rw [normSq_rot]; exact hζ₀⟩
    have h := hΦv ρ' ⟨_, hq⟩
    simp only at h
    rw [h, Finset.sum_eq_single ρ']
    · simp [wR_rot, hw₀def, heE]
    · intro τ _ hτ
      simp [hτ]
    · simp

  have hAE : ∀ ρ' (φ : ℝ), rotA P Bs φ (E ρ') =
      w₀ • (Φ ρ' : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) c₀ (NF.muZ P.k P.r Bs.μsec ζ₀ * zc P.k P.r φ) := by
    intro ρ' φ
    rw [rot_eqv hS P Bs hpl hsec (Φ ρ') c₀ hc₀ ζ₀ hζ₀ φ, hval, rotA_smul, smul_smul, mul_inv_cancel₀ hw₀, one_smul]
  have hfib : ∀ ρ' (ψ : ℝ), rotA P Bs ψ (E ρ') ∈ NF.Fib P.k P.r Bs.z Bs.z' Bs.μsec Bs.π Bs.π' ζ₀ := by
    intro ρ' ψ
    rw [hAE]
    intro p hp
    have h := rot_fib hS P Bs hpl hsec (Φ ρ') c₀ hc₀ ζ₀ hζ₀ ψ p hp
    rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, h]
  have hexp : ∀ Y ∈ NF.Fib P.k P.r Bs.z Bs.z' Bs.μsec Bs.π Bs.π' ζ₀,
      Y = ∑ σ, inner ℂ (B.hsVec (E σ)) (B.hsVec Y) • E σ := by
    intro Y hY
    have h := (he.2 ζ₀ hζ₀).2.2 Y hY
    simpa only [heE] using h
  have horth : ∀ ρ ρ', inner ℂ (B.hsVec (E ρ)) (B.hsVec (E ρ')) = if ρ = ρ' then (1 : ℂ) else 0 := by
    intro ρ ρ'
    have h := (he.2 ζ₀ hζ₀).2.1 ρ ρ'
    simpa only [heE] using h

  set Mf : ℝ → Matrix (M.Ty P) (M.Ty P) ℂ :=
    fun φ => Matrix.of fun ρ ρ' => rotM P Bs.z Bs.z' Bs.π Bs.π' (fun σ => e σ 0) φ ρ ρ' with hMfdef
  have hMf : ∀ φ ρ ρ', Mf φ ρ ρ' = inner ℂ (B.hsVec (E ρ)) (B.hsVec (rotA P Bs φ (E ρ'))) := fun _ _ _ => rfl
  set x₀ : (Fin P.r → ℂ) × Q.Mx P.k P.r := (c₀, NF.muZ P.k P.r Bs.μsec ζ₀) with hx₀def
  have hx₀ : x₀ ∈ Q.DomR P.k P.r Bs.z Bs.z' :=
    Formalism.FourierDecayAlt.P.NFRadRedA.mem_domR hB.2.1 hB.2.2.1 hB.2.2.2.2.2.1 (q := (c₀, ζ₀)) ⟨hc₀, ann_tz P Bs hpl hζ₀⟩
  set Bm : Matrix (M.Ty P) (M.Ty P) ℂ := Matrix.of fun ρ ρ' =>
    w₀ * (Complex.I * inner ℂ (B.hsVec (E ρ)) (B.hsVec (∑ a : Fin (Q.mdim P.k P.r (Fin.last P.r)),
      Q.EH P.k P.r (Q.posL P.k P.r (Fin.last P.r) a) (Q.posL P.k P.r (Fin.last P.r) a)
        ((Φ ρ' : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) x₀.1) x₀.2))) with hBmdef
  have h0 : Mf 0 = 1 := by
    ext ρ ρ'
    rw [hMf, rotA_zero hS P Bs hpl, horth, Matrix.one_apply]
  have h2π : Mf (2 * Real.pi) = 1 := by
    ext ρ ρ'
    rw [hMf, rotA_two_pi hS P Bs hpl, horth, Matrix.one_apply]
  have hmul : ∀ φ ψ, Mf (φ + ψ) = Mf φ * Mf ψ := by
    intro φ ψ
    ext ρ ρ'
    rw [hMf, rotA_add hS P Bs hpl, hexp _ (hfib ρ' ψ), rotA_sum, SSTr.hsVec_sum, inner_sum, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [VLem.hsV_smul, inner_smul_right, hMf, hMf, mul_comm]
  have hder : ∀ ρ ρ', HasDerivAt (fun φ => Mf φ ρ ρ') (Bm ρ ρ') 0 := by
    intro ρ ρ'
    have h := hasDerivAt_pair hC P Bs (Φ ρ') x₀ hx₀ (E ρ) w₀
    have hfun : (fun φ => Mf φ ρ ρ') = fun φ : ℝ => w₀ * inner ℂ (B.hsVec (E ρ))
        (B.hsVec ((Φ ρ' : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) x₀.1 (x₀.2 * zc P.k P.r φ))) := by
      funext φ
      rw [hMf, hAE, VLem.hsV_smul, inner_smul_right]
    rw [hfun]
    exact h
  have hoff : ∀ ρ ρ', ρ ≠ ρ' → Bm ρ ρ' = 0 := by
    intro ρ ρ' hne

    set f : M.Ty P → ℂ := fun τ => if τ = ρ then 1 else 0 with hfdef
    have hkz : (d.κ f).1 (Φ ρ') = 0 := by
      apply SSTr.trR_inj P Bs hpl hk2 e he
      funext τ
      apply Subtype.ext
      funext q
      rw [hk f (Φ ρ'), actA_kap, hΦtr ρ', SSTr.trR_apply P Bs hpl hk2 e he 0]
      simp only [rawR, ZeroMemClass.coe_zero, Pi.zero_apply, hsVec_zero, inner_zero_right, mul_zero]
      by_cases hτ : τ = ρ
      · subst hτ
        simp [hne]
      · simp [f, hτ]
    have hRz : (d.κ f).1 (Rt (Φ ρ')) = 0 := by
      rw [← hRK f (Φ ρ'), hkz, map_zero]
    set q₀ : MA.Qp P.r P.TT := ⟨(c₀, ζ₀), hc₀, hζ₀⟩ with hq₀def
    have h1 := congrArg (fun F : M.Ty P → MA.SmQ P.r P.TT => (F ρ : MA.Qp P.r P.TT → ℂ) q₀) (hk f (Rt (Φ ρ')))
    rw [hRz, actA_kap, SSTr.trR_apply P Bs hpl hk2 e he 0] at h1
    simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, hfdef, if_pos rfl, one_mul] at h1
    rw [SSTr.trR_apply P Bs hpl hk2 e he] at h1
    simp only [rawR, ZeroMemClass.coe_zero, Pi.zero_apply, hsVec_zero, inner_zero_right, mul_zero] at h1
    have hwq : ((wR P.k P.TT ζ₀ : ℝ) : ℂ) ≠ 0 := hw₀
    have hRt0 : inner ℂ (B.hsVec (E ρ)) (B.hsVec ((Rt (Φ ρ') : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) c₀
        (NF.muZ P.k P.r Bs.μsec ζ₀))) = 0 := by
      have h1' := h1.symm
      rw [heE] at h1'
      exact (mul_eq_zero.1 h1').resolve_left hwq
    have hsum := hRt (Φ ρ') x₀ hx₀
    have hS0 : (∑ a : Fin (Q.mdim P.k P.r (Fin.last P.r)),
        Q.EH P.k P.r (Q.posL P.k P.r (Fin.last P.r) a) (Q.posL P.k P.r (Fin.last P.r) a)
          ((Φ ρ' : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) x₀.1) x₀.2) =
        (Rt (Φ ρ') : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) x₀.1 x₀.2 - ((s : ℂ)) • (Φ ρ' : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) x₀.1 x₀.2 := by
      rw [hsum]; abel
    have hv0 : (Φ ρ' : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) x₀.1 x₀.2 = w₀⁻¹ • E ρ' := by
      have h := hval ρ' 0
      simpa using h
    show w₀ * (Complex.I * inner ℂ (B.hsVec (E ρ)) (B.hsVec _)) = 0
    rw [hS0, hv0, sub_eq_add_neg, VLem.hsV_add, inner_add_right, ← neg_smul, smul_smul, VLem.hsV_smul,
      inner_smul_right, horth, if_neg hne, mul_zero, add_zero]
    simp only [hx₀def] at hRt0 ⊢
    rw [hRt0]
    ring
  obtain ⟨n, hn⟩ := hO (M.Ty P) Mf Bm h0 hmul h2π hder hoff
  exact ⟨n, fun φ ρ ρ' => hn φ ρ ρ'⟩
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
