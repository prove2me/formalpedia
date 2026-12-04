-- Prove2me | solution 1 for GlobalTheory.LocalIsomAt.exists_unitary_congr_pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:53:56.97055+00:00
-- url     : https://prove2.me/submissions/d7ed898e-10b5-4a1f-a0d2-09cb401af5ed

import Mathlib
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_3b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsScaledIsometry
import Definitions.hex_88.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasseNormTheoremQuadraticExtension
import Definitions.hex_65.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteNotIsUnitOneAddSmul
import Definitions.hex_ec.hex_30.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryGroupWeakApproximationAtPrimes
import Definitions.hex_ba.hex_18.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsCoprimeScaledIsometrySameSignature
import Theorems.hex_91.hex_2f.Thm_GlobalTheory_LocalIsomAt_exists_unitary_congr
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_e2.hex_40.Thm_GlobalTheory_Inertia_negIndex_neg
import Theorems.hex_6a.hex_2f.Thm_GlobalTheory_Inertia_posIndex_neg
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_20.hex_33.Thm_GlobalTheory_UnivPol_pol_A
import Theorems.hex_8a.hex_2f.Thm_GlobalTheory_UnivPol_pol_L
import Theorems.hex_bc.hex_08.Thm_GlobalTheory_UnivPol_pol_g
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.Inertia.negIndex_neg
attribute [local simp] GlobalTheory.Inertia.posIndex_neg
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.UnivPol.pol_A
attribute [local simp] GlobalTheory.UnivPol.pol_L
attribute [local simp] GlobalTheory.UnivPol.pol_g
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped Matrix
open GlobalTheory GlobalTheory.LocalIsomAt
namespace GlobalTheory.LocalIsomAt
theorem _root_.solution {K T : Type} [Field K] [CharZero K] {A : T → Type} [∀ i, CommRing (A i)]
    (φ : ∀ i, K →+* A i) (c : K →+* K) (τ : ∀ i, A i →+* A i) (hτφ : ∀ i x, τ i (φ i x) = φ i (c x))
    (hc : ∀ x, c (c x) = x) (hτ : ∀ i x, τ i (τ i x) = x) {n : ℕ}
    (G : Matrix (Fin n) (Fin n) K) (hG : (G.map c)ᵀ = G) (hdet : G.det ≠ 0) (B : ∀ i, Subring (A i))
    (hB : ∀ i, ∀ z ∈ B i, τ i z ∈ B i) (happ : ∀ z : ∀ i, A i, ∃ x : K, ∀ i, φ i x - z i ∈ B i)
    (hden : ∀ x : K, ∃ d : ℕ, 0 < d ∧ ∀ i, d • φ i x ∈ B i)
    (N : ℕ) (hN : 0 < N) (hJ : ∀ i, ∀ z ∈ B i, ∃ w ∈ B i, (1 + N • z) * w = 1)
    (u P : ∀ i, GL (Fin n) (A i)) (hu : ∀ i, (u i).1ᵀ * G.map (φ i) * (u i).1.map (τ i) = G.map (φ i))
    (lam : K) (hlam : lam * c lam = 1) (hlu : ∀ i, IsUnit (1 + φ i lam • (u i).1)) :
    ∃ γ : Matrix (Fin n) (Fin n) K, γᵀ * G * γ.map c = G ∧
      ∀ i a b, (((P i)⁻¹).1 * (γ.map (φ i) * ((u i)⁻¹).1) * (P i).1) a b ∈ B i := by
  let R : Type := ∀ i, A i
  let ι : K →+* R := Pi.ringHom φ
  let σ : R →+* R := Pi.ringHom fun v => (τ v).comp (Pi.evalRingHom _ v)
  let O : Subring R := ⨅ v, (B v).comap (Pi.evalRingHom _ v)
  have hOm : ∀ z : R, z ∈ O ↔ ∀ v, z v ∈ B v := fun z => Subring.mem_iInf
  let ev : ∀ v, Matrix (Fin n) (Fin n) R →+* Matrix (Fin n) (Fin n) (A v) :=
    fun v => (Pi.evalRingHom _ v).mapMatrix
  have hext : ∀ X Y : Matrix (Fin n) (Fin n) R, (∀ v, ev v X = ev v Y) → X = Y := fun X Y h =>
    Matrix.ext fun i j => funext fun v => congrFun (congrFun (h v) i) j
  let mk : (∀ v, Matrix (Fin n) (Fin n) (A v)) → Matrix (Fin n) (Fin n) R :=
    fun X => Matrix.of fun i j v => X v i j
  have hmk : ∀ X v, ev v (mk X) = X v := fun X v => rfl
  have happ' : ∀ z : R, ∃ x : K, ι x - z ∈ O := fun z => by
    obtain ⟨x, hx⟩ := happ z
    exact ⟨x, (hOm _).2 hx⟩
  have hden' : ∀ z : R, ∃ d : ℕ, 0 < d ∧ d • z ∈ O := fun z => by
    obtain ⟨x, hx⟩ := happ' z
    obtain ⟨k, hk, hs⟩ := hden x
    refine ⟨k, hk, ?_⟩
    rw [← sub_sub_cancel (ι x) z, smul_sub]
    exact sub_mem ((hOm _).2 hs) (nsmul_mem hx k)
  have hb : ∀ M : Matrix (Fin n) (Fin n) R,
      ∃ d : ℕ, 0 < d ∧ d • M ∈ (O.matrix : Subring (Matrix (Fin n) (Fin n) R)) := fun M => by
    choose d hd hdM using fun ab : Fin n × Fin n => hden' (M ab.1 ab.2)
    refine ⟨∏ ab, d ab, Finset.prod_pos fun ab _ => hd ab, fun a b => ?_⟩
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ (a, b))
    rw [hc, mul_comm, mul_smul]
    exact nsmul_mem (hdM (a, b)) c
  choose w hw using fun v => (hlu v).exists_right_inv
  obtain ⟨d1, hd1, h1⟩ := hb (mk fun v => ((P v)⁻¹).1)
  obtain ⟨d2, hd2, h2⟩ := hb (mk fun v => (P v).1)
  obtain ⟨γ, hγ, X, hX, hγX⟩ := exists_unitary_congr ι c σ (fun x => funext fun v => hτφ v x)
    hc (fun x => funext fun v => hτ v _) G hG hdet O (fun z hz => (hOm _).2 fun v => hB v _ ((hOm _).1 hz v))
    happ' hb N hN (fun z hz => by
      choose y hy hy1 using fun v => hJ v (z v) ((hOm _).1 hz v)
      exact ⟨y, (hOm _).2 hy, funext hy1⟩)
    (mk fun v => ((u v)⁻¹).1) (mk fun v => (u v).1)
    (hext _ _ fun v => by rw [map_mul, map_one, hmk, hmk, Units.mul_inv])
    (hext _ _ fun v => by rw [map_mul, map_mul]; exact hu v) lam hlam
    ((Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_right_inverse (B := mk w) (hext _ _ fun v => by
      rw [map_mul, map_add, map_one]; exact hw v)))
    (d1 * d2) (by positivity)
  refine ⟨γ, hγ, fun v => ?_⟩
  have e1 : γ.map (φ v) * ((u v)⁻¹).1 - 1 = (d1 * d2) • ev v X := by
    have := congrArg (ev v) hγX
    rw [map_sub, map_mul, map_one, map_nsmul] at this
    exact this
  have h3 : ∀ i j, (ev v ((d1 • mk fun v => ((P v)⁻¹).1) * X * (d2 • mk fun v => (P v).1) + 1)) i j ∈ B v := fun i j =>
    (hOm _).1 (add_mem (mul_mem (mul_mem h1 hX) h2) (one_mem _) i j) v
  rw [map_add, map_one, map_mul, map_mul, map_nsmul, map_nsmul, hmk, hmk] at h3
  rw [sub_eq_iff_eq_add.1 e1, mul_add, add_mul, mul_one, Units.inv_mul]
  simpa only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm d2 d1] using h3
end GlobalTheory.LocalIsomAt
