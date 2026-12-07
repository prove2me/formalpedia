-- Prove2me | solution 2 for GlobalTheory.ZH.EvRoot.ev_eq_root_mul_th
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:55:45.293327+00:00
-- url     : https://prove2.me/submissions/30711287-8fcd-4f6b-b796-90fdd3f8b883

import Mathlib
import Definitions.hex_17.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_RigGen
import Definitions.hex_b1.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionValuesCoordsOperatorPermute
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_c3.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSystemValueEqRootMulThetaConstant
import Theorems.hex_a7.hex_87.Thm_GlobalTheory_ZH_EvRoot_exists_root_stalk_pull
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_d5.hex_a4.Thm_GlobalTheory_AmpleLocal_Sc_pow
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_73.hex_dc.Thm_GlobalTheory_MulSplit_IsG_pow
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_11.hex_75.Thm_GlobalTheory_PairingLevels_Rep_pow
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_ec.hex_e8.Thm_GlobalTheory_ThetaCompare_Reg_inv
import Theorems.hex_d9.hex_f5.Thm_GlobalTheory_ThetaCompare_Reg_pow
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_24.hex_fa.Thm_GlobalTheory_ZH_EvCrd_exists_root_stalk
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_38.hex_4a.Thm_GlobalTheory_ZH_RatModel_val_one
import Theorems.hex_04.hex_2b.Thm_GlobalTheory_abelianSchemeLaws_all
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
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
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val


section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
noncomputable section
namespace GlobalTheory.ZH.EvRoot
open GlobalTheory.ThetaCompare
variable {S : Scheme.{0}}
private theorem real_pt_nsmul {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω} (ρ : S.Real) :
    ∀ (c : ℕ) (b : S.Gam), ρ.pt (c • b) = ρ.pt b ^ c := by
  have h0 : ρ.pt 0 = 1 := by
    have := ρ.pt_add 0 0
    rw [add_zero] at this
    exact (mul_eq_left.mp this.symm)
  intro c b
  induction c with
  | zero => rw [zero_smul, h0, pow_zero]
  | succ c ih => rw [succ_nsmul, ρ.pt_add, ih, pow_succ]
private theorem exists_injective_stalk_hom_gs_eq {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (S : ThetaSys o Ω) :
    ∃ (y : (baseOver (Sp S.R)).left) (φ : S.R →+* (baseOver (Sp S.R)).left.presheaf.stalk y),
      Function.Injective φ ∧ ∀ a : S.R, gs (𝟙 _) y ⊤ (fn a) = φ a := by
  have hI : IsIntegral (baseOver (Sp S.R)).left := by
    first
    | infer_instance
    | (show IsIntegral (Spec (CommRingCat.of S.R)); infer_instance)
  refine ⟨genericPoint _, (((baseOver (Sp S.R)).left.presheaf.germ ⊤ (genericPoint _) trivial).hom).comp
    (Scheme.ΓSpecIso (CommRingCat.of S.R)).inv.hom, ?_, ?_⟩
  · intro a b h
    have h1 := AlgebraicGeometry.germ_injective_of_isIntegral (baseOver (Sp S.R)).left (U := ⊤) (genericPoint _) trivial
    exact (Scheme.ΓSpecIso (CommRingCat.of S.R)).commRingCatIsoToRingEquiv.symm.injective (h1 h)
  · intro a
    unfold gs
    rw [dif_pos (show _ ∈ (⊤ : (baseOver (Sp S.R)).left.Opens) from trivial)]
    rfl
private theorem exists_rootOfUnity_mul_of_pow_eq_pow {K : Type} [Field K] (a b : K) (n : ℕ) (hn : 0 < n) (h : a ^ n = b ^ n) :
    ∃ u : K, u ^ n = 1 ∧ a = u * b := by
  by_cases hb : b = 0
  · subst hb
    rw [zero_pow hn.ne'] at h
    exact ⟨1, one_pow n, by rw [pow_eq_zero_iff hn.ne'] at h; simp [h]⟩
  · refine ⟨a / b, ?_, (div_mul_cancel₀ a hb).symm⟩
    rw [div_pow, h, div_self (pow_ne_zero n hb)]
end GlobalTheory.ZH.EvRoot
end
end

set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.EvRoot
open GlobalTheory.ThetaCompare
variable {S : Scheme.{0}}
namespace GlobalTheory.ZH.EvRoot
theorem _root_.solution : ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] [ArithBase o Ω] (S : ThetaSys o Ω) (ρ : S.Real) (x : S.Gam) (j : S.J), ∃ (y : S.Gam) (u : Ω) (k : ℕ), 0 < k ∧ u ^ k = 1 ∧ S.ev x j = u * S.th y := by
  intro o Ω _ _ _ _ S ρ x j
  have hG : GlobalFnsSt := GlobalTheory.abelianSchemeLaws_all.1.globalFns
  obtain ⟨a, e, ha⟩ := ρ.orbit j
  have hpt : ∀ (c : ℕ) (b : S.Gam), ρ.pt (c • b) = ρ.pt b ^ c := real_pt_nsmul ρ
  have hpt0 : ρ.pt 0 = 1 := by simpa using hpt 0 0
  have hzero : ∀ b : S.Gam, (S.r * S.N) • b = 0 := by
    intro b; funext i; simp [nsmul_eq_mul]
  have hN : Odd S.N := by rw [ρ.N_eq]; exact (ρ.n_odd.pow).pow
  have hx : ρ.pt (S.r • a) ^ S.N = 1 := by
    rw [← hpt, smul_smul, show S.N * S.r = 1 * (S.r * S.N) by ring, mul_smul, hzero, smul_zero, hpt0]
  have hM : ρ.pt (S.r • a) ^ (S.r * S.N) = 1 := by
    rw [← hpt, smul_smul, show S.r * S.N * S.r = S.r * (S.r * S.N) by ring, mul_smul, hzero, smul_zero, hpt0]
  have hev : ∀ (i : S.J) (b : S.Gam), IsValueAt ρ.P.A ρ.P.L (S.N : ℤ) (ρ.s i) (ρ.pt b)
      (powFrame ρ.P.A ρ.P.L (ρ.pt b) (ρ.fr b) S.N) (fn (⟨S.ev b i, S.ev_mem b i⟩ : S.R)) := by
    intro i b; have := ρ.ev_val i; unfold IsEvT at this; exact this b
  obtain ⟨y, φ, hφi, hφ⟩ := exists_injective_stalk_hom_gs_eq S
  obtain ⟨ξ1, hξ1, H1⟩ := GlobalTheory.ZH.EvCrd.exists_root_stalk hG ρ.P (T := baseOver (Sp S.R)) (N := S.N)
    (M := S.r * S.N) hN (rig := ρ.rig) (x := ρ.pt (S.r • a)) (h := ρ.pt x) (w := ρ.pt (S.r • a + x)) hx hM
    (ρ.pt_add _ _) (θ := ρ.U a) (ρ.U_sym a) (ρ.fr_tors x) (ρ.fr_tors (S.r • a + x)) y
  have E1 := H1 S.J ρ.s (ρ.s ρ.i₀) (fun l => fn (algebraMap o S.R (S.ρ a l ρ.i₀)))
    (fun l => fn (⟨S.ev x l, S.ev_mem x l⟩ : S.R)) (fn (⟨S.ev (S.r • a + x) ρ.i₀, S.ev_mem _ _⟩ : S.R))
    (ρ.U_act a ρ.i₀) (fun l => hev l x) (hev ρ.i₀ _)
  obtain ⟨ξ2, hξ2, H2⟩ := exists_root_stalk_pull hG ρ.P (T := baseOver (Sp S.R)) (N := S.N) (M := S.r * S.N)
    (m := ρ.n ^ ρ.k) (rig := ρ.rig) (α := ρ.α) ρ.α_gen ρ.α_norm (h := ρ.pt (S.r • a + x))
    (w := ρ.pt ((ρ.n ^ ρ.k) • (S.r • a + x))) (hpt _ _) (ρ.fr_tors _) (ρ.fr_tors _) (th := ρ.th₁)
    (s := ρ.s ρ.i₀) ρ.s_zero (hev ρ.i₀ _) (ρ.th_val _) y
  simp only [hφ] at E1 H2
  rw [Finset.sum_eq_single j (fun l _ hl => by rw [ha l, if_neg hl]; simp)
    (fun hj => absurd (Finset.mem_univ j) hj)] at E1
  rw [ha j, if_pos rfl] at E1
  set K := (S.r * S.N) ^ 2 with hK
  have hKpos : 0 < K := by
    have := S.r_pos; have := S.N_ge; positivity
  have hu1 := congrArg Units.val hξ1
  rw [Units.val_pow_eq_pow_val, Units.val_one] at hu1
  have hu2 := congrArg Units.val hξ2
  rw [Units.val_pow_eq_pow_val, Units.val_one] at hu2
  have hR : (algebraMap o S.R (S.ζ ^ e) * ⟨S.ev x j, S.ev_mem x j⟩) ^ K =
      (⟨S.th ((ρ.n ^ ρ.k) • (S.r • a + x)), S.th_mem _⟩ : S.R) ^ K := by
    apply hφi
    rw [map_pow, map_mul, E1, H2, map_pow, mul_pow, mul_pow, hu1, hu2, _root_.one_mul, _root_.one_mul]
  have hz : (algebraMap o Ω S.ζ) ^ K = 1 := by rw [hK, ← map_pow, S.prim.pow_eq_one, map_one]
  have hΩ := congrArg (fun z : S.R => (z : Ω)) hR
  simp only [SubmonoidClass.coe_pow, Subalgebra.coe_mul, Subalgebra.coe_algebraMap] at hΩ
  rw [mul_pow, map_pow, ← pow_mul, _root_.mul_comm e, pow_mul, hz, one_pow, _root_.one_mul] at hΩ
  obtain ⟨u, hu, hux⟩ := exists_rootOfUnity_mul_of_pow_eq_pow _ _ K hKpos hΩ
  exact ⟨_, u, K, hKpos, hu, hux⟩
end GlobalTheory.ZH.EvRoot
