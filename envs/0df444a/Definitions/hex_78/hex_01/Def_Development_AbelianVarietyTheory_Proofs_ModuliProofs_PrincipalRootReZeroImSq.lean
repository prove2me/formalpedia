-- Prove2me | Definitions.hex_78.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PrincipalRootReZeroImSq
-- name    : Development_AbelianVarietyTheory_Proofs_ModuliProofs_PrincipalRootReZeroImSq
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T16:39:29.445019+00:00
-- url     : https://prove2.me/theorems/78017746-871b-59d5-b2b5-43e96071b650
-- title:
--   Principal Root Re Zero Im Sq
-- statement:
--   Definitions and structural lemmas for Principal Root Re Zero Im Sq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/PrincipalRootReZeroImSq.lean

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_31.hex_f5.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_EllipticFibrePrincipalData
import Definitions.hex_4a.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsKroneckerCharIff
import Definitions.hex_56.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsEtaMeanOfIsKroneckerChar
import Definitions.hex_3a.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsConjAction
import Definitions.hex_9a.hex_24.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniformisationOfPoint
import Definitions.hex_24.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_T2SpacePtsOverOfIsSeparated
import Definitions.hex_72.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsDerivAt0NotIsDerivAlong
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_cc.hex_96.Thm_GlobalTheory_CM_CMLat_exists_smul_eq_smul
import Theorems.hex_8b.hex_e2.Thm_GlobalTheory_CM_EllConj_barK_wK_add
import Theorems.hex_c6.hex_c7.Thm_GlobalTheory_CM_EllConj_isLieComb_one_sub
import Theorems.hex_98.hex_8e.Thm_GlobalTheory_CM_EllConj_lbIso_of_adj
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_aa.hex_27.Thm_GlobalTheory_Descent_linearIndependent_iff
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_50.hex_2a.Thm_GlobalTheory_Forms_IsBalanced_smul_smul
import Theorems.hex_b2.hex_b2.Thm_GlobalTheory_Forms_coe_levelEquiv
import Theorems.hex_c6.hex_6e.Thm_GlobalTheory_GeomPointSections_PullRel_add
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_63.hex_ca.Thm_GlobalTheory_HasUnitLeadingExpansion_one
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_9e.hex_7e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EllipticFibrePrincipalData_im_mul_form_pos
import Theorems.hex_0e.hex_f5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodMapPresentation_IsPeriodMap_map_smul
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_bb.hex_cb.Thm_GlobalTheory_LiftsToDetOne_one
import Theorems.hex_be.hex_29.Thm_GlobalTheory_PairingLevels_Rep_one
import Theorems.hex_fe.hex_07.Thm_GlobalTheory_PeriodCompare_isTypeFn_of_isPeriod
import Theorems.hex_13.hex_ab.Thm_GlobalTheory_PeriodVol_reImCoord_inl
import Theorems.hex_5c.hex_ba.Thm_GlobalTheory_PeriodVol_reImCoord_inr
import Theorems.hex_45.hex_6f.Thm_GlobalTheory_PeriodVol_reImCoord_symm_im
import Theorems.hex_65.hex_28.Thm_GlobalTheory_PeriodVol_reImCoord_symm_re
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_bb.hex_76.Thm_GlobalTheory_PrincipalDatum_principal_root_re_zero_im_sq
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_08.hex_8b.Thm_GlobalTheory_PureType_period_rt_smul
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_7f.hex_a6.Thm_GlobalTheory_laurentEval_single
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_73.hex_57.Thm_GlobalTheory_torusCoord_apply
import Theorems.hex_12.hex_37.Thm_P2M_GlobalTheory_CM_CMLat_finrank_D__1be1924849fb
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_c0.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linComb_isLB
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
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_32.hex_e8.Thm_ReciprocityTheory_ChartRestriction_G_Semi_TorusInj_eq_zero_of_sum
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
attribute [local simp] GlobalTheory.Forms.coe_levelEquiv
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_inl
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_inr
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_symm_im
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_symm_re
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.laurentEval_single
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply
attribute [local simp] GlobalTheory.torusCoord_apply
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj ComplexConjugate
noncomputable section
namespace GlobalTheory.CM.FamCompare
open GlobalTheory.IndefiniteRowSideFullHecke
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
section Curve
variable {R R' : Type} [CommRing R] [CommRing R'] {ω : R} {ω' : R'}
variable {M : Type} [Field M] [NumberField M] {w : 𝓞 M}
end Curve
section Family
variable {R : Type} [CommRing R] {ω : R}
def conjEll (C : Ell H R ω) : Ell H R (1 - ω) where
  P := C.P
  dim := C.dim
  act := Serre.comapAct C.act (EllConj.barK H)
  v := C.v
  basis := C.basis
  eig := EllConj.isLieComb_one_sub C.v (C.basis.1 0) ω (C.act.act (wK H)) _
    (by rw [Serre.comapAct_act, ← C.act.add, EllConj.barK_wK_add, C.act.one]) C.eig
  adj x y h := C.adj _ _ (congrArg H.bar h)
  prim := LBIso.trans C.P.isLB (DVR.linComb_isLB _ C.P.isLB _ _) (DVR.linComb_isLB _ C.P.isLB _ _) C.prim
    (EllConj.lbIso_of_adj C.P.isLB (C.adj (EllConj.barK H (wK H)) (wK H) (HostModel.bar_bar H _).symm))
variable {C : Ell H R ω} {T : PAT H (Sp R)} {D : Datum H} {L : Submodule (𝓞 E) D.La} {φ : L → (C.P.A ⟶ T.t.G)}
  {ε : ℤˣ} {h : D.La → D.La → OK H}
end Family
section Degree
variable {K : Type} [Field K] [NumberField K]
end Degree
section Lattice
variable {D : Datum H} {g : ℕ} {ty : Fin g → (E →+* ℂ)} {Pe : D.La →+ (Fin g → ℂ)} {hP : IsPeriod D ty Pe} {p q : ℕ}
theorem principal_root_re_zero_im_sq (H : Host E) : H.rt0.re = 0 ∧ H.rt0.im ≠ 0 := by
  have hd : (0 : ℝ) < H.d := Nat.cast_pos.2 H.d_prime.pos
  have h₁ := congrArg Complex.re H.sqrt_neg_disc_sq
  have h₂ := congrArg Complex.im H.sqrt_neg_disc_sq
  simp [pow_two] at h₁ h₂
  have him : H.rt0.im ≠ 0 := fun h => by
    rw [h] at h₁
    nlinarith [mul_self_nonneg H.rt0.re]
  exact ⟨mul_right_cancel₀ him (by linarith), him⟩
theorem bar_rt (H : Host E) : H.bar H.rt = -H.rt := by
  have h : H.rt = 2 * H.w0 - 1 := by rw [H.two_weight_eq_one_add_root]; ring
  rw [h, map_sub, map_mul, map_one, HostModel.cmHost_bar_halfIntegerGenerator, map_ofNat]
  ring
theorem orth_of_pure (hP : IsPeriod D ty Pe) {x y : D.La} (hx : x ∈ PureType.lat hP H.rt0)
    (hy : y ∈ PureType.lat hP (-H.rt0)) : D.EF x y = 0 := by
  obtain ⟨Hm, -, -, hE⟩ := hP.2.2.2.2
  have hd : (0 : ℝ) < H.d := Nat.cast_pos.2 H.d_prime.pos
  have h₁ := hE (H.rt • x) (H.rt • y)
  rw [D.adj, smul_smul, bar_rt, neg_mul, ← sq, H.rt_sq, neg_neg, Nat.cast_smul_eq_nsmul, map_nsmul,
    PureType.period_rt_smul hP hx, PureType.period_rt_smul hP hy] at h₁
  have h₂ : hermForm Hm (H.rt0 • Pe x) (-H.rt0 • Pe y) = (-(H.d : ℝ) : ℝ) * hermForm Hm (Pe x) (Pe y) := by
    have e : star (-H.rt0) = H.rt0 := Complex.ext (by simp [(principal_root_re_zero_im_sq H).1]) (by simp)
    simp only [hermForm, star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, e]
    rw [← _root_.mul_assoc, ← sq, H.sqrt_neg_disc_sq]
    simp
  rw [h₂, Complex.im_ofReal_mul, hE, nsmul_eq_mul] at h₁
  push_cast at h₁
  exact_mod_cast (mul_eq_zero.1 (show (H.d : ℝ) * D.EF x y = 0 by linarith)).resolve_left hd.ne'
theorem eq_zero_of_sum (Z : CMLat hP p q) (hpq : p + q = D.p + D.q) (x : ∀ j : Fin p ⊕ Fin q, (Z.D₁ j.isLeft).La)
    (hx : ∑ j, Z.f j (x j) = 0) : x = 0 := by
  classical
  have := D.fin
  have hnt : ∀ b, Nontrivial (Z.D₁ b).La := fun b =>
    Module.nontrivial_of_finrank_pos (R := 𝓞 E) (by rw [Z.finrank_D₁]; exact one_pos)
  choose a ha using fun b => exists_ne (0 : (Z.D₁ b).La)
  have key : ∀ y : ∀ j : Fin p ⊕ Fin q, (Z.D₁ j.isLeft).La,
      ∃ (r : 𝓞 E) (s : Fin p ⊕ Fin q → 𝓞 E), r ≠ 0 ∧ ∀ j, r • y j = s j • a _ := fun y => by
    choose r s hr e using fun j : Fin p ⊕ Fin q => CMLat.exists_smul_eq_smul (Z.finrank_D₁ _) (ha j.isLeft) (y j)
    refine ⟨∏ j, r j, fun j => (∏ i ∈ Finset.univ.erase j, r i) * s j, Finset.prod_ne_zero_iff.2 fun j _ => hr j,
      fun j => ?_⟩
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), mul_smul, mul_smul, e]
  let N := Submodule.span (𝓞 E) (Set.range fun j : Fin p ⊕ Fin q => Z.f j (a _))
  have htor : Module.IsTorsion (𝓞 E) (D.La ⧸ N) := fun y => by
    obtain ⟨y, rfl⟩ := N.mkQ_surjective y
    obtain ⟨n, hn, hs⟩ := Z.span
    obtain ⟨z, hz⟩ := hs y
    obtain ⟨r, s, hr, e⟩ := key z
    refine ⟨⟨r * n, mem_nonZeroDivisors_of_ne_zero (mul_ne_zero hr (by exact_mod_cast hn.ne'))⟩, ?_⟩
    rw [Submonoid.mk_smul, ← map_smul, mul_smul, Nat.cast_smul_eq_nsmul, hz, Finset.smul_sum]
    refine (Submodule.Quotient.mk_eq_zero N).2 (N.sum_mem fun j _ => ?_)
    rw [← map_smul, e, map_smul]
    exact N.smul_mem _ (Submodule.subset_span ⟨j, rfl⟩)
  have h₁ := Submodule.finrank_quotient_add_finrank N
  rw [Module.finrank_eq_zero_iff_isTorsion.2 htor, D.rank, zero_add] at h₁
  have hli : LinearIndependent (𝓞 E) fun j : Fin p ⊕ Fin q => Z.f j (a _) :=
    linearIndependent_iff_card_eq_finrank_span.2 (by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hpq]; exact h₁.symm)
  obtain ⟨r, s, hr, e⟩ := key x
  have h₂ := Fintype.linearIndependent_iff.1 hli s (by
    simp only [← map_smul, ← e]
    simp only [map_smul, ← Finset.smul_sum, hx, smul_zero])
  funext j
  have := (Z.D₁ j.isLeft).proj
  exact (smul_eq_zero.1 ((e j).trans (by rw [h₂, zero_smul]))).resolve_left hr
def blockP (Z : CMLat hP p q) (j : Fin p) : (Z.D₁ true).La →ₗ[𝓞 E] D.La := Z.f (.inl j)
def blockM (Z : CMLat hP p q) (j : Fin q) : (Z.D₁ false).La →ₗ[𝓞 E] D.La := Z.f (.inr j)
theorem isLatData_of_cmLat (Z : CMLat hP p q) (hs : D.p = p ∧ D.q = q) {Λ : ℝ}
    (hb : ∀ j (τ : E →+* ℂ), √‖τ (Z.hh j : E)‖ ≤ Λ) :
    EllipticFibrePrincipalData.IsLatData (Z.D₁ true) (Z.D₁ false) D (blockP Z) (blockM Z)
      (fun j => Z.hh (.inl j)) (fun j => Z.hh (.inr j)) Λ := by
  have key : ∀ (x : Fin p → (Z.D₁ true).La) (y : Fin q → (Z.D₁ false).La),
      ∑ j, blockP Z j (x j) + ∑ j, blockM Z j (y j) = 0 → x = 0 ∧ y = 0 := fun x y h => by
    have := eq_zero_of_sum Z (by omega) (fun j => Sum.rec x y j) (by rw [Fintype.sum_sum_type]; exact h)
    exact ⟨funext fun j => congrFun this (.inl j), funext fun j => congrFun this (.inr j)⟩
  refine ⟨Z.sigP, Z.sigM, hs, fun x y (h : _ + _ = _ + _) => ?_, fun z => ?_,
    fun i j x y => orth_of_pure hP (Z.pure (.inl i) x) (Z.pure (.inr j) y), fun x hx => ?_, fun y hy => ?_,
    fun j => Z.form (.inl j), fun j => Z.form (.inr j), fun j => hb _, fun j => hb _⟩
  · have := key (x.1 - y.1) (x.2 - y.2) (by
      simp only [Pi.sub_apply, map_sub, Finset.sum_sub_distrib]
      rw [sub_add_sub_comm, h, sub_self])
    exact Prod.ext (sub_eq_zero.1 this.1) (sub_eq_zero.1 this.2)
  · obtain ⟨n, hn, h⟩ := Z.span
    obtain ⟨x, hx⟩ := h z
    exact ⟨n, hn, fun j => x (.inl j), fun j => x (.inr j), hx.trans (Fintype.sum_sum_type _)⟩
  · exact EllipticFibrePrincipalData.im_mul_form_pos hP H.sqrt_neg_disc_sq (Submodule.sum_mem _ fun j _ => Z.pure (.inl j) _)
      fun h => hx (key x 0 (by simpa using h)).1
  · have := EllipticFibrePrincipalData.im_mul_form_pos hP (ρ := -H.rt0) (by rw [neg_sq, H.sqrt_neg_disc_sq])
      (Submodule.sum_mem _ fun j (_ : j ∈ Finset.univ) => Z.pure (.inr j) (y j))
      fun h => hy (key 0 y (by simp only [Pi.zero_apply, map_zero, Finset.sum_const_zero, zero_add]; exact h)).2
    rw [Complex.neg_im, neg_mul] at this
    exact neg_pos.1 this
theorem isPointOf_of_cmLat (Z : CMLat hP p q) :
    EllipticFibrePrincipalData.IsPointOf (blockP Z) (blockM Z) ty Pe :=
  ⟨PeriodCompare.isTypeFn_of_isPeriod hP, hP, fun j => Z.pure (.inl j), fun j => Z.pure (.inr j)⟩
def cmLatOf (hP : IsPeriod D ty Pe) {D₁ D₂ : Datum H} {lp : Fin p → (D₁.La →ₗ[𝓞 E] D.La)}
    {lm : Fin q → (D₂.La →ₗ[𝓞 E] D.La)} {hp : Fin p → 𝓞 E} {hm : Fin q → 𝓞 E} {Λ : ℝ}
    (h : EllipticFibrePrincipalData.IsLatData D₁ D₂ D lp lm hp hm Λ) (k : EllipticFibrePrincipalData.IsPointOf lp lm ty Pe) : CMLat hP p q where
  D₁ b := Bool.rec D₂ D₁ b
  sigP := h.sig₁
  sigM := h.sig₂
  f j := Sum.rec lp lm j
  pure j := Sum.rec k.2.2.1 k.2.2.2 j
  hh j := Sum.rec hp hm j
  form j := Sum.rec h.LocFacts₂ h.formM j
  span := by
    have := D.fin
    refine (Compare.span_iff (O := 𝓞 E) (N := fun j : Fin p ⊕ Fin q => (Bool.rec D₂ D₁ j.isLeft : Datum H).La)
      fun j => Sum.rec lp lm j).2 fun z => ?_
    obtain ⟨n, hn, x, y, e⟩ := h.span z
    exact ⟨n, hn, e ▸ add_mem (Submodule.sum_mem _ fun j _ => Submodule.mem_iSup_of_mem (.inl j) ⟨x j, rfl⟩)
      (Submodule.sum_mem _ fun j _ => Submodule.mem_iSup_of_mem (.inr j) ⟨y j, rfl⟩)⟩
theorem cmLat_ext {Z Z' : CMLat hP p q} (h₁ : Z.D₁ = Z'.D₁) (h₂ : HEq Z.f Z'.f) (h₃ : Z.hh = Z'.hh) : Z = Z' := by
  cases Z
  cases Z'
  cases h₁
  cases h₂
  cases h₃
  rfl
theorem cmLatOf_blocks (Z : CMLat hP p q) {Λ : ℝ} (h : EllipticFibrePrincipalData.IsLatData (Z.D₁ true) (Z.D₁ false) D (blockP Z) (blockM Z)
    (fun j => Z.hh (.inl j)) (fun j => Z.hh (.inr j)) Λ) (k : EllipticFibrePrincipalData.IsPointOf (blockP Z) (blockM Z) ty Pe) :
    cmLatOf hP h k = Z := by
  refine cmLat_ext (funext fun b => by cases b <;> rfl) ?_ (funext fun j => by cases j <;> rfl)
  refine Function.hfunext rfl fun j j' e => ?_
  cases e
  cases j <;> rfl
abbrev Blocks (D : Datum H) (p q : ℕ) : Type 1 :=
  Σ D₁ D₂ : Datum H, (Fin p → (D₁.La →ₗ[𝓞 E] D.La)) × (Fin q → (D₂.La →ₗ[𝓞 E] D.La)) × (Fin p → 𝓞 E) × (Fin q → 𝓞 E)
def latEquiv (hP : IsPeriod D ty Pe) (p q : ℕ) (Λ : ℝ) :
    {Z : CMLat hP p q // (D.p = p ∧ D.q = q) ∧ ∀ j (τ : E →+* ℂ), √‖τ (Z.hh j : E)‖ ≤ Λ} ≃
      {X : Blocks D p q // EllipticFibrePrincipalData.IsLatData X.1 X.2.1 D X.2.2.1 X.2.2.2.1 X.2.2.2.2.1 X.2.2.2.2.2 Λ ∧
        EllipticFibrePrincipalData.IsPointOf X.2.2.1 X.2.2.2.1 ty Pe} where
  toFun Z := ⟨⟨Z.1.D₁ true, Z.1.D₁ false, blockP Z.1, blockM Z.1, fun j => Z.1.hh (.inl j),
    fun j => Z.1.hh (.inr j)⟩, isLatData_of_cmLat Z.1 Z.2.1 Z.2.2, isPointOf_of_cmLat Z.1⟩
  invFun X := ⟨cmLatOf hP X.2.1 X.2.2, X.2.1.sig, fun j => Sum.rec X.2.1.boundP X.2.1.boundM j⟩
  left_inv Z := Subtype.ext (cmLatOf_blocks Z.1 (isLatData_of_cmLat Z.1 Z.2.1 Z.2.2) (isPointOf_of_cmLat Z.1))
  right_inv := by
    rintro ⟨⟨A, B, a, b, c, d⟩, _⟩
    exact Subtype.ext rfl
end Lattice
section Point
open scoped TensorProduct
variable {D₁ D₂ D : Datum H} {p q : ℕ} {lp : Fin p → (D₁.La →ₗ[𝓞 E] D.La)} {lm : Fin q → (D₂.La →ₗ[𝓞 E] D.La)}
  {hp : Fin p → 𝓞 E} {hm : Fin q → 𝓞 E} {Λ : ℝ}
def blocks {g : ℕ} {ty : Fin g → (E →+* ℂ)} {Pe : D.La →+ (Fin g → ℂ)} {hP : IsPeriod D ty Pe} (Z : CMLat hP p q) :
    Blocks D p q :=
  ⟨Z.D₁ true, Z.D₁ false, blockP Z, blockM Z, fun j => Z.hh (.inl j), fun j => Z.hh (.inr j)⟩
end Point
end GlobalTheory.CM.FamCompare
end


