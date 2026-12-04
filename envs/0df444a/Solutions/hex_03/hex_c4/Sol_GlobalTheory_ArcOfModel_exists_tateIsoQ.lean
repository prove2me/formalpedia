-- Prove2me | solution 1 for GlobalTheory.ArcOfModel.exists_tateIsoQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:55:29.659989+00:00
-- url     : https://prove2.me/submissions/40269bbb-0550-4edc-8fac-cdbd20fa415b

import Mathlib
import Definitions.hex_03.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_AnalyticTorusPointBaseEqHolUnifEx
import Definitions.hex_0f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomTransport
import Definitions.hex_8e.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIntegralDegenerationValues
import Definitions.hex_96.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusTorsionPointsCorrespondValues
import Definitions.hex_1d.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FamiliesValuesCorrespond
import Definitions.hex_8c.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionPairingValuesOfFamiliesValues
import Definitions.hex_1c.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGtExtOfTorsion
import Definitions.hex_b4.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsNumOf
import Definitions.hex_5c.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsArcLiftExtensionLargerClosedField
import Definitions.hex_c7.hex_00.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsArcInTraceArc
import Theorems.hex_23.hex_1d.Thm_GlobalTheory_ArcOfModel_root_congr
import Theorems.hex_55.hex_46.Thm_GlobalTheory_ArcOfModel_root_zpow
import Theorems.hex_59.hex_2e.Thm_GlobalTheory_ArcOfModel_root_pow
import Theorems.hex_6c.hex_0a.Thm_GlobalTheory_ArcOfModel_isPrimitiveRoot_root
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_ArcOfModel_qkAdd_qk
import Theorems.hex_e4.hex_bb.Thm_GlobalTheory_ArcOfModel_qkAct_qk
import Theorems.hex_bc.hex_e9.Thm_GlobalTheory_ArcOfModel_isNsmul_qk
import Theorems.hex_5e.hex_d9.Thm_GlobalTheory_ArcOfModel_evPt_eq
import Theorems.hex_4b.hex_2a.Thm_GlobalTheory_ArcOfModel_exists_EF_eq_one
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_92.hex_fc.Thm_GlobalTheory_AnPairing_tauBimult
import Theorems.hex_62.hex_b0.Thm_GlobalTheory_Conv_coe_expandConv
import Theorems.hex_8f.hex_6f.Thm_GlobalTheory_Conv_coe_expandConvLaurent
import Theorems.hex_23.hex_c0.Thm_GlobalTheory_Conv_evLoc_algebraMap
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_Conv_expandConv_u
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_92.hex_6a.Thm_GlobalTheory_Ex_NumD_Hom_Rel_mul
import Theorems.hex_b2.hex_b2.Thm_GlobalTheory_Forms_coe_levelEquiv
import Theorems.hex_0d.hex_29.Thm_GlobalTheory_GtDict_qk_equiv_iff
import Theorems.hex_65.hex_29.Thm_GlobalTheory_GtDict_qk_surjective
import Theorems.hex_46.hex_b0.Thm_GlobalTheory_GtDict_weilQkIs_qk
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_WeilMul_CommV_mul
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_64.hex_b9.Thm_P2M_GlobalTheory_GtAn__y_apply_0bf7c0e9446a
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_37.hex_10.Thm_ReciprocityTheory_PGsh_Ainf_root_pow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Conv.coe_expandConv
attribute [local simp] GlobalTheory.Conv.coe_expandConvLaurent
attribute [local simp] GlobalTheory.Conv.evLoc_algebraMap
attribute [local simp] GlobalTheory.Conv.expandConv_u
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.Forms.coe_levelEquiv
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] P2M_GlobalTheory_GtAn__y_apply_0bf7c0e9446a



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcOfModel
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open TorusExt ArcExt
open scoped CategoryTheory.Obj
variable [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ]
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {D₀ : DegPre ℂ}
  [Module (𝓞 E) D₀.X] {oa : letI := H.starRing; D₀.OAct (𝓞 E)} (d : letI := H.starRing; GtDict D₀ oa)
namespace GlobalTheory.ArcOfModel
theorem _root_.solution : letI := H.starRing
    ∀ (_ : Nontrivial d.A.X) (f : ℕ → D.La →ₗ[𝓞 E] d.A.La) (ν : ℕ → ℤ),
      (∀ n m : ℕ, 0 < n → 0 < m → ∀ a, ∃ e, f (n * m) a = f n a + n • e) →
      (∀ n : ℕ, 0 < n → ∀ a, (∃ e, f n a = n • e) → ∃ e, a = n • e) →
      (∀ n : ℕ, 0 < n → ∀ a', ∃ a e, a' = f n a + n • e) →
      (∀ n : ℕ, 0 < n → ∀ a a', (n : ℤ) ∣ d.A.EF (f n a) (f n a') - ν n * D.EF a a') →
      ∃ I : TateIsoQ D D₀ oa ℂ, (∀ n, I.ζ n = root n (ν n)) ∧ ∀ n a, I.ev n a = evPt d n (f n a) := by
  let _ := H.starRing
  intro _ f ν tow inj sur mul
  have hB := AnPairing.tauBimult d
  obtain ⟨x, y, hxy⟩ := exists_EF_eq_one d.A
  have cong : ∀ (n : ℕ) (a b e e' : d.A.La), (n : ℤ) ∣ d.A.EF (a + n • e) (b + n • e') - d.A.EF a b := fun n a b e e' =>
    ⟨d.A.EF e b + d.A.EF a e' + n * d.A.EF e e', by
      simp only [map_add, map_nsmul, LinearMap.add_apply, LinearMap.smul_apply, nsmul_eq_mul]; ring⟩
  have unit : ∀ n : ℕ, 0 < n → ∃ a b, (n : ℤ) ∣ 1 - d.A.EF (f n a) (f n b) := fun n hn => by
    obtain ⟨a, e, ha⟩ := sur n hn x
    obtain ⟨b, e', hb⟩ := sur n hn y
    exact ⟨a, b, by rw [← hxy, ha, hb]; exact cong _ _ _ _ _⟩
  refine ⟨{ ζ := fun n => root n (ν n), ζ_prim := fun n hn => ?_, ζ_pow := fun n m hn hm => ?_,
            ev := fun n a => evPt d n (f n a), add := fun n hn a b => ?_, lin := fun n hn x a => ?_,
            ker := fun n hn a b => ?_, onto := fun n hn p => ?_, tower := fun n m hn hm a => ?_,
            isom := fun n hn a b => ?_ }, fun _ => rfl, fun _ _ => rfl⟩
  · obtain ⟨a, b, h⟩ := unit n hn
    exact isPrimitiveRoot_root hn (y := D.EF a b) (by simpa using h.add (mul n hn a b))
  · rw [root_pow hm]
    obtain ⟨a, b, h⟩ := unit _ (Nat.mul_pos hn hm)
    have hd : (n : ℤ) ∣ ((n * m : ℕ) : ℤ) := Int.natCast_dvd_natCast.2 (dvd_mul_right n m)
    have h₁ := hd.trans (h.add (mul _ (Nat.mul_pos hn hm) a b))
    obtain ⟨e, he⟩ := tow n m hn hm a
    obtain ⟨e', he'⟩ := tow n m hn hm b
    have h₃ : (n : ℤ) ∣ d.A.EF (f (n * m) a) (f (n * m) b) - d.A.EF (f n a) (f n b) := by
      rw [he, he']; exact cong _ _ _ _ _
    obtain ⟨x₁, h₁⟩ := h₁
    obtain ⟨x₂, h₂⟩ := ((hd.trans h).add h₃).add (mul n hn a b)
    exact root_congr hn ⟨ν (n * m) * x₂ - ν n * x₁, by linear_combination ν (n * m) * h₂ - ν n * h₁⟩
  all_goals have : NeZero n := ⟨hn.ne'⟩
  · simp only [evPt_eq, map_add]
    exact qkAdd_qk d n _ _
  · simp only [evPt_eq, map_smul]
    exact qkAct_qk d n _ _
  · simp only [evPt_eq, d.qk_equiv_iff]
    refine ⟨fun ⟨e, he⟩ => ?_, fun ⟨e, he⟩ => ⟨-f n e, by simp [he]⟩⟩
    obtain ⟨e', he'⟩ := inj n hn (a - b) ⟨-e, by simp [he]⟩
    exact ⟨e', by rw [← he', add_sub_cancel]⟩
  · obtain ⟨a', rfl⟩ := d.qk_surjective n p
    obtain ⟨a, e, h⟩ := sur n hn a'
    exact ⟨a, by rw [evPt_eq, d.qk_equiv_iff]; exact ⟨e, h⟩⟩
  · have : NeZero m := ⟨hm.ne'⟩
    obtain ⟨e, he⟩ := tow n m hn hm a
    simp only [evPt_eq]
    exact ⟨d.qk n (f (n * m) a), rfl, isNsmul_qk d n m _, (d.qk_equiv_iff _ _ _).2 ⟨-e, by simp [he]⟩⟩
  · simp only [evPt_eq]
    rw [root_zpow, ← root_congr hn (mul n hn a b)]
    exact d.weilQkIs_qk n _ _
end GlobalTheory.ArcOfModel
