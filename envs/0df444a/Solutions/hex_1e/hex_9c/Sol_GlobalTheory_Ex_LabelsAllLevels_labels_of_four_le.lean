-- Prove2me | solution 1 for GlobalTheory.Ex.LabelsAllLevels.labels_of_four_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T08:18:07.841954+00:00
-- url     : https://prove2.me/submissions/27f3cb26-d92a-47ca-b401-bdc0fb20e71e

import Mathlib
import Definitions.hex_6d.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_RatTors
import Definitions.hex_96.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusTorsionPointsCorrespondValues
import Definitions.hex_0f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomTransport
import Definitions.hex_02.hex_99.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationTorsionMapsCompatibleInLevel
import Definitions.hex_ad.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TwistedLabelsAllLevelsOfFourLe
import Theorems.hex_85.hex_b7.Thm_GlobalTheory_Ex_LabelsAllLevels_qEq_twist
import Theorems.hex_fd.hex_e9.Thm_GlobalTheory_Ex_LabelsAllLevels_exists_image
import Theorems.hex_1d.hex_58.Thm_GlobalTheory_Ex_LabelsAllLevels_qEq_image
import Theorems.hex_f8.hex_ac.Thm_GlobalTheory_Ex_LabelsAllLevels_pow_left
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_d5.hex_a4.Thm_GlobalTheory_AmpleLocal_Sc_pow
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_41.hex_b8.Thm_GlobalTheory_Ex_GtValues_isNsmul_val
import Theorems.hex_2b.hex_64.Thm_GlobalTheory_Ex_Mdl_admissible_base_of_complete_dvr
import Theorems.hex_44.hex_02.Thm_GlobalTheory_Ex_NumD_Hom_Rel_pow
import Theorems.hex_de.hex_32.Thm_GlobalTheory_Ex_Roots_pow
import Theorems.hex_e4.hex_73.Thm_GlobalTheory_Ex_existsUnique_twRel
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_ca.hex_b9.Thm_GlobalTheory_HasQExpansion_pow
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_90.hex_65.Thm_GlobalTheory_LevelCompat_qkToAkU_level
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.GrSum.map_of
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
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.Trait
noncomputable section
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.LabelsAllLevels
namespace GlobalTheory.Ex.LabelsAllLevels
theorem _root_.solution : GlobalTheory.UT.LL → BrGtSt → AllS fun {_} _ _ _ {_} {_} {_} {_} {_} _ {_} {_} _ _ {_} _ {_} _ _ A u r {_} M _ {_} ν' J => M.P.TorsionIso → (∀ k, 4 ≤ k → Labels A u r M ν' J k) → ∀ k, 0 < k → Labels A u r M ν' J k := by
  intro hL hBr E _ _ _ H D l c O _ β O' _ _ _ b a C _ _ _ _ _ _ A u r o M f N' ν' J hR _ hT h4 k hk
  intro x p q' p' z hTw hqy hqg hQ hz
  have hK : 0 < k * 4 := by omega
  obtain ⟨p₁, hp₁, -⟩ := existsUnique_twRel A.be u (r (k * 4)) (hR.pow hK) (A.q (k * 4) x)
  obtain ⟨q₁, hq₁y, hq₁g⟩ := exists_image J p₁
  obtain ⟨-, -, -, -, hQk⟩ := hBr M.W M.P.D.toPre M.P.D.psi_even M.P.D.tau_bimult C N' ν'
  obtain ⟨p₁', hp₁'⟩ := (hQk (k * 4)).2.1 q₁
  have hw : ((o.I.ev (k * 4) x).left ≫ M.φ) ≫ M.P.A.A.hom = (Out.TFK (R := M.W) C).hom := by
    rw [Category.assoc, M.cart.1.w, ← Category.assoc, Over.w]
    simp
  let z₁ : Out.TFK (R := M.W) C ⟶ M.P.A.A := Over.homMk ((o.I.ev (k * 4) x).left ≫ M.φ) hw
  have t₁ : M.P.ToA C (k * 4) p₁' z₁ := h4 (k * 4) (by omega) x p₁ q₁ p₁' z₁ hp₁ hq₁y hq₁g hp₁' rfl
  obtain ⟨p₂, hp₂⟩ := (hQk k).2.1 (lower q₁)
  have hy₂ : p₂.y = p₁'.y := hp₂.1.symm.trans hp₁'.1
  have hn₂ : GtPtF.IsNsmul 4 p₁'.g p₂.g := (GtValues.isNsmul_val ν' 4 hp₁'.2 hp₂.2).2 rfl
  haveI := M.admissible_base_of_complete_dvr.2
  have t₂ : M.P.ToA C k p₂ (z₁ ^ 4) :=
    (GlobalTheory.LevelCompat.qkToAkU_level hL M.W (IsLocalRing.maximalIdeal M.W) M.admissible_base_of_complete_dvr.1 M.P.D M.P.A M.t.G M.t.semi
      M.P.U C k 4 (k * 4) hk (by norm_num) rfl p₂ p₁' z₁).2 hy₂ hn₂ t₁
  obtain ⟨hgA, -, -, -, hQA⟩ := hBr O' a.D₀ a.even a.bimult C A.N A.ν
  obtain ⟨q₀, hq₀y, hq₀n, hq₀e⟩ := A.I.tower k 4 hk (by norm_num) x
  have hqA := A.hq (k * 4) x
  obtain ⟨c₀, hc₀, -⟩ := hgA q₀.g
  have hc : c₀ = (A.q (k * 4) x).1.2 ^ 4 := (GtValues.isNsmul_val A.ν 4 hqA.2 hc₀).1 hq₀n
  have hQP : A.ν.QPt q₀ (lower (A.q (k * 4) x)) := by
    refine ⟨hqA.1.trans hq₀y.symm, ?_⟩
    show A.ν.Pt q₀.g ((A.q (k * 4) x).1.2 ^ 4)
    rw [← hc]
    exact hc₀
  have hE1 : A.N.QEq (lower (A.q (k * 4) x)) (A.q k x) :=
    ((hQA k).2.2 q₀ (A.I.ev k x) _ _ hQP (A.hq k x)).1 hq₀e
  have hE0 := qEq_twist A.be (hR.2 k 4 hk (by norm_num)) (hR.pow hk) hp₁ hTw hE1
  have hE : Out.QkPt.Equiv M.P.D.toPre C p₂ p' :=
    ((hQk k).2.2 p₂ p' _ _ hp₂ hQ).2 (qEq_image J hq₁y hq₁g hqy hqg hE0)
  obtain ⟨F, hF1, -, hF3, -, -, -⟩ := hT C k hk
  have e3 : z = z₁ ^ 4 := by
    apply Over.OverMorphism.ext
    rw [hz, pow_left M.cart (o.I.ev (k * 4) x) z₁ rfl 4, o.I.tower k 4 hk (by norm_num) x]
  exact (hF1 p' z).2 (e3.trans (((hF1 p₂ _).1 t₂).trans ((hF3 p₂ p').2 hE)))
end GlobalTheory.Ex.LabelsAllLevels
