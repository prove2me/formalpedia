-- Prove2me | solution 1 for GlobalTheory.TorusTangent.dlog_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T06:54:22.434914+00:00
-- url     : https://prove2.me/submissions/2f56afde-538b-440b-84a8-173fc1c0b71d

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_ef.hex_90.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsLocalRingDual
import Theorems.hex_e3.hex_31.Thm_GlobalTheory_TorusTangent_spMap_comp
import Theorems.hex_84.hex_74.Thm_GlobalTheory_TorusTangent_val_cubAtT
import Theorems.hex_51.hex_9c.Thm_GlobalTheory_TorusTangent_exists_hasVal
import Theorems.hex_d5.hex_25.Thm_GlobalTheory_TorusTangent_zeroT_left
import Theorems.hex_c9.hex_59.Thm_GlobalTheory_TorusTangent_dlog_iff
import Theorems.hex_c5.hex_41.Thm_P2M_GlobalTheory_TorusTangent_exists_good__a71222734b1b
import Theorems.hex_f3.hex_28.Thm_GlobalTheory_TorusTangent_dlog_iff_hasVal
import Theorems.hex_aa.hex_98.Thm_GlobalTheory_TorusTangent_hasVal_spMap
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_32.hex_90.Thm_P2M_GlobalTheory_ArcTransport_exists_good__b067f9275064
import Theorems.hex_d1.hex_e3.Thm_P2M_GlobalTheory_DegPull_exists_good__8835be56d0ec
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorusTangent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open scoped LaurentSeries
variable {A : Type} [CommRing A] [IsDomain A] {D : Out.DegPre A}
variable [IsLocalRing (DualNumber A)]
namespace GlobalTheory.TorusTangent
theorem _root_.solution (φ : D.X →+ A) (s : A) {ν ν' : Out.GtPt D (epsR A)} (hb : ν.b = Out.DegPre.zeroT D (epsR A))
    (hd : ∀ x, Dlog ν x (φ x)) (h : GtComb ![s] ![ν] ν') :
    ν'.b = Out.DegPre.zeroT D (epsR A) ∧ ∀ x, Dlog ν' x ((s • φ) x) := by
  obtain ⟨u, p, hu, h₀, ha, rfl⟩ := h
  have hu₀ : Out.GtPt.IsPull (spMap (epsScaleR s)) ν (u 0) := hu 0
  have ha₀ : Out.GtPt.IsAdd (p 0) (u 0) (p (Fin.last 1)) := ha 0
  have ub : (u 0).b = Out.DegPre.zeroT D (epsR A) := Over.OverMorphism.ext (by
    rw [hu₀.1, hb, zeroT_left, ← Category.assoc]
    refine congrArg (· ≫ eSec D.P.A) ((spMap_comp _ _).trans (congrArg spMap ?_))
    ext a <;> simp [epsScaleR, TrivSqZeroExt.algebraMap_eq_inl])
  have pb : (p (Fin.last 1)).b = Out.DegPre.zeroT D (epsR A) := by
    rw [ha₀.1, h₀.1, ub]
    exact _root_.mul_one (1 : epsR A ⟶ D.P.A)
  refine ⟨pb, fun x => ?_⟩
  obtain ⟨c, hc⟩ := exists_hasVal ν hb x
  obtain ⟨J, hJ⟩ := exists_good' (D := D) (cpt (DualNumber A))
  have e₁ := (val_mul hJ _ _ _).symm.trans ((val_corr hJ (ha₀.2 x) (𝟙 _)).trans (val_mul hJ _ _ _))
  have e₂ : val (Out.DegPre.cubAtT D (epsR A) (Out.DegPre.cT D (epsR A) x) (p 0).b (u 0).b) (𝟙 (Sp (DualNumber A)))
      (cpt (DualNumber A)) J = 1 := by
    rw [ub]; exact val_cubAtT hJ _ _
  have e₃ := (val_corr hJ (h₀.2 x) (𝟙 _)).trans (val_one _)
  have e₄ := (congrArg Units.val (val_corr hJ (hu₀.2 x) (𝟙 _))).trans (hasVal_spMap hc (epsScaleR s) hJ)
  have e₅ := (_root_.mul_one _).symm.trans ((congrArg₂ (· * ·) rfl e₂).symm.trans (e₁.trans
    ((congrArg₂ (· * ·) e₃ rfl).trans (_root_.one_mul _))))
  refine (dlog_iff _ pb x hJ ((congrArg Units.val e₅).trans e₄) _).2 ?_
  have := (dlog_iff_hasVal ν hb x hc _).1 (hd x)
  simp [epsScaleR, this, mul_left_comm]
end GlobalTheory.TorusTangent
