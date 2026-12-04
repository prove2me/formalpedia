-- Prove2me | solution 1 for GlobalTheory.GenRatio.exists_ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T04:33:23.512106+00:00
-- url     : https://prove2.me/submissions/07156335-757f-42e8-b928-65ad9c352b32

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsoEqOfMapsAlongSection
import Definitions.hex_0e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowEqOfBaseChange
import Definitions.hex_ca.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_EqZeroOfForallExistsLsumETwoPi
import Definitions.hex_44.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowerSectionOfChartFunctions
import Definitions.hex_b0.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsPChartOfFramedPoint
import Definitions.hex_94.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ModelChartLiftCoordsGeneratorIndep
import Definitions.hex_94.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFramedPointBaseChangeAlgebraMap
import Definitions.hex_59.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SecValuesComplexFibreAbelianScheme
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_02.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HasSumThetaGeneratorChartRatio
import Theorems.hex_99.hex_92.Thm_GlobalTheory_GenRatio_Cut_chg
import Theorems.hex_0e.hex_bc.Thm_GlobalTheory_GenRatio_exists_cut_gen
import Theorems.hex_5b.hex_af.Thm_GlobalTheory_GenRatio_secBC_of_frMap
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_57.hex_9c.Thm_GlobalTheory_ArcTransport_GtRel_unique
import Theorems.hex_5d.hex_df.Thm_GlobalTheory_ArcTransport_IsTransport_unique
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_48.hex_11.Thm_GlobalTheory_ConstFam_IsFETranslate_unique
import Theorems.hex_07.hex_e2.Thm_GlobalTheory_ConstFam_SecThrough_unique
import Theorems.hex_62.hex_b0.Thm_GlobalTheory_Conv_coe_expandConv
import Theorems.hex_8f.hex_6f.Thm_GlobalTheory_Conv_coe_expandConvLaurent
import Theorems.hex_23.hex_c0.Thm_GlobalTheory_Conv_evLoc_algebraMap
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_Conv_expandConv_u
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_25.hex_f3.Thm_GlobalTheory_FramedBaseChange_cancel
import Theorems.hex_aa.hex_f3.Thm_GlobalTheory_FramedBaseChange_spec_comp
import Theorems.hex_75.hex_73.Thm_GlobalTheory_FramedBaseChange_unique
import Theorems.hex_e5.hex_26.Thm_GlobalTheory_Frames_FramedBaseChange_exists_frMap
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_0a.hex_f3.Thm_GlobalTheory_SecGlue_Can_unique
import Theorems.hex_42.hex_00.Thm_GlobalTheory_SqZero_IsAway_cancel
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_2d.hex_5a.Thm_GlobalTheory_ThetaUnit_IsPullTerm_unique
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_da.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_cancel
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.GenRatio
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open GlobalTheory.Reg.ChartInhab GlobalTheory.Reg.LiftUnique
open scoped LaurentSeries
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
variable (Y : Model Xo c β) (V : Y.X.Opens) (s₀ : ∀ j, Γ(Y.t.G.left, Y.t.G.hom ⁻¹ᵁ V ⊓ Y.t.PP.L.U j))
  (w₀ : LB.Iso Y.oF.t.PP.L (Xo.univ.t.PP.L.pull Y.m0.toSABMap.φ)) (w₁ : LB.Iso Y.oF.t.PP.L (Y.t.PP.L.pull Y.m.φ))
variable {Y V s₀ w₀ w₁}
namespace GlobalTheory.GenRatio
theorem _root_.solution (hB : Out.SecBaseChangeSt) (h₀ : RigIso Y.m0.toSABMap w₀) (h₁ : RigIso Y.m w₁)
    (hs : s₀ ∈ secOn Y.t.PP.L (Y.t.G.hom ⁻¹ᵁ V)) {R : Type} [CommRing R] [Algebra c.F R] (j : Sp R ⟶ Xo.XF c)
    (y₀ : FrPt Xo c R) (hj : j ≫ pullback.fst _ _ = y₀.x) (h : R)
    (hh : PrimeSpectrum.basicOpen h ≤ (j ≫ Y.j) ⁻¹ᵁ V) : ∃ (a : R) (n : ℕ),
    ∀ (T : Type) [CommRing T] [Algebra c.F T] (ψ : R →ₐ[c.F] T), IsUnit (ψ h) →
      ⊤ ≤ ((spMap ψ.toRingHom ≫ j) ≫ Y.j) ⁻¹ᵁ V ∧
      ∀ (y₁ y : FrPt Xo c T) G (s b : T), FrMap ψ y₀ y₁ → FrChg G s y₁ y →
        Cut Y V s₀ w₀ w₁ (spMap ψ.toRingHom ≫ j) y.x b y.s → ψ a = ψ h ^ n * (b * s) := by
  have hV : ∀ (T : Type) [CommRing T] (ψ : R →+* T), IsUnit (ψ h) → ⊤ ≤ ((spMap ψ ≫ j) ≫ Y.j) ⁻¹ᵁ V :=
    fun T _ ψ hu q _ => hh (x := spMap ψ q) fun hq => q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hq hu)
  let π : R →ₐ[c.F] Localization.Away h := IsScalarTower.toAlgHom _ _ _
  obtain ⟨y', hy'⟩ := GlobalTheory.Frames.FramedBaseChange.exists_frMap hB E H Dw l Xo c _ _ π y₀
  have hx' : (spMap π.toRingHom ≫ j) ≫ pullback.fst _ _ = y'.x := by rw [Category.assoc, hj, hy'.1]
  obtain ⟨q, hq, -⟩ := exists_cut_gen h₀ h₁ hs hx' (hV _ π.toRingHom (IsLocalization.Away.algebraMap_isUnit h)) y'.gen
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj h q
  refine ⟨a, n, fun T _ _ ψ hu => ⟨hV T ψ.toRingHom hu, fun y₁ y G s b hm hc hb => ?_⟩⟩
  let ψ' : Localization.Away h →ₐ[c.F] T := IsLocalization.liftAlgHom (M := Submonoid.powers h) (f := ψ) (by
    rintro ⟨_, k, rfl⟩
    simpa using hu.pow k)
  have e : ∀ r, ψ' (algebraMap R _ r) = ψ r := fun r => by simp [ψ']
  have e' : ψ'.comp π = ψ := AlgHom.ext e
  have hm' : FrMap ψ' y' y₁ := FramedBaseChange.cancel π ψ' hy' (e' ▸ hm)
  have c₁ := Cut.pull ψ'.toRingHom (a := q) (b := 1) ((_root_.mul_one q).symm ▸ hq) (secBC_of_frMap hm')
  have ez : spMap ψ'.toRingHom ≫ spMap π.toRingHom ≫ j = spMap ψ.toRingHom ≫ j := by
    rw [← Category.assoc, ← FramedBaseChange.spec_comp, ← e']; rfl
  rw [ez] at c₁
  have c₂ := hb.chg hc.1 hc.2.2
  have hx₁ : (spMap ψ.toRingHom ≫ j) ≫ pullback.fst _ _ = y₁.x := by rw [Category.assoc, hj, hm.1]
  have := (exists_cut_gen h₀ h₁ hs hx₁ (hV T ψ.toRingHom hu) y₁.gen).unique c₁ c₂
  rw [← this, ← e a, ← ha, map_mul, map_pow, e, mul_comm]
  rfl
end GlobalTheory.GenRatio
