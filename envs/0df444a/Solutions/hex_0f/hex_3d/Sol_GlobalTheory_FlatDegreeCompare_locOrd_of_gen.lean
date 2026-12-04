-- Prove2me | solution 1 for GlobalTheory.FlatDegreeCompare.locOrd_of_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:10:50.222509+00:00
-- url     : https://prove2.me/submissions/17b18668-d427-4be2-9b65-c0c4ad40a699

import Mathlib
import Definitions.hex_67.hex_b6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EigenvectorLieDegree
import Definitions.hex_49.hex_37.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_AdelicDegreeTameRamification
import Definitions.hex_d5.hex_07.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsLieBasisIffIsUnitDet
import Definitions.hex_09.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LieCombBaseChange
import Definitions.hex_ad.hex_15.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmCurveBaseChangeComp
import Definitions.hex_a0.hex_36.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniqueDifferentialMonHomLieBasis
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomLieEquivScalarTmul
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_4c.hex_d2.Def_Development_AbelianVarietyTheory_Counterexamples_AbelianLawCounterexamples_HomExtendsOverDVRHolds
import Definitions.hex_3b.hex_b9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasisBaseChange
import Definitions.hex_b5.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SABBaseChangeSt
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_e2.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralRowSpaceBasisExistsStatement
import Definitions.hex_60.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralBasisChangeDeterminantStatement
import Definitions.hex_51.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VecMulMapEqZero
import Theorems.hex_2e.hex_bf.Thm_GlobalTheory_FlatDegreeCompare_Indep_of_basis
import Theorems.hex_ab.hex_1f.Thm_GlobalTheory_FlatDegreeCompare_comb_comb
import Theorems.hex_83.hex_ff.Thm_GlobalTheory_FlatDegreeCompare_exists_frame
import Theorems.hex_dc.hex_06.Thm_GlobalTheory_FlatDegreeCompare_valuation_valRing
import Theorems.hex_88.hex_a4.Thm_GlobalTheory_FlatDegreeCompare_mem_latticeCoords
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_a3.hex_e2.Thm_GlobalTheory_CM_Ell_HasPeriod_unique
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_00.hex_d6.Thm_GlobalTheory_HasQExpansion_unique
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_21.hex_93.Thm_GlobalTheory_LieComb_lieComb_algebra
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_7f.hex_54.Thm_GlobalTheory_UU_TorusCompat_unique
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_7f.hex_a6.Thm_GlobalTheory_laurentEval_single
import Theorems.hex_a1.hex_75.Thm_GlobalTheory_lieComb_baseChange
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_73.hex_57.Thm_GlobalTheory_torusCoord_apply
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_58.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_of_iso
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
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.laurentEval_single
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.torusCoord_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.CM Matrix
open GlobalTheory GlobalTheory.FlatDegreeCompare
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {k : Type} [Field k] [NumberField k]
  {t : SAB H (Sp k)} {m : ℕ} {x : Fin m → (epsR k ⟶ t.G)} {𝔭 : HeightOneSpectrum (𝓞 k)}
namespace GlobalTheory.FlatDegreeCompare
theorem _root_.solution (hx : Indep x) {a : k} (h : AdelicDegreeTameRamification.IsLocalGen t x 𝔭 a) :
    EigenvectorLieDegree.IsLocOrd t.G x 𝔭 (WithZero.log (𝔭.valuation k a) : ℤ) := by
  obtain ⟨G, _, φ, M, hG, hφ, hL, rfl, hM⟩ := h
  have := hG.comm
  have hu : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).2 hM.isUnit
  have hrow : ∀ i, ∃ w, IsLieComb (M i) x w ∧ Integral (algebraMap (AdelicDegreeTameRamification.valRing k 𝔭) k) φ w := fun i =>
    (mem_latticeCoords _).1 ((hL _).2 ⟨Pi.single i 1, by
      ext j; simp [Matrix.vecMul, dotProduct, Pi.single_apply, apply_ite Subtype.val]⟩)
  choose u' h₁ u h₂ h₃ using hrow
  obtain ⟨n, e, e', P, he, he', h, hP⟩ := exists_frame hG hφ hx.1
  have hid : spMap (RingHom.id k) = 𝟙 (Sp k) := Spec.map_id _
  have : IsMonHom (Iso.refl t.G).hom := inferInstanceAs (IsMonHom (𝟙 t.G))
  refine ⟨AdelicDegreeTameRamification.valRing k 𝔭, k, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, RingHom.id k, 1, G, inferInstance, t.G, inferInstance, φ, 𝟙 _, x, u, u', M⁻¹,
    WithZero.log (𝔭.valuation k M.det), one_pos, fun z => by rw [valuation_valRing, pow_one]; rfl, hG, hφ,
    (isGrpPullback_of_iso (Iso.refl t.G)).congr hid.symm rfl, fun i => ?_, fun i => ⟨h₂ i, h₃ i, _, h₁ i⟩,
    fun w w' hw hw' ⟨c, hc⟩ => ?_, fun i => ?_, ?_, by simp⟩
  · have : Chart.dualMapR (RingHom.id k) = RingHom.id _ := by
      refine RingHom.ext fun a => ?_
      ext <;> simp [Chart.dualMapR]
    unfold IsVecOver
    rw [this, Category.comp_id]
    exact ((congrArg (· ≫ _) (Spec.map_id _)).trans (Category.id_comp _)).symm
  · have key : ∀ b : Fin m → AdelicDegreeTameRamification.valRing k 𝔭, IsLieComb b u w →
        c = (fun i => (b i : k)) ᵥ* M := fun b hb =>
      hx.2 _ _ w' hc ((comb_comb hx.1 h₁ _ _).1 ((lieComb_baseChange _ _ _ G t.G φ hφ m u w b u' w' h₃ hb).1 hw'))
    obtain ⟨b, hb⟩ := (hL c).1 ((mem_latticeCoords c).2 ⟨w', hc, w, hw, hw'⟩)
    refine ⟨b, ?_, fun b' hb' => ?_⟩
    · obtain ⟨a₁, a₂, -⟩ := LieComb.lieComb_algebra _ G m u h₂
      obtain ⟨w₀, hw₀⟩ := (a₁ b).exists
      have o : IsVecOver (algebraMap (AdelicDegreeTameRamification.valRing k 𝔭) k) φ w₀ w' :=
        (lieComb_baseChange _ _ _ G t.G φ hφ m u w₀ b u' w' h₃ hw₀).2 ((comb_comb hx.1 h₁ _ _).2 (hb ▸ hc))
      obtain ⟨p, hp, -⟩ := he.2 w hw
      obtain ⟨q, hq, -⟩ := he.2 w₀ (a₂ _ _ hw₀)
      have := (Indep.of_basis he').2 _ _ w' ((lieComb_baseChange _ _ _ G t.G φ hφ n e w p e' w' h hp).1 hw')
        ((lieComb_baseChange _ _ _ G t.G φ hφ n e w₀ q e' w' h hq).1 o)
      obtain rfl : p = q := funext fun j => Subtype.ext (congrFun this j)
      rwa [((LieComb.lieComb_algebra _ G n e he.1).1 p).unique hp hq]
    · have := Matrix.vecMul_injective_of_isUnit hu ((key b' hb').symm.trans hb)
      exact funext fun j => Subtype.ext (congrFun this j)
  · rw [comb_comb hx.1 h₁]
    have : M⁻¹ i ᵥ* M = Pi.single i 1 := by
      have := congrFun (Matrix.nonsing_inv_mul M hM.isUnit) i
      exact this.trans (by ext j; simp [Matrix.one_apply, Pi.single_apply, eq_comm])
    rw [this]
    exact (LieComb.lieComb_algebra _ _ m x hx.1).2.2.2.1 i
  · rw [valuation_valRing, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', map_inv₀, WithZero.exp_neg,
      WithZero.exp_log (by simpa using hM)]
end GlobalTheory.FlatDegreeCompare
