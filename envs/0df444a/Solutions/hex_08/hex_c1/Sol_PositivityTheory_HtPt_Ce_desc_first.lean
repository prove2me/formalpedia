-- Prove2me | solution 1 for PositivityTheory.HtPt.Ce.desc_first
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:55:06.385521+00:00
-- url     : https://prove2.me/submissions/b092e746-39cc-4356-aed4-2890d9398a2d

import Definitions.hex_4d.hex_29.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Comp1PointPowerExpand
import Definitions.hex_05.hex_8a.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatLieBc
import Definitions.hex_5b.hex_32.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModelStatement
import Definitions.hex_cc.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ChartJetTrD
import Definitions.hex_0f.hex_30.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBMapPf
import Definitions.hex_7e.hex_fe.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBIdLB
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_89.hex_97.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CdLocal
import Definitions.hex_10.hex_74.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CdUniv
import Definitions.hex_28.hex_38.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CbFrob
import Definitions.hex_fa.hex_fc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLieLieModel
import Mathlib
import Definitions.hex_8c.hex_dd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_GtPtsVal
import Definitions.hex_e6.hex_39.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_TangentLinearity_FnOfComp
import Definitions.hex_6d.hex_da.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueCharacterOfMul
import Definitions.hex_1f.hex_2e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullUUnitsCompatGeneric
import Definitions.hex_54.hex_9f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_NonzeroLocus
import Definitions.hex_c8.hex_89.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdIso
import Definitions.hex_99.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocal
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_93.hex_16.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_GeneratorPullback_PullAlong
import Definitions.hex_7f.hex_2e.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_IsPullbackWhisker
import Theorems.hex_ff.hex_ba.Thm_PositivityTheory_HtPt_Ce_evA_comp
import Theorems.hex_e1.hex_b9.Thm_PositivityTheory_HtPt_Ce_good_exists
import Theorems.hex_64.hex_b0.Thm_PositivityTheory_HtPt_Ce_desc_gen
import Theorems.hex_5f.hex_f4.Thm_PositivityTheory_HtPt_Ce_cobound
import Theorems.hex_a9.hex_01.Thm_PositivityTheory_HtPt_Ce_actW_fst
import Theorems.hex_7f.hex_40.Thm_PositivityTheory_HtPt_Ce_actW_assoc
import Theorems.hex_29.hex_18.Thm_PositivityTheory_HtPt_Ce_actW_q
import Theorems.hex_05.hex_ce.Thm_PositivityTheory_HtPt_Ce_exists_kp
import Theorems.hex_b6.hex_22.Thm_PositivityTheory_HtPt_Ce_isPullback_whisker
import Theorems.hex_c0.hex_0d.Thm_PositivityTheory_HtPt_Ce_prodPoint_eq
import Theorems.hex_05.hex_4b.Thm_PositivityTheory_HtPt_Ce_evA_spec
import Theorems.hex_49.hex_e6.Thm_PositivityTheory_HtPt_Ce_gm_id_top
import Theorems.hex_19.hex_0f.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermB_exists_ratio
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_1e.hex_97.Thm_GlobalTheory_Cartier_IsRegularFn_mul_right_cancel
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans
import Theorems.hex_1f.hex_0b.Thm_GlobalTheory_CubBox_exists_ratio
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_8a.hex_89.Thm_GlobalTheory_TorusCoord_appTop_eq_of_gm
import Theorems.hex_86.hex_ab.Thm_GlobalTheory_TorusUnit_prodPoint_snd
import Theorems.hex_69.hex_8f.Thm_GlobalTheory_TorusUnit_torusPoint_mul
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_dc.hex_75.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_apply
import Theorems.hex_e2.hex_74.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_symm_zeroOver
import Theorems.hex_4f.hex_1f.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_some
import Theorems.hex_cf.hex_a0.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_toAffineLift
import Theorems.hex_68.hex_1c.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_zero
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_75.hex_29.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_apply
import Theorems.hex_cc.hex_23.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_symm_zeroOver
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_65.hex_7d.Thm_PositivityTheory_HtPt_Cb_scl_apply
import Theorems.hex_29.hex_e8.Thm_PositivityTheory_HtPt_Ce_aug_mk
import Theorems.hex_9a.hex_25.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TWM_exists_ratio
import Theorems.hex_44.hex_74.Thm_ReciprocityTheory_ChartRestriction_G_DVR_exists_normalized
import Theorems.hex_1e.hex_bd.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen_of_isGen
import Theorems.hex_7f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_DVR_scaleGen_isGen
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_0f.hex_90.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_appTop_eq_of_gm
import Theorems.hex_dd.hex_b1.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_ratio
import Theorems.hex_d7.hex_1d.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_comp_top
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_3f.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_PullbackComparison_unit_ext
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1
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
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_some
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_toAffineLift
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_zero
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] PositivityTheory.HtPt.Cb.scl_apply



set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ce
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.TorusUnit Formalism.MainNotions.ModuliIntegralCharts.H1.GermD
namespace PositivityTheory.HtPt.Ce
theorem _root_.solution {k : Type} [Field k] {X : Type} [AddCommGroup X] {G B : Over (Sp k)} [GrpObj G] [GrpObj B]
    {i : splitTorus (Sp k) X ⟶ G} [IsMonHom i] {q : G ⟶ B} [IsMonHom q] [Flat q.left] [Surjective q.left]
    [QuasiCompact q.left] (h : IsPullback i (toUnit _) q η[B]) {P : Scheme.{0}} {M : LB P} (hM : M.IsLB)
    {K : Type} [Fintype K] (ψ : K → ((T1 k ⊗ B).left ⟶ P)) (ε : K → ℤ)
    (s0 : G ⟶ overAt (𝟙 (Sp k)) k)
    (h0 : DVR.fsum (fun a => (lift (s0 ≫ homAt (𝟙 (Sp k)) (jetAug : Jet k Unit 1 →ₐ[k] k)) (𝟙 G)).left ≫
      (T1 k ◁ q).left ≫ ψ a) ε = 0)
    (c₀ : LB.Gen (LB.LinComb M (fun a => (T1 k ◁ q).left ≫ ψ a) ε)) (hc₀ : c₀.IsGen) :
    ∃ c' : LB.Gen (LB.LinComb M ψ ε), c'.IsGen := by
  obtain ⟨z0, hz0⟩ : ∃ z0 : G ⟶ (T1 k) ⊗ G, z0 = lift (s0 ≫ homAt (𝟙 (Sp k)) (jetAug : Jet k Unit 1 →ₐ[k] k)) (𝟙 G) := ⟨_, rfl⟩
  rw [← hz0] at h0
  have hpb := isPullback_whisker (q := q) (T1 k)
  have : Flat ((T1 k) ◁ q).left := MorphismProperty.of_isPullback (P := @Flat) hpb inferInstance
  have : Surjective ((T1 k) ◁ q).left := MorphismProperty.of_isPullback (P := @Surjective) hpb inferInstance
  have : QuasiCompact ((T1 k) ◁ q).left := MorphismProperty.of_isPullback (P := @QuasiCompact) hpb inferInstance
  have hz : z0.left ≫ (snd (T1 k) G).left = 𝟙 _ := by rw [← Over.comp_left, hz0, lift_snd]; rfl
  obtain ⟨c, hc, hn⟩ := DVR.exists_normalized hM _ ε c₀ hc₀ (snd (T1 k) G).left z0.left hz h0
  have hn' : ∀ (Z : Scheme.{0}) (r : Z ⟶ G.left) (z : Z) (J), Good M z J → val c (r ≫ z0.left) z J = 1 := by
    intro Z r z J hJ
    rw [← val_pull hJ, val, hn _ (fun a b e => congrArg (fun u => J (r ≫ u)) e)]
    exact map_one _
  have haq : (actW i (T1 k)).left ≫ ((T1 k) ◁ q).left = (snd _ _ : _ ⟶ (T1 k) ⊗ G).left ≫ ((T1 k) ◁ q).left :=
    congrArg (·.left) (actW_q (T1 k) h)
  obtain ⟨ρ, hρ⟩ := exists_ratio hM (funext fun a => by rw [reassoc_of% haq])
    (LB.pullGen M _ ε c (actW i (T1 k)).left) (LB.pullGen M _ ε c (snd _ _ : _ ⟶ (T1 k) ⊗ G).left)
    (DVR.pullGen_isGen_of_isGen _ _ _ hc _) (DVR.pullGen_isGen_of_isGen _ _ _ hc _)
  have hρ' : ∀ (Z : Scheme.{0}) (p : Z ⟶ (splitTorus (Sp k) X ⊗ ((T1 k) ⊗ G)).left) (z : Z) (J), Good M z J →
      val c (p ≫ (actW i (T1 k)).left) z J = gm p z ⊤ ρ * val c (p ≫ (snd _ _ : _ ⟶ (T1 k) ⊗ G).left) z J := by
    intro Z p z J hJ
    rw [← val_pull hJ, ← val_pull hJ]
    exact hρ Z p z J hJ
  let δ0 : Jet k Unit 1 := Ideal.Quotient.mk _ (MvPolynomial.X ())
  let δ : Γ(((T1 k) ⊗ G).left, ⊤) :=
    (fst (T1 k) G).left.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of (Jet k Unit 1))).inv.hom δ0)
  have hδ0 : δ0 * δ0 = 0 := by
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, ← pow_two]
    exact Ideal.pow_mem_pow (X_mem_orig _) _
  have ha : ∀ (R : CommRingCat.{0}) (φ : torusRing ZU X ⟶ R) (y : Spec R ⟶ ((T1 k) ⊗ G).left),
      (evA (prodPoint φ y ≫ (actW i (T1 k)).left)).hom δ = (evA y).hom δ := by
    intro R φ y
    simp only [δ]
    rw [← evA_comp, ← evA_comp, Category.assoc, ← Over.comp_left, actW_fst, Over.comp_left, ← Category.assoc,
      prodPoint_snd]
  have hfac : ∀ (R : CommRingCat.{0}) (y : Spec R ⟶ ((T1 k) ⊗ G).left), (evA y).hom δ = 0 →
      y = (y ≫ (snd (T1 k) G).left) ≫ z0.left := by
    intro R y hy
    obtain ⟨g, hg⟩ : ∃ g : CommRingCat.of (Jet k Unit 1) ⟶ R, y ≫ (fst (T1 k) G).left = Spec.map g :=
      ⟨Spec.preimage _, (Spec.map_preimage _).symm⟩
    simp only [δ] at hy
    rw [← evA_comp] at hy
    erw [hg, evA_spec] at hy
    apply Over.tensorObj_ext
    · have e1 : z0.left ≫ (fst (T1 k) G).left = G.hom ≫ spMap ((jetAug : Jet k Unit 1 →ₐ[k] k) : Jet k Unit 1 →+* k) := by
        rw [← Over.comp_left, hz0, lift_fst, ← Over.w s0]
        simp [homAt, spMap]
      have e2 : (snd (T1 k) G).left ≫ G.hom = (fst (T1 k) G).left ≫ (T1 k).hom := (Over.w _).trans (Over.w _).symm
      change y ≫ (fst (T1 k) G).left = ((y ≫ (snd (T1 k) G).left) ≫ z0.left) ≫ (fst (T1 k) G).left
      rw [Category.assoc, e1, Category.assoc, reassoc_of% e2, ← Category.assoc, hg]
      change Spec.map g = Spec.map g ≫ (spMap _ ≫ 𝟙 _) ≫ spMap _
      rw [Category.comp_id, ← Spec.map_comp, ← Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext
      apply Ideal.Quotient.ringHom_ext
      apply MvPolynomial.ringHom_ext
      · intro r
        change g.hom (algebraMap k _ r) = g.hom (algebraMap k _ (jetAug (algebraMap k (Jet k Unit 1) r)))
        rw [AlgHom.commutes]
        rfl
      · rintro ⟨⟩
        change g.hom δ0 = g.hom (algebraMap k _ (jetAug δ0))
        rw [hy, aug_mk]
        simp
    · change y ≫ (snd (T1 k) G).left = ((y ≫ (snd (T1 k) G).left) ≫ z0.left) ≫ (snd (T1 k) G).left
      rw [Category.assoc, hz, Category.comp_id]
  have hv : ∀ (R : CommRingCat.{0}) (y : Spec R ⟶ ((T1 k) ⊗ G).left), (evA y).hom δ = 0 → ∀ z J, Good M z J →
      val c y z J = 1 := fun R y hy z J hJ =>
    (congrArg (fun w => val c w z J) (hfac R y hy)).trans (hn' _ _ _ _ hJ)
  obtain ⟨u, hu⟩ := cobound (actW i (T1 k)).left δ (by simp only [δ]; rw [← map_mul, ← map_mul, hδ0, map_zero, map_zero])
    ha ρ.val (fun R φ y hy => by
      have : (prodPoint φ y).appTop.hom ρ.val = (prodPoint φ y).appTop.hom 1 :=
        appTop_eq_of_gm _ _ _ 1 fun z => by
          obtain ⟨J, hJ⟩ := good_exists hM z
          have e := hρ' _ (prodPoint φ y) z J hJ
          rw [prodPoint_snd, hv R _ ((ha R φ y).trans hy) z J hJ, hv R y hy z J hJ, _root_.mul_one] at e
          rw [← e, map_one]
      change (Scheme.ΓSpecIso R).hom.hom ((prodPoint φ y).appTop.hom ρ.val) = 1
      rw [this, map_one, map_one])
    (fun R φ φ' ψ' y hm => by
      have e0 : prodPoint ψ' y ≫ (actW i (T1 k)).left = prodPoint φ (prodPoint φ' y ≫ (actW i (T1 k)).left) ≫ (actW i (T1 k)).left := by
        let v : Over.mk (y ≫ ((T1 k) ⊗ G).hom) ⟶ (T1 k) ⊗ G := Over.homMk y rfl
        have a1 := prodPoint_eq ψ' v
        have a2 := prodPoint_eq φ' v
        have a3 := prodPoint_eq φ (lift (torusPoint φ' (y ≫ ((T1 k) ⊗ G).hom)) v ≫ actW i (T1 k))
        rw [Over.comp_left, ← a2] at a3
        rw [← torusPoint_mul φ φ' ψ' _ hm] at a1
        exact (congrArg (· ≫ (actW i (T1 k)).left) a1).trans ((congrArg (·.left) (actW_assoc i (T1 k) _ _ v)).trans
          (congrArg (· ≫ (actW i (T1 k)).left) a3).symm)
      have : Units.map (prodPoint ψ' y).appTop.hom.toMonoidHom ρ =
          Units.map (prodPoint φ (prodPoint φ' y ≫ (actW i (T1 k)).left)).appTop.hom.toMonoidHom ρ *
            Units.map (prodPoint φ' y).appTop.hom.toMonoidHom ρ := unit_ext fun z _ => by
        obtain ⟨J, hJ⟩ := good_exists hM z
        have e1 := hρ' _ (prodPoint ψ' y) z J hJ
        have e2 := hρ' _ (prodPoint φ (prodPoint φ' y ≫ (actW i (T1 k)).left)) z J hJ
        have e3 := hρ' _ (prodPoint φ' y) z J hJ
        rw [prodPoint_snd] at e1 e2 e3
        rw [e0, e2, e3, ← _root_.mul_assoc] at e1
        rw [map_mul, gm_id_top, gm_id_top, gm_id_top]
        exact (mul_right_cancel e1).symm
      exact (congrArg (fun a => (Scheme.ΓSpecIso R).hom.hom a.val) this).trans (map_mul _ _ _))
  refine desc_gen ((T1 k) ◁ q).left hM ψ ε (DVR.scaleGen u c) (DVR.scaleGen_isGen u c hc) fun Z r r' e z J hJ => ?_
  have hs : ∀ r : Z ⟶ ((T1 k) ⊗ G).left, val (DVR.scaleGen u c) r z J = gm r z ⊤ u * val c r z J := fun r =>
    (map_mul _ _ _).trans (congrArg (· * _) (gm_res r z _ (hJ.mem _ r) _))
  obtain ⟨p, rfl, rfl⟩ := exists_kp (T1 k) h r r' e
  rw [hs, hs, hρ' _ _ _ _ hJ, ← _root_.mul_assoc,
    gm_comp_top p _ z u (Units.map (actW i (T1 k)).left.appTop.hom.toMonoidHom u) rfl,
    gm_comp_top p _ z u (Units.map (actW i (T1 k)).left.appTop.hom.toMonoidHom u * ρ) hu, map_mul]
end PositivityTheory.HtPt.Ce
