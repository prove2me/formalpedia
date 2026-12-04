-- Prove2me | solution 1 for GlobalTheory.CMExistsCompare.embeddedConcl_of_subfieldConcl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:52:44.916393+00:00
-- url     : https://prove2.me/submissions/b9199806-60be-4e3e-81ec-62cf87b01275

import Mathlib
import Definitions.hex_64.hex_0b.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_ExistsPrincipalLattice
import Definitions.hex_fb.hex_8d.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_PhiNeOne
import Definitions.hex_ab.hex_11.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_TensorObjectExistence
import Definitions.hex_8d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPullback
import Definitions.hex_d0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CubeLBPairingIsoIffWeilPairingCompatibleOverRing
import Definitions.hex_3a.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsConjAction
import Definitions.hex_4a.hex_45.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmDatumFormSqrtNegDPurePeriod
import Definitions.hex_7d.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmCurveLieCharacterOfAdjoinGenerator
import Definitions.hex_c0.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_EllPullExistsOAct
import Definitions.hex_ad.hex_15.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmCurveBaseChangeComp
import Definitions.hex_e7.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsTenBaseChange
import Definitions.hex_02.hex_81.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HasTypeBaseChange
import Definitions.hex_91.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniqueExtendRingOfIntegersHom
import Definitions.hex_12.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsGrpPullbackOfCommute
import Definitions.hex_6b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPushEquiv
import Definitions.hex_07.hex_31.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PolPull
import Definitions.hex_f1.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PushEquivSymmLeft
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_24.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_T2SpacePtsOverOfIsSeparated
import Definitions.hex_df.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FiniteDimensionalField
import Definitions.hex_72.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsDerivAt0NotIsDerivAlong
import Definitions.hex_15.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UnitOnInjectiveOfCommRing
import Definitions.hex_67.hex_39.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsHolToFibPtAndCompFibre
import Definitions.hex_65.hex_99.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsWithoutCohomology
import Definitions.hex_cb.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CmExistsOnOfPointCarriesObject
import Theorems.hex_ad.hex_db.Thm_P2M_GlobalTheory_CMExistsCompare_spMap_comp__38d196b4ea39
import Theorems.hex_85.hex_1e.Thm_GlobalTheory_CMExistsCompare_sab_comp
import Theorems.hex_3b.hex_50.Thm_GlobalTheory_CMExistsCompare_sab_cancel
import Theorems.hex_e3.hex_59.Thm_GlobalTheory_CMExistsCompare_pt_ext
import Theorems.hex_5b.hex_11.Thm_GlobalTheory_CMExistsCompare_isExpAt_iff
import Theorems.hex_70.hex_dd.Thm_GlobalTheory_CMExistsCompare_exists_lift
import Theorems.hex_d6.hex_65.Thm_GlobalTheory_CMExistsCompare_exists_push
import Theorems.hex_c2.hex_0a.Thm_GlobalTheory_CM_ExSt_existsUnique_point
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_27.hex_94.Thm_GlobalTheory_IsSymplecticBasis_exists_lift
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_e4.hex_9b.Thm_GlobalTheory_LevelCover_sab_cancel
import Theorems.hex_13.hex_2c.Thm_GlobalTheory_LevelCover_sab_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_48.hex_00.Thm_GlobalTheory_ObjPull_objPull_of_pol
import Theorems.hex_91.hex_6c.Thm_GlobalTheory_SmoothDescent_exists_lift
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_84.hex_37.Thm_GlobalTheory_pol_pull
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_f1.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TWO_exists_lift
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM GlobalTheory.IndefiniteRowSideFullHecke.TensorObjectExistence
noncomputable section
open GlobalTheory GlobalTheory.CMExistsCompare
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {D : Datum H} {l : Level H} (Xo : Moduli D l) {D' : Datum H} {g : ℕ} {ty : Fin g → (E →+* ℂ)}
  {Pe : D'.La →+ (Fin g → ℂ)} {hP : IsPeriod D' ty Pe}
variable {Xo} {Z : CMLat hP D.p D.q} {x : Sp ℂ ⟶ Xo.X} {e : (Fin g → ℂ) → (Over.mk x ⟶ Xo.univ.t.G)}
  {K' : Type} [Field K'] [NumberField K'] {κ : KA l →+* K'} {σ' : K' →+* ℂ} {k : IntermediateField ℚ ℂ}
namespace GlobalTheory.CMExistsCompare
theorem _root_.solution (hκ : σ'.comp κ = algebraMap (KA l) ℂ) (hk : ∀ a, σ' a ∈ k)
    (he : IsExpAt Xo.univ.t x D' ty Pe e) (h : SubfieldConcl Xo Z x e k) : EmbeddedConcl Xo Z x e κ σ' := by
  obtain ⟨K₁, _, hKA, ρ, X, y, t₀, m, m', gA, tyA, PA, eA, F, hle, hρ, hhh, hy, hx, hA, hF, hφ⟩ := h
  let j : K' →+* K₁ := σ'.codRestrict K₁.toSubfield fun a => hle (hk a)
  have hj : (algebraMap K₁ ℂ).comp j = σ' := RingHom.ext fun _ => rfl
  have hjκ : (IntermediateField.inclusion hKA).toRingHom = j.comp κ :=
    RingHom.ext fun b => Subtype.ext (RingHom.congr_fun hκ b).symm
  rw [hjκ] at hy
  obtain ⟨o, ⟨mU⟩⟩ := ObjPull.objPull_of_pol pol_pull E H D l _ _ (baseKA l) (baseKA l) (RingHom.id _) _ _ Xo.s
    (spMap (j.comp κ)) y rfl rfl (by rw [hy, spMap_comp', RingHom.comp_id]) Xo.univ
  obtain ⟨n, hn⟩ := sab_cancel m mU.toSABMap (Category.id_comp y)
  obtain ⟨mB, hmB⟩ := sab_comp m' n (Category.id_comp _)
  obtain ⟨e₀, he₀⟩ := exists_lift mU.toSABMap hx e
  have hpt := spMap_comp' (algebraMap (𝓞 K₁) K₁) (algebraMap K₁ ℂ)
  obtain ⟨eB, heB⟩ := exists_push mB hpt e₀
  refine ⟨K₁, inferInstance, inferInstance, j, algebraMap K₁ ℂ, ρ, X, y, o, mU, mB, eB, hj, ?_, hy, hx,
    fun z => ⟨e₀ z, (he₀ z).symm, (heB z).symm⟩,
    (isExpAt_iff mB hpt heB).1 ((isExpAt_iff mU.toSABMap hx he₀).2 he), hhh, gA, tyA, PA, eA, hA,
    fun s => ⟨F s, hF s, fun z => ?_⟩⟩
  · exact Subtype.ext (hρ.trans (RingHom.congr_fun hκ (baseKA l).ρ).symm)
  · obtain ⟨w, ⟨hw₁, hw₂⟩, -⟩ := ExSt.existsUnique_point (algebraMap K₁ ℂ) m' (eA _ z ≫ X.φ s)
    have : w = (e₀ (F s z)).left ≫ n.φ := by
      refine pt_ext m ?_ ?_
      · rw [hφ s z w hw₁ hw₂, he₀, hn, Category.assoc]
      · rw [hw₁, Category.assoc, n.cart.1.w, Category.comp_id]
        exact (Over.w (e₀ (F s z))).symm
    apply Over.OverMorphism.ext
    rw [← hw₂, this, heB, hmB, Category.assoc]
end GlobalTheory.CMExistsCompare
