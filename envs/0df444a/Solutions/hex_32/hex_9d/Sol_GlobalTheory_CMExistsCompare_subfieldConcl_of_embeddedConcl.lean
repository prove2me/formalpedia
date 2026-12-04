-- Prove2me | solution 1 for GlobalTheory.CMExistsCompare.subfieldConcl_of_embeddedConcl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:03:02.31887+00:00
-- url     : https://prove2.me/submissions/393e7be7-31ac-4c36-a227-25e695a88d25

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
import Theorems.hex_62.hex_95.Thm_GlobalTheory_CMExistsCompare_spMap_int
import Theorems.hex_72.hex_ee.Thm_GlobalTheory_CMExistsCompare_exists_cmObj_extend
import Theorems.hex_a5.hex_6c.Thm_GlobalTheory_CMExistsCompare_exists_image
import Theorems.hex_ab.hex_fc.Thm_GlobalTheory_CM_PAT_exists_pullback
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_27.hex_94.Thm_GlobalTheory_IsSymplecticBasis_exists_lift
import Theorems.hex_92.hex_eb.Thm_GlobalTheory_LevCover_ClopenCond_congr
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_92.hex_5d.Thm_GlobalTheory_LevCover_exists_image
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_e4.hex_9b.Thm_GlobalTheory_LevelCover_sab_cancel
import Theorems.hex_13.hex_2c.Thm_GlobalTheory_LevelCover_sab_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_91.hex_6c.Thm_GlobalTheory_SmoothDescent_exists_lift
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_f1.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TWO_exists_lift
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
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
theorem _root_.solution (hκ : σ'.comp κ = algebraMap (KA l) ℂ) (hk : ∀ z ∈ k, z ∈ Set.range σ')
    (h : EmbeddedConcl Xo Z x e κ σ') : SubfieldConcl Xo Z x e k := by
  obtain ⟨K₁, _, _, j, σ₁, ρ, X, y, o, mU, mB, eB, hj, hρ, hy, hx, hw, -, hhh, gA, tyA, PA, eA, hA, hF⟩ := h
  choose F hF hφ using hF
  obtain ⟨K₂, _, i, hi, hK₂⟩ := exists_image σ₁
  have hle : ∀ a, σ' a ∈ K₂ := fun a => (hK₂ _).2 ⟨j a, by rw [← hj]; rfl⟩
  have hKA : KA l ≤ K₂ := fun z hz => by
    have := hle (κ ⟨z, hz⟩)
    rwa [← RingHom.comp_apply, hκ] at this
  obtain ⟨X', a, mb, hh', hφ'⟩ := exists_cmObj_extend X i (algebraMap K₂ ℂ) hi
  obtain ⟨T₀, m', -⟩ := PAT.exists_pullback E H _ _ (spMap (algebraMap (𝓞 K₂) K₂)) X'.B
  obtain ⟨n₁, hn₁⟩ := sab_comp mb m' rfl
  obtain ⟨n, hn⟩ := sab_cancel (g := spMap i) mB n₁ (by rw [spMap_comp', spMap_comp']; rfl)
  obtain ⟨m, hm⟩ := sab_comp mU.toSABMap n rfl
  have hpt := spMap_int i hi
  choose eA' heA' using fun b => exists_lift (a b) hpt (eA b)
  have hσ : spMap (algebraMap K₂ ℂ) ≫ spMap i = spMap σ₁ := by rw [spMap_comp', hi]
  refine ⟨K₂, inferInstance, hKA, _, X', spMap i ≫ y, T₀.t, m, m', gA, tyA, PA, eA', F, fun z hz => ?_, ?_,
    hh'.trans hhh, ?_, ?_, fun b => ⟨(hA b).1, (isExpAt_iff (a b) hpt (heA' b)).2 (hA b).2⟩, hF, fun s z w hw₁ hw₂ => ?_⟩
  · obtain ⟨b, rfl⟩ := hk z hz
    exact hle b
  · show (algebraMap K₂ ℂ).comp i (ρ : K₁) = _
    rw [hi, hρ, ← RingHom.comp_apply, hj, ← RingHom.comp_apply, hκ]
    rfl
  · rw [Category.assoc, hy, spMap_comp']
    congr 1
    ext b
    show (algebraMap K₂ ℂ).comp i (j (κ b)) = _
    rw [hi, ← RingHom.comp_apply, hj, ← RingHom.comp_apply, hκ]
    rfl
  · rw [← Category.assoc, hσ, hx]
  · obtain ⟨v, hv₁, hv₂⟩ := hw (F s z)
    have : w ≫ n.φ = v.left := by
      refine pt_ext mB ?_ ?_
      · rw [Category.assoc, ← hn, hn₁, ← Category.assoc, hw₂, hv₂, ← hφ, Over.comp_left, Over.comp_left,
          Category.assoc, hφ', heA', Category.assoc]
      · rw [Category.assoc, n.cart.1.w, ← Category.assoc, hw₁, hσ]
        exact (Over.w v).symm
    rw [hm, ← Category.assoc, this, hv₁]
end GlobalTheory.CMExistsCompare
