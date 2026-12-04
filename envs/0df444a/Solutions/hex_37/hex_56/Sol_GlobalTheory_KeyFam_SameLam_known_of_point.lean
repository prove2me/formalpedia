-- Prove2me | solution 1 for GlobalTheory.KeyFam.SameLam.known_of_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:45:05.628838+00:00
-- url     : https://prove2.me/submissions/26913800-306f-44b7-9d2d-4e6b7d9b198a

import Mathlib
import Definitions.hex_2f.hex_39.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_GeomIntSelf
import Definitions.hex_b3.hex_b9.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_AtOfNumberField
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_45.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SqOfCalculus
import Definitions.hex_ee.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyPBRing
import Definitions.hex_7e.hex_68.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_StalkOfAppLEEq
import Definitions.hex_da.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LbIsoDescendsToSubfieldContainingFinset
import Definitions.hex_52.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsTwoTorsionTranslateSameLambdaBundleStatement
import Definitions.hex_58.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaFrameValueKnownOfTwoTorsionTranslateStatement
import Definitions.hex_82.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_PotentiallyKnownOfSameLambdaBundle
import Theorems.hex_9f.hex_cf.Thm_GlobalTheory_KeyFam_SameLam_isProd_mul
import Theorems.hex_f6.hex_01.Thm_GlobalTheory_KeyFam_SameLam_IsProd_unique
import Theorems.hex_93.hex_64.Thm_GlobalTheory_KeyFam_SameLam_IsProd_push
import Theorems.hex_0b.hex_5e.Thm_GlobalTheory_KeyFam_SameLam_isProd_transl
import Theorems.hex_c5.hex_1d.Thm_GlobalTheory_KeyFam_SameLam_polPB_of_keyPB
import Theorems.hex_b2.hex_2e.Thm_GlobalTheory_KeyFam_SameLam_known_of_keyPB
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_ae.hex_31.Thm_GlobalTheory_KeyPow_exists_keyPB_ring
import Theorems.hex_65.hex_fb.Thm_GlobalTheory_KeyVia_Via_unique
import Theorems.hex_e9.hex_82.Thm_GlobalTheory_KnownScale_known_of_keyPB
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_1b.hex_c4.Thm_GlobalTheory_SimilUnit_IsVal_pull
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_8b.hex_61.Thm_GlobalTheory_T_thetaFrameValueKnown_of_twoTorsion_translate
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_b5.hex_66.Thm_GlobalTheory_ZM_SiegPull_lbIso_pull_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_77.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_grpPullback_iso
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.KeyPow GlobalTheory.KeyFam GlobalTheory.ZM GlobalTheory.AbLaw
open GlobalTheory GlobalTheory.KeyFam GlobalTheory.KeyFam.SameLam
open GlobalTheory.ZM.SiegPull
namespace GlobalTheory.KeyFam.SameLam
theorem _root_.solution (hL : Out.Laws) (hT : ThetaUnifAV) {K F : Type} [Field K] [Field F] (j : K →+* F) (y : KeyIn K)
    (y' : KeyIn F) (φ w : y'.P.A.left ⟶ y.P.A.left) (hφ : IsGrpPullback y'.P.A y.P.A (spMap j) φ)
    (p : Sp F ⟶ y.P.A.left) (hp : p ≫ y.P.A.hom = spMap j) (h₂ : IsProd y.P.A p p (spMap j ≫ eSec y.P.A))
    (hw : IsProd y.P.A (y'.P.A.hom ≫ p) φ w) (hi : LBIso y'.P.L (y.P.L.pull w)) (hk : Known K y) : Known F y' := by
  obtain ⟨z, hz⟩ := exists_keyPB_ring y j
  obtain ⟨χ, hχ, he⟩ := polPB_of_keyPB hz
  obtain ⟨e, hm, hφe⟩ := grpPullback_iso hφ hχ.1
  let t : 𝟙_ (Over (Sp F)) ⟶ z.P.A :=
    Over.homMk (hχ.1.1.lift p (𝟙 _) (hp.trans (Category.id_comp _).symm)) (hχ.1.1.lift_snd _ _ _)
  have ht : t.left ≫ χ = p := hχ.1.1.lift_fst _ _ _
  refine GlobalTheory.T.thetaFrameValueKnown_of_twoTorsion_translate hL hT F z y' e t hm ?_ ?_ ⟨_, known_of_keyPB hz hk⟩
  · have h1 : (1 : 𝟙_ (Over (Sp F)) ⟶ z.P.A).left = eSec z.P.A := by
      rw [Hom.one_def, toUnit_unit, Category.id_comp]; rfl
    rw [pow_two]
    refine Over.OverMorphism.ext (hχ.1.1.hom_ext ?_ ((Over.w _).trans (Over.w _).symm))
    rw [h1, he]
    exact ((isProd_mul t t).push hχ.1).unique h₂ ht ht
  · have hw' := ((isProd_transl e.hom t).push hχ.1).unique hw (by rw [Category.assoc, ht]) hφe
    have k := lbIso_pull_comp hχ.2.2 (e.hom ≫ ((toUnit z.P.A ≫ t) * 𝟙 z.P.A)).left
    rw [hw'] at k
    exact LBIso.trans y'.P.isLB (pull_isLB y.P.isLB _) (pull_isLB z.P.isLB _) hi k.symm
end GlobalTheory.KeyFam.SameLam
