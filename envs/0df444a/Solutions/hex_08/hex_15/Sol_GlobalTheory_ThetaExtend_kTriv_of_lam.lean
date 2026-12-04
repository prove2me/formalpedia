-- Prove2me | solution 1 for GlobalTheory.ThetaExtend.kTriv_of_lam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:44:34.433464+00:00
-- url     : https://prove2.me/submissions/80b3b3a7-6155-4ce3-80fe-f5bd2a72cb38

import Mathlib
import Definitions.hex_e3.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsSeparatedOfIsQProjOver
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_30.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbelianSchemeGerms
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSecImageNonzeroLocus
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_18.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaLevelAbelianSchemePullback
import Definitions.hex_3c.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsIffOfIsGrpPullbackComm
import Definitions.hex_7b.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SymplecticTorsionSystemIsGeometricBasis
import Definitions.hex_51.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsWeilIsRoot
import Definitions.hex_1a.hex_84.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsGenOfGenericFibre
import Definitions.hex_4e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LocZeroTranslDiffComp
import Definitions.hex_8a.hex_97.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_AbelianSchemeHomExtendsDedekindOfIsGrpPullbackAl
import Definitions.hex_cf.hex_71.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsUniqueHomExtensionSemiAbelian
import Definitions.hex_5a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelExtensionOverDvr
import Theorems.hex_d6.hex_df.Thm_GlobalTheory_ThetaExtend_locZero_lam
import Theorems.hex_a1.hex_97.Thm_GlobalTheory_CechPic_cls_pull
import Theorems.hex_4c.hex_95.Thm_GlobalTheory_CechPic_pull_lam
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_df.hex_64.Thm_GlobalTheory_TripleProd_locZero_iff
import Theorems.hex_bf.hex_89.Thm_GlobalTheory_TripleProd_pull_eq_zero_of_range
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
open GlobalTheory GlobalTheory.ThetaExtend
open GlobalTheory.CechPic GlobalTheory.TripleProd GlobalTheory.ThetaObjPull
namespace GlobalTheory.ThetaExtend
theorem _root_.solution {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : LB A.left} (hL : L.IsLB) {P : LB (A ⊗ A).left}
    (hP : P.IsLB) (e : cls P hP = lam (cls L hL) (fst A A) (snd A A))
    (h : ∀ (T : Over S) (x : T ⟶ A), (∃ t : (P.pull (lift (snd A T ≫ x) (fst A T)).left).Gen, t.IsGen) → x = 1) :
    Out.KTriv A L := by
  intro R _ t x hx
  have h₁ := (locZero_iff _ (LB.isLB_linComb hL _ _)).1 hx
  have h₂ := locZero_lam hL x h₁
  refine Over.OverMorphism.ext (Scheme.hom_ext_of_forall x.left (1 : Over.mk t ⟶ A).left fun p => ?_)
  obtain ⟨V, hV, H⟩ := h₂ p
  refine ⟨V, hV, ?_⟩
  let T' : Over S := Out.overRes (T := Over.mk t) V
  let i : T' ⟶ Over.mk t := Out.overResι V
  have H' := pull_eq_zero_of_range H (lift (snd A T' ≫ i) (fst A T')).left fun y => by
    have e := congrArg (fun q => q.left y) (lift_fst (snd A T' ≫ i) (fst A T'))
    show (fst (Over.mk t) A).left ((lift (snd A T' ≫ i) (fst A T')).left y) ∈ V
    refine e ▸ ?_
    exact ((snd A T').left y).2
  have := h T' (i ≫ x) ((cls_eq_zero_iff (pull_isLB hP _)).1 (by
    rw [cls_pull hP, e, pull_lam, lift_fst, lift_snd]
    rwa [pull_lam, lift_fst_assoc, lift_snd, Category.assoc] at H'))
  exact congrArg (fun q => q.left) (this.trans (MonObj.comp_one i).symm)
end GlobalTheory.ThetaExtend
