-- Prove2me | solution 1 for GlobalTheory.PowerTangent.prim_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:44:05.602766+00:00
-- url     : https://prove2.me/submissions/785500c2-a4c0-4d16-9852-7916f936d217

import Mathlib
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_af.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LineBundleIsoLinCombSymmBiadditiveSubstitution
import Definitions.hex_84.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SharpRelations
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomLieEquivScalarTmul
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_28.hex_50.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_BiadditiveOfTrivAxes
import Definitions.hex_9a.hex_56.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsKsMatrixStatement
import Definitions.hex_d9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FinrankSymmCommutantKroneckerLeStatement
import Definitions.hex_97.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelAbelianSchemeConstOverDualNumbersStatement
import Definitions.hex_c8.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelPullbackIdCompCancelStatement
import Definitions.hex_18.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaLevelAbelianSchemePullback
import Definitions.hex_12.hex_57.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelFamilyTangentDimensionBound
import Theorems.hex_98.hex_4e.Thm_GlobalTheory_PowerTangent_cls_cube_push
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_59.hex_7e.Thm_GlobalTheory_SharpRel_push_comp
import Theorems.hex_98.hex_12.Thm_GlobalTheory_SharpRel_push_inj
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.PowerTangent
open GlobalTheory.CechPic GlobalTheory.SharpRel
namespace GlobalTheory.PowerTangent
theorem _root_.solution {o : Type} [CommRing o] {g k : ℕ} {J : Type} {b : TBase o k} {w w' : J} {S S' : Scheme.{0}}
    {s : S ⟶ Sp o} {s' : S' ⟶ Sp o} {f : S' ⟶ S} {t : TObj g k J b s} {t' : TObj g k J b s'} (m : TMap t' t f)
    (H : t.Prim w w') : t'.Prim w w' := by
  obtain ⟨φ, h, hL, -, hact⟩ := m
  letI := t.ab.comm
  letI := t'.ab.comm
  refine ⟨push_inj h ?_, ?_, ?_⟩
  · have e : ∀ j, pushHom h _ (t'.act j) = pushHom h _ (𝟙 t'.A) ≫ t.act j := fun j => by
      rw [← push_comp h (hact j), Category.id_comp]
    rw [map_mul, e, e, ← MonObj.comp_mul, H.1, Category.comp_id]
  · let U := lift (pushPt h.1.w (fst t'.A t'.A)) (pushPt h.1.w (snd t'.A t'.A))
    have e₁ : (fst t'.A t'.A).left ≫ φ = U.left ≫ (fst t.A t.A).left :=
      congrArg (fun q => q.left) (lift_fst _ _ : U ≫ _ = _).symm
    have e₂ : (snd t'.A t'.A).left ≫ φ = U.left ≫ (snd t.A t.A).left :=
      congrArg (fun q => q.left) (lift_snd _ _ : U ≫ _ = _).symm
    refine (cls_eq_iff (LB.isLB_linComb t'.isLB _ _) (LB.isLB_linComb t'.isLB _ _)).1
      ((cls_cube_push h t.isLB t'.isLB hL U ?_ e₂).trans ((congrArg _ ((cls_eq_iff _ _).2 H.2.1)).trans
        (cls_cube_push h t.isLB t'.isLB hL U e₁ ?_).symm))
    · rw [Over.comp_left, Over.comp_left, Category.assoc, hact, ← Category.assoc, e₁, Category.assoc]
    · rw [Over.comp_left, Over.comp_left, Category.assoc, hact, ← Category.assoc, e₂, Category.assoc]
  · let U : Over.mk (t'.A.hom ≫ f) ⟶ t.A := Over.homMk φ h.1.w
    refine (cls_eq_iff t'.isLB (LB.isLB_linComb t'.isLB _ _)).1
      (((cls_eq_iff t'.isLB (pull_isLB t.isLB _)).2 hL).trans
        ((congrArg (pull φ) ((cls_eq_iff t.isLB _).2 H.2.2)).trans
        (cls_cube_push h t.isLB t'.isLB hL U ((Category.id_comp _).trans (Category.comp_id _).symm) (hact w)).symm))
end GlobalTheory.PowerTangent
