-- Prove2me | solution 1 for GlobalTheory.QkNumberField.exists_definedOver
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:29:05.004908+00:00
-- url     : https://prove2.me/submissions/accaa45b-0b64-4e57-883e-a05ce1e7bfb8

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_6d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsPullQk
import Definitions.hex_1c.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGtExtOfTorsion
import Definitions.hex_a3.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PsiEvenTauBimultDescendOfInjective
import Definitions.hex_7b.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPullDegCancelTowerOfFields
import Definitions.hex_a0.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsNumberFieldQkPointsComplexDegeneration
import Theorems.hex_43.hex_d3.Thm_GlobalTheory_QkNumberField_exists_finite_pt
import Theorems.hex_d3.hex_7f.Thm_GlobalTheory_QkNumberField_gtExt_torusPt
import Theorems.hex_75.hex_a9.Thm_GlobalTheory_QkNumberField_definedOver_mono
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_79.hex_f6.Thm_GlobalTheory_ArcPull_IsFibreIso_zero
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_27.hex_94.Thm_GlobalTheory_IsSymplecticBasis_exists_lift
import Theorems.hex_80.hex_53.Thm_GlobalTheory_Retract_isIntegral
import Theorems.hex_91.hex_6c.Thm_GlobalTheory_SmoothDescent_exists_lift
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_16.hex_b8.Thm_GlobalTheory_TorusExt_exists_lift
import Theorems.hex_ee.hex_cd.Thm_GlobalTheory_TorusExt_exists_torusPt_eq
import Theorems.hex_05.hex_ef.Thm_GlobalTheory_TorusExt_gtExt_b
import Theorems.hex_f1.hex_32.Thm_GlobalTheory_TorusExt_neg_b
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.QkNumberField
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ArcPull GlobalTheory.TorusExt GlobalTheory.ArcExt
open GlobalTheory.PsiEvenPull (proj)
open scoped CategoryTheory.Obj
attribute [local instance] gtGroup
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {L : Type} [Field L] [Algebra (FractionRing R) L]
variable [Algebra.IsAlgebraic (FractionRing R) L]
namespace GlobalTheory.QkNumberField
theorem _root_.solution (g : GtPtF D L) :
    ∃ M : IntermediateField (FractionRing R) L, FiniteDimensional (FractionRing R) M ∧ g ∈ definedOver D M := by
  have := D.P.isAb.proper
  obtain ⟨M₀, h₀, x, hx⟩ := exists_finite_pt (K := FractionRing R) (L := L) (algebraMap R (FractionRing R)) D.P.A.hom
    g.b.left ((Over.w g.b).trans (spMap_comp _ _).symm)
  have := epi_spMap M₀.val.toRingHom
  let b : TF (R := R) M₀ ⟶ D.P.A := Over.homMk x ((cancel_epi (spMap M₀.val.toRingHom)).1
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hx).trans ((Over.w g.b).trans
      (Over.w (extMap _ (val_comp M₀))).symm))))
  obtain ⟨g₀, hg₀⟩ := exists_lift b
  obtain ⟨t, ht⟩ := exists_torusPt_eq (g := g + -gtExt D _ (val_comp M₀) g₀) (by
    rw [add_b, neg_b, gtExt_b, hg₀, show extMap _ (val_comp M₀) ≫ b = g.b from Over.OverMorphism.ext hx, mul_inv_cancel])
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ) (M := D.X)
  let S : Set L := (fun χ => (t (Multiplicative.ofAdd χ) : L)) '' s
  have : Finite S := s.finite_toSet.image _
  let M₁ := IntermediateField.adjoin (FractionRing R) S
  have h₁ : FiniteDimensional (FractionRing R) M₁ :=
    IntermediateField.finiteDimensional_adjoin fun y _ => Algebra.IsIntegral.isIntegral y
  have hM : ∀ χ, (t (Multiplicative.ofAdd χ) : L) ∈ M₁ := fun χ => by
    have ha : χ ∈ Submodule.span ℤ (s : Set D.X) := hs ▸ Submodule.mem_top
    induction ha using Submodule.span_induction with
    | mem a ha => exact IntermediateField.subset_adjoin _ _ ⟨a, ha, rfl⟩
    | zero => rw [ofAdd_zero, map_one]; exact one_mem _
    | add a b _ _ ha hb => rw [ofAdd_add, map_mul]; exact mul_mem ha hb
    | smul c a _ ha => rw [ofAdd_zsmul, map_zpow, Units.val_zpow_eq_zpow_val]; exact zpow_mem ha c
  let t₁ : Multiplicative D.X →* M₁ˣ := (((Units.coeHom L).comp t).codRestrict M₁ fun χ => hM χ.toAdd).toHomUnits
  have e : (Units.map M₁.val.toRingHom.toMonoidHom).comp t₁ = t := MonoidHom.ext fun χ => Units.ext rfl
  refine ⟨M₀ ⊔ M₁, inferInstance, ?_⟩
  rw [← neg_add_cancel_right g (gtExt D _ (val_comp M₀) g₀), ht, ← e, ← gtExt_torusPt _ (val_comp M₁)]
  exact add_mem (definedOver_mono le_sup_right ⟨_, rfl⟩) (definedOver_mono le_sup_left ⟨_, rfl⟩)
end GlobalTheory.QkNumberField
