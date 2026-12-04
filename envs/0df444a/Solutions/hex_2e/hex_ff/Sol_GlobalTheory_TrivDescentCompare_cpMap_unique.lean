-- Prove2me | solution 1 for GlobalTheory.TrivDescentCompare.cpMap_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T11:51:16.711651+00:00
-- url     : https://prove2.me/submissions/3ebef6ee-0848-4a88-9465-3bc09f04c67d

import Mathlib
import Definitions.hex_c1.hex_cc.Def_Development_AbelianVarietyTheory_Statements_LocalTrivialization_ConnectedSpaceTorus
import Definitions.hex_5b.hex_1e.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_WeightBundle
import Definitions.hex_6d.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_NotExistsEvenTwistSymOne
import Definitions.hex_98.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SmoothProjOfFree
import Definitions.hex_e9.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsCPMapCompCancel
import Definitions.hex_09.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EvSurjective
import Definitions.hex_34.hex_28.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_BiTrivTransport
import Definitions.hex_79.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThickenedPointToTorusExtensionGenerator
import Definitions.hex_05.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_InvariantFunctionsDescend
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_6b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_GeometricallyConnectedOfIsPullbackOfSurjective
import Definitions.hex_30.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ESecCompOfIsGrpPullback
import Definitions.hex_9f.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUnitOfIsWtZero
import Definitions.hex_33.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsValueEq
import Definitions.hex_23.hex_80.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsMemCommonChart
import Definitions.hex_35.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LiftConnectedOfTrivialUnique
import Theorems.hex_2e.hex_da.Thm_GlobalTheory_TrivDescentCompare_exists_iso_ratio
import Theorems.hex_d9.hex_7d.Thm_GlobalTheory_TrivDescentCompare_iso_ext
import Theorems.hex_6a.hex_d2.Thm_GlobalTheory_TrivDescentCompare_cube_vals
import Theorems.hex_8a.hex_35.Thm_GlobalTheory_TrivDescentCompare_isEvenCubic_iff
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_93.hex_1b.Thm_GlobalTheory_coe_unitsAddMonoidAlgebraEquiv
import Theorems.hex_7b.hex_50.Thm_GlobalTheory_mem_coactionWeightSpace
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_7b.hex_27.Thm_GlobalTheory_trivialCoaction_apply
import Theorems.hex_bc.hex_c4.Thm_GlobalTheory_tupleCoface_last
import Theorems.hex_9d.hex_a0.Thm_GlobalTheory_tupleCoface_zero
import Theorems.hex_43.hex_26.Thm_GlobalTheory_tupleContraction_apply
import Theorems.hex_8d.hex_f4.Thm_P2M_GlobalTheory_hochschildD__trivialCoaction_d0af9f793cf0
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.coe_unitsAddMonoidAlgebraEquiv
attribute [local simp] GlobalTheory.mem_coactionWeightSpace
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.trivialCoaction_apply
attribute [local simp] GlobalTheory.tupleCoface_last
attribute [local simp] GlobalTheory.tupleCoface_zero
attribute [local simp] GlobalTheory.tupleContraction_apply
attribute [local simp] P2M_GlobalTheory_hochschildD__trivialCoaction_d0af9f793cf0



set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UU GlobalTheory.IndefiniteRowSideFullHecke.CubicalBundleRestrictions
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.TrivDescentCompare
variable {S S' S'' : Scheme.{0}} {G : Over S} {G' : Over S'} {G'' : Over S''} [GrpObj G] [IsCommMonObj G] [GrpObj G']
  [IsCommMonObj G'] [GrpObj G''] [IsCommMonObj G''] {X : Type} [AddCommGroup X]
namespace GlobalTheory.TrivDescentCompare
theorem _root_.solution (cu : ∀ u, IsEvenCubic G' u → u = 1) {P' : CP G'} {P : CP G} {f : S' ⟶ S} {F : G'.left ⟶ G.left}
    {hw : F ≫ G.hom = G'.hom ≫ f} {w₁ w₂ : LB.Iso P'.L.L (P.L.L.pull F)} (h₁ : IsCPMap P' P f F hw w₁)
    (h₂ : IsCPMap P' P f F hw w₂) : w₁ = w₂ := by
  obtain ⟨u, hu⟩ := exists_iso_ratio P.L.isLB P'.L.isLB h₁.gen h₂.gen
  have e : u = 1 := cu u (isEvenCubic_iff.2 fun T z => by
    obtain ⟨J', hJ'⟩ := exists_good_pt P'.L.isLB z
    obtain ⟨J, hJ⟩ := exists_good_pt P.L.isLB z
    obtain ⟨A, C, hA, hC, a₂, a₃⟩ := cube_vals h₁ hJ hJ'
    obtain ⟨B, C', hB, hC', b₂, b₃⟩ := cube_vals h₂ hJ hJ'
    have k : ∀ x, A x = gm x.left z ⊤ u * B x := fun x => by
      rw [hA, hB]; exact hu _ x.left z _ _ (hJ (x.left ≫ F)) (hJ' x.left)
    have c : ∀ x y v, C x y v = C' x y v := fun x y v => (hC x y v).trans (hC' x y v).symm
    have a₁ := (h₁.vals T z J' J hJ' hJ A hA).1
    have c₁ : gm (1 : T ⟶ G').left z ⊤ u = 1 := by
      rw [k] at a₁
      exact mul_eq_right.1 (mul_right_cancel (a₁.symm.trans (h₂.vals T z J' J hJ' hJ B hB).1))
    simp only [k, c, c₁, _root_.one_mul] at a₂ a₃
    refine ⟨fun x => ?_, fun x y v => ?_⟩
    · have a := congrArg Additive.ofMul (a₂ x)
      have b := congrArg Additive.ofMul (b₂ x)
      apply Additive.ofMul.injective
      simp only [ofMul_mul] at a b ⊢
      linear_combination (norm := abel) b - a
    · have a := congrArg Additive.ofMul (a₃ x y v)
      have b := congrArg Additive.ofMul (b₃ x y v)
      apply Additive.ofMul.injective
      simp only [ofMul_mul] at a b ⊢
      linear_combination (norm := abel) b - a)
  refine iso_ext P.L.isLB P'.L.isLB h₁.gen h₂.gen (𝟙 _) fun z J J' hJ hJ' => ?_
  rw [isoV, hu _ _ z _ _ (hJ (𝟙 _ ≫ F)) (hJ' _), e, map_one, _root_.one_mul, isoV]
end GlobalTheory.TrivDescentCompare
