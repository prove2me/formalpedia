-- Prove2me | solution 1 for GlobalTheory.UniformizationSetting.nonempty_symTriv_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T13:16:46.168681+00:00
-- url     : https://prove2.me/submissions/d3ca7f5f-5a05-4f43-8af0-fe0b1fcb5688

import Mathlib
import Definitions.hex_f5.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_IsCPPullback
import Definitions.hex_1a.hex_a0.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_AlgebraLevelSetting
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_02.hex_42.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EvenCubicUnitEqOne
import Definitions.hex_57.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_NonemptyMumfordTorusQuotientTower
import Definitions.hex_cb.hex_69.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsSemiAbelianAndTqOfIsGt
import Definitions.hex_f6.hex_57.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_MumfordTowerRepWtMulAdd
import Definitions.hex_35.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LiftConnectedOfTrivialUnique
import Definitions.hex_bb.hex_48.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsSemiAbelianOfLevel
import Theorems.hex_09.hex_55.Thm_GlobalTheory_UniformizationSetting_triv_comp
import Theorems.hex_73.hex_e4.Thm_GlobalTheory_UniformizationSetting_triv_vals
import Theorems.hex_93.hex_56.Thm_GlobalTheory_CubTransport_exists_pmaps
import Theorems.hex_b8.hex_4b.Thm_GlobalTheory_CubeLift_Reduces_even
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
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
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_8d.hex_85.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_up
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UU
open GlobalTheory.IndefiniteRowSideFullHecke.AlgebraLevelSetting (SymTriv Level Step FormalTorus Lv pr torus_w)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.UniformizationSetting
variable {S S' : Scheme.{0}} {G : Over S} {G' H : Over S'} [GrpObj G] [IsCommMonObj G] [GrpObj G'] [IsCommMonObj G']
  [GrpObj H] {P : CP G} {P' : CP G'} {f : S' ⟶ S} {F : G'.left ⟶ G.left} {hw : F ≫ G.hom = G'.hom ≫ f}
  {w : LB.Iso P'.L.L (P.L.L.pull F)} {i : H ⟶ G'}
namespace GlobalTheory.UniformizationSetting
theorem _root_.solution [IsMonHom i] (h : IsCPMap P' P f F hw w) (hj : (i.left ≫ F) ≫ G.hom = H.hom ≫ f) :
    Nonempty (SymTriv P (i.left ≫ F) hj) ↔ ∃ σ : CubTriv P'.c i, σ.Even := by
  have hp := (isGen_iff w).1 h.gen
  constructor
  · rintro ⟨s⟩
    obtain ⟨a, ha, Ha⟩ := CubTransport.exists_pmaps hp P.L.isLB P'.L.isLB _ (triv_comp h i) s.s s.gen
    refine ⟨⟨a, ha, fun T x y u z J' hJ' => ?_⟩, fun T x z J' hJ' => ?_⟩
    all_goals
      obtain ⟨J, hJ⟩ := exists_good_pt P.L.isLB z
      obtain ⟨W, v, a₂, a₃⟩ := triv_vals h hj Ha hJ hJ'
    · have b := s.cub T x y u z J hJ
      simp only [v, MonObj.mul_comp] at b
      apply Additive.ofMul.injective
      have a' := congrArg Additive.ofMul (a₃ x y u)
      have b' := congrArg Additive.ofMul b
      simp only [ofMul_mul, ofMul_inv] at a' b' ⊢
      linear_combination (norm := abel) a' + b'
    · have b := s.even T x z J hJ
      rw [v, v, GrpObj.inv_comp] at b
      show val a _ z J' = _ * val a _ z J'
      apply Additive.ofMul.injective
      have a' := congrArg Additive.ofMul (a₂ x)
      have b' := congrArg Additive.ofMul b
      simp only [ofMul_mul, ofMul_inv] at a' b' ⊢
      linear_combination (norm := abel) a' + b'
  · rintro ⟨σ, hσ⟩
    have up : ∀ φ : Fin 2 → (H.left ⟶ G.left), (∀ k, ![i.left, (1 : H ⟶ G').left] k ≫ F = 𝟙 _ ≫ φ k) →
        ∃ t : LB.Gen (LB.LinComb P.L.L φ ![1, -1]), t.IsGen ∧ PMaps w _ φ _ σ.s t (𝟙 _) := fun φ hc => by
      obtain rfl : φ = fun k => ![i.left, (1 : H ⟶ G').left] k ≫ F :=
        funext fun k => ((hc k).trans (Category.id_comp _)).symm
      obtain ⟨t, ht, e⟩ := exists_up hp P.L.isLB P'.L.isLB σ.s σ.gen
      refine ⟨t, ht, fun Z r z p q hp hq => ?_⟩
      rw [Category.comp_id]
      exact e Z r z p q (Set.mem_iInter.2 hp) (Set.mem_iInter.2 hq)
    obtain ⟨s, hs, Hs⟩ := up _ (triv_comp h i)
    refine ⟨⟨s, hs, fun T x y u z J hJ => ?_, fun T x z J hJ => ?_⟩⟩
    all_goals
      obtain ⟨J', hJ'⟩ := exists_good_pt P'.L.isLB z
      obtain ⟨W, v, a₂, a₃⟩ := triv_vals h hj Hs hJ hJ'
    · have b := σ.cub T x y u z J' hJ'
      simp only [v, MonObj.mul_comp]
      apply Additive.ofMul.injective
      have a' := congrArg Additive.ofMul (a₃ x y u)
      have b' := congrArg Additive.ofMul b
      simp only [ofMul_mul, ofMul_inv] at a' b' ⊢
      linear_combination (norm := abel) b' - a'
    · have b := hσ T x z J' hJ'
      rw [v, v, GrpObj.inv_comp]
      apply Additive.ofMul.injective
      have a' := congrArg Additive.ofMul (a₂ x)
      have b' := congrArg Additive.ofMul b
      simp only [ofMul_mul, ofMul_inv] at a' b' ⊢
      linear_combination (norm := abel) b' - a'
end GlobalTheory.UniformizationSetting
