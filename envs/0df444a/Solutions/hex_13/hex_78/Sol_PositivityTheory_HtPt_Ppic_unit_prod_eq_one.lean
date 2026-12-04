-- Prove2me | solution 1 for PositivityTheory.HtPt.Ppic.unit_prod_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:03:16.507563+00:00
-- url     : https://prove2.me/submissions/ac50dc19-1715-4135-b471-ca342051d96a

import Mathlib
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_55.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsAbLift
import Definitions.hex_35.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LiftConnectedOfTrivialUnique
import Definitions.hex_91.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GeometricallyConnectedOfIsPullbackOfSurjective
import Definitions.hex_23.hex_80.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsMemCommonChart
import Definitions.hex_e7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomBaseChangeBijectiveOfLeNilradical
import Definitions.hex_8c.hex_dd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_GtPtsVal
import Definitions.hex_15.hex_3b.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_PpicWeight
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_d6.hex_c1.Thm_GlobalTheory_UnitRigidity_unit_eq_one_of_axes
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_93.hex_1b.Thm_GlobalTheory_coe_unitsAddMonoidAlgebraEquiv
import Theorems.hex_7b.hex_50.Thm_GlobalTheory_mem_coactionWeightSpace
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_7b.hex_27.Thm_GlobalTheory_trivialCoaction_apply
import Theorems.hex_bc.hex_c4.Thm_GlobalTheory_tupleCoface_last
import Theorems.hex_9d.hex_a0.Thm_GlobalTheory_tupleCoface_zero
import Theorems.hex_43.hex_26.Thm_GlobalTheory_tupleContraction_apply
import Theorems.hex_8d.hex_f4.Thm_P2M_GlobalTheory_hochschildD__trivialCoaction_d0af9f793cf0
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_e0.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Rosenlicht_over_appTop_comp
import Theorems.hex_08.hex_61.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Rosenlicht_toUnit_left
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.coe_unitsAddMonoidAlgebraEquiv
attribute [local simp] GlobalTheory.mem_coactionWeightSpace
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.trivialCoaction_apply
attribute [local simp] GlobalTheory.tupleCoface_last
attribute [local simp] GlobalTheory.tupleCoface_zero
attribute [local simp] GlobalTheory.tupleContraction_apply
attribute [local simp] P2M_GlobalTheory_hochschildD__trivialCoaction_d0af9f793cf0



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ppic
open GlobalTheory.UU ReciprocityTheory.ChartRestriction.G.Semi.Rosenlicht
namespace PositivityTheory.HtPt.Ppic
theorem _root_.solution {K : Type} [Field K] [IsAlgClosed K] {A B : Over (Sp K)} [GeometricallyIntegral (A ⊗ B).hom]
    (a : 𝟙_ (Over (Sp K)) ⟶ A) (b : 𝟙_ (Over (Sp K)) ⟶ B) (v : Γ((A ⊗ B).left, ⊤)) (hv : IsUnit v)
    (h₁ : (lift (𝟙 A) (toUnit A ≫ b)).left.appTop.hom v = 1)
    (h₂ : (lift (toUnit B ≫ a) (𝟙 B)).left.appTop.hom v = 1) : v = 1 := by
  let Y := A ⊗ B
  let e : 𝟙_ (Over (Sp K)) ⟶ Y := lift a b
  let m : Y ⊗ Y ⟶ Y := lift (fst Y Y ≫ fst A B) (snd Y Y ≫ snd A B)
  have h1 : (toUnit Y ≫ e).left = Y.hom ≫ e.left := by rw [Over.comp_left, toUnit_left]
  have e₁ : lift (𝟙 Y) (toUnit Y ≫ e) ≫ m = fst A B ≫ lift (𝟙 A) (toUnit A ≫ b) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp [m]
    · simp only [m, e, Category.assoc, lift_snd, lift_snd_assoc]
      rw [← Category.assoc, toUnit_unique (fst A B ≫ toUnit A) (toUnit _)]
  have e₂ : lift (toUnit Y ≫ e) (𝟙 Y) ≫ m = snd A B ≫ lift (toUnit B ≫ a) (𝟙 B) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [m, e, Category.assoc, lift_fst, lift_fst_assoc]
      rw [← Category.assoc, toUnit_unique (snd A B ≫ toUnit B) (toUnit _)]
    · simp [m]
  have e₃ : lift (𝟙 Y) (𝟙 Y) ≫ m = 𝟙 Y := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [m, Y]
  have key : m.left.appTop.hom v = 1 := by
    refine GlobalTheory.UnitRigidity.unit_eq_one_of_axes Y.hom e.left (Over.w _) (lift (𝟙 Y) (toUnit Y ≫ e)).left
      (lift (toUnit Y ≫ e) (𝟙 Y)).left ?_ ?_ ?_ ?_ _ (hv.map _) ?_ ?_
    · exact congrArg (·.left) (lift_fst (𝟙 Y) (toUnit Y ≫ e))
    · exact (congrArg (·.left) (lift_snd (𝟙 Y) (toUnit Y ≫ e))).trans h1
    · exact (congrArg (·.left) (lift_fst (toUnit Y ≫ e) (𝟙 Y))).trans h1
    · exact congrArg (·.left) (lift_snd (toUnit Y ≫ e) (𝟙 Y))
    · refine (over_appTop_comp _ m v).trans ?_
      rw [e₁, ← over_appTop_comp, h₁, map_one]
    · refine (over_appTop_comp _ m v).trans ?_
      rw [e₂, ← over_appTop_comp, h₂, map_one]
  have := over_appTop_comp (lift (𝟙 Y) (𝟙 Y)) m v
  rw [key, map_one, e₃, Over.id_left, Scheme.Hom.id_appTop] at this
  exact this.symm
end PositivityTheory.HtPt.Ppic
