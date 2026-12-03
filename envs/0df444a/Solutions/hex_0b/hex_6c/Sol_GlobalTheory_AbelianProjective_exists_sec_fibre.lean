-- Prove2me | solution 1 for GlobalTheory.AbelianProjective.exists_sec_fibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T08:17:03.287055+00:00
-- url     : https://prove2.me/submissions/2f8683a4-a0f0-44a3-9302-7b8a3b26b8f9

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_e5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ForallGeometricallyIntegralOfSmoothOfGeometrical
import Definitions.hex_32.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsHasProjectiveDimensionLEOfResidueField
import Definitions.hex_aa.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsPrincipalMapAwayOfHasProjectiveDimensionLE
import Definitions.hex_9e.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_UniqueFactorizationMonoidOfIsRegularRingOfIsLoca
import Definitions.hex_c0.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsRegularRingOfSmooth
import Definitions.hex_13.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsLineBundleExtension
import Definitions.hex_13.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsRegularRingOfIsDiscreteValuationRing
import Definitions.hex_32.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_VeryAmpleByPwOfAffineLoci
import Definitions.hex_78.hex_42.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSecNonzeroLocusEqOfIsAffineOpenOfFactorial
import Definitions.hex_77.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSecOfFinite
import Definitions.hex_25.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsLbIsoPullAffineSpace
import Definitions.hex_f2.hex_46.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FinFlatChartOfOpenImmersion
import Definitions.hex_d8.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsProjectiveOverRingByChartsAbelianVariety
import Theorems.hex_da.hex_41.Thm_GlobalTheory_Cartier_nonzeroLocus_secPull
import Theorems.hex_78.hex_b3.Thm_GlobalTheory_exists_sec_nonzeroLocus_eq_of_lbIso
import Theorems.hex_68.hex_fa.Thm_GlobalTheory_lbIso_of_chartPull
import Theorems.hex_1c.hex_a8.Thm_GlobalTheory_nonzeroLocus_secPull
import Theorems.hex_ca.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_chartPull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.UU
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbelianProjective
variable {K : Type} [Field K] {W V B : Over (Spec (CommRingCat.of K))}
namespace GlobalTheory.AbelianProjective
theorem _root_.solution {N : LB (V ⊗ B).left} {N₀ : LB B.left} (hN : N.IsLB) (hN₀ : N₀.IsLB)
    (H : LBIso N (N₀.pull (snd V B).left)) (n : N.Sec) (v : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ V) :
    ∃ t : N₀.Sec, nonzeroLocus t = (lift (toUnit B ≫ v) (𝟙 B)).left ⁻¹ᵁ nonzeroLocus n := by
  have e : 𝟙 B.left = (lift (toUnit B ≫ v) (𝟙 B)).left ≫ (snd V B).left := by
    rw [← Over.comp_left, lift_snd, Over.id_left]
  have H' : LBIso (N.pull (lift (toUnit B ≫ v) (𝟙 B)).left) (N₀.pull (𝟙 B.left)) :=
    LBIso.chartPull (GlobalTheory.chartPullPull N _) (chartPullSame N₀ _ _ _ _ fun _ => e) H
  have H'' : LBIso N₀ (N.pull (lift (toUnit B ≫ v) (𝟙 B)).left) :=
    LBIso.trans hN₀ (pull_isLB hN₀ _) (pull_isLB hN _)
      (LBIso.symm (GlobalTheory.lbIso_of_chartPull (GlobalTheory.chartPullPull N₀ (𝟙 _)) hN₀)) (LBIso.symm H')
  obtain ⟨t, ht⟩ := GlobalTheory.exists_sec_nonzeroLocus_eq_of_lbIso hN₀ (pull_isLB hN _) H'' (GlobalTheory.secPull n _)
  exact ⟨t, ht.trans (GlobalTheory.nonzeroLocus_secPull n _)⟩
end GlobalTheory.AbelianProjective
