-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Ar.BT.LiftHom.isMonHom_of_comp_mono
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T20:26:52.984865+00:00
-- url     : https://prove2.me/submissions/4296a8e9-2754-4896-9652-ddc74b68aac5

import Mathlib
import Definitions.hex_26.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_DegUnif
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_17.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionEmbeddingGeometricPoints
import Definitions.hex_28.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LocallyOfFinitePresentationDiagMap
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_77.hex_11.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsAdicColimitOfFactor
import Definitions.hex_c0.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AdicCompleteAlgebraLiftingUniqueStatement
import Definitions.hex_cc.hex_46.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ThickeningGroupHomExtends
import Theorems.hex_d8.hex_82.Thm_GlobalTheory_AbelianImage_isMonHom_of_comp_mono
import Theorems.hex_12.hex_89.Thm_GlobalTheory_isMonHom_of_comp_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory.CompanionTheory.Ar.BT ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.LiftHom
open GlobalTheory.AdicColimit
theorem _root_.solution {C : Type*} [Category C] [CartesianMonoidalCategory C] {A B D : C} [MonObj A] [MonObj B]
    [MonObj D] (g : A ⟶ B) (j : B ⟶ D) [IsMonHom j] [Mono j] [IsMonHom (g ≫ j)] : IsMonHom g := by
  constructor
  · apply (cancel_mono j).1
    rw [Category.assoc, IsMonHom.one_hom (g ≫ j), IsMonHom.one_hom j]
  · apply (cancel_mono j).1
    rw [Category.assoc, IsMonHom.mul_hom (g ≫ j), Category.assoc, IsMonHom.mul_hom j,
      ← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom]
