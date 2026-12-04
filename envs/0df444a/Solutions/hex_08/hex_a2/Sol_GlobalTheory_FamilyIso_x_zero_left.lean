-- Prove2me | solution 1 for GlobalTheory.FamilyIso.x_zero_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:54:00.621303+00:00
-- url     : https://prove2.me/submissions/2ce877be-141a-4cf9-a3ea-af51926a429d

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c4.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IdealPart
import Definitions.hex_d1.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_MeetsOpensOfSeparatesSections
import Definitions.hex_ff.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_05.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsPullCubicalOfIso
import Definitions.hex_63.hex_26.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsAbelianTripleIsoOfSamePointValues
import Theorems.hex_4f.hex_54.Thm_GlobalTheory_FamilyIso_x_zero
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
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.FamilyIso
open GlobalTheory.MatchCoord GlobalTheory.AmpleSpan
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)] {F : Type} [Field F]
  {V : Type} [AddCommGroup V] {act : 𝓞 E → V → V} {I : ℕ → Type} {φ : ∀ j, I j → V → F}
variable {t : SAB H (Sp F)} (Θ : FPts act t (𝟙 _) φ)
namespace GlobalTheory.FamilyIso
theorem _root_.solution : (Θ.x 0).left = eSec t.G := by
  rw [x_zero, Hom.one_def, Over.comp_left]
  exact (congrArg (· ≫ _) ((Category.comp_id _).symm.trans (Over.w (toUnit (Over.mk (𝟙 (Sp F))))))).trans
    (Category.id_comp _)
end GlobalTheory.FamilyIso
