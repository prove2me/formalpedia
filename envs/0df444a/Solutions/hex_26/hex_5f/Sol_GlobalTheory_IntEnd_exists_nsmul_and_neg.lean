-- Prove2me | solution 1 for GlobalTheory.IntEnd.exists_nsmul_and_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:12:59.861158+00:00
-- url     : https://prove2.me/submissions/68afa4af-f776-4682-a49a-b9d99a381e2d

import Mathlib
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_PowObjGeometricallyConnected
import Definitions.hex_1e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsIsPowGrpSplitTorus
import Definitions.hex_dd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRatioPoints
import Definitions.hex_4b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsNsmulIffEq
import Definitions.hex_68.hex_46.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsNsmulAndNeg
import Theorems.hex_55.hex_24.Thm_GlobalTheory_IntEnd_intEnd_act
import Theorems.hex_cc.hex_1e.Thm_GlobalTheory_TorusExt_isNsmul_iff_eq
import Theorems.hex_59.hex_c5.Thm_GlobalTheory_TorusExt_isZero_iff_eq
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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
noncomputable section
open GlobalTheory GlobalTheory.IntEnd
variable {R : Type} [CommRing R] [IsDomain R]
open GlobalTheory.TorusExt
attribute [local instance] gtGroup
variable {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
variable {I : Ideal R} {D : DegData R I} {A : PolAV (Spec (CommRingCat.of (FractionRing R)))}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]
namespace GlobalTheory.IntEnd
theorem _root_.solution : LL → AllU fun {R} _ _ {I} {D} {A} {G} _ _ U => (∀ m : ℕ, ∃ E : EndU U.toUnifPre, E.aG = 𝟙 G ^ m ∧ E.aA = 𝟙 A.A ^ m ∧ E.aB = 𝟙 D.toPre.P.A ^ m ∧ (∀ χ, E.h χ = m • χ) ∧ ∀ (F : Type) [Field F] [Algebra (FractionRing R) F] (g g' : GtPtF D.toPre F), E.Act g g' ↔ GtPtF.IsNsmul m g g') ∧ ∃ E : EndU U.toUnifPre, E.aG = (𝟙 G)⁻¹ ∧ E.aA = (𝟙 A.A)⁻¹ ∧ E.aB = (𝟙 D.toPre.P.A)⁻¹ ∧ (∀ χ, E.h χ = -χ) ∧ ∀ (F : Type) [Field F] [Algebra (FractionRing R) F] (g g' : GtPtF D.toPre F), E.Act g g' ↔ ∃ z : GtPtF D.toPre F, z.IsZero ∧ g.IsAdd g' z := by
  intro hL R _ _ _ I _ D A G _ _ _ U
  refine ⟨fun m => ⟨intEnd hL.1.globalFns U.toUnifPre m, zpow_natCast _ _, zpow_natCast _ _, zpow_natCast _ _,
    fun χ => natCast_zsmul χ m, fun F _ _ g g' => ?_⟩, intEnd hL.1.globalFns U.toUnifPre (-1), zpow_neg_one _,
    zpow_neg_one _, zpow_neg_one _, fun χ => neg_one_zsmul χ, fun F _ _ g g' => ?_⟩
  · rw [intEnd_act, isNsmul_iff_eq, natCast_zsmul]
  · rw [intEnd_act, neg_one_zsmul]
    constructor
    · rintro rfl
      exact ⟨0, (isZero_iff_eq _).2 rfl, (isAdd_iff_eq _ _ _).2 (add_neg_cancel g).symm⟩
    · rintro ⟨z, hz, ha⟩
      exact eq_neg_of_add_eq_zero_right (((isAdd_iff_eq _ _ _).1 ha).symm.trans ((isZero_iff_eq _).1 hz))
end GlobalTheory.IntEnd
