-- Prove2me | solution 1 for GlobalTheory.TorusQuotientGlue.isSeparated_of_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T08:37:18.668316+00:00
-- url     : https://prove2.me/submissions/6a676f62-a69d-47cb-a8b5-be872f39e0af

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PlOrdSomeOfAssociated
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
import Definitions.hex_b4.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGroupQuotientPullback
import Definitions.hex_5a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceOfSection
import Definitions.hex_a7.hex_59.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsTorusQuotientSchemeOverNilpotentThickening
import Definitions.hex_e9.hex_14.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_LocallyTrivialTorusQuotientFlatSurjectiveCosetsStatement
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_31.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSmoothTorusQuotientOfGoodOpenCover
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry Opposite
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.SS
noncomputable section
open GlobalTheory GlobalTheory.TorusQuotientGlue
open GlobalTheory.UU GlobalTheory.TorusGrading GlobalTheory.TorusQuotientLift GlobalTheory.AffineThickening
variable {S : Scheme.{0}} {X : Type} [AddCommGroup X] {G : Over S} [GrpObj G] {i : splitTorus S X ⟶ G}
namespace GlobalTheory.TorusQuotientGlue
theorem _root_.solution (B : Over S) [GrpObj B] [IsClosedImmersion (η[B]).left] : IsSeparated B.hom := by
  have h : IsPullback (lift (𝟙 B) (𝟙 B)) (toUnit B) ((fst B B)⁻¹ * snd B B) η[B] := by
    refine IsPullback.of_isLimit' ⟨by
      rw [MonObj.comp_mul, GrpObj.comp_inv, lift_fst, lift_snd, inv_mul_cancel]; rfl⟩
      (PullbackCone.IsLimit.mk _ (fun s => s.fst ≫ fst _ _) (fun s => ?_) (fun s => toUnit_unique _ _)
        (fun s m h₁ _ => by rw [← h₁, Category.assoc, lift_fst, Category.comp_id]))
    have e := s.condition
    rw [MonObj.comp_mul, GrpObj.comp_inv, toUnit_unique s.snd (toUnit _), ← Hom.one_def, inv_mul_eq_one] at e
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simpa using e
  have h' : IsClosedImmersion (lift (𝟙 B) (𝟙 B)).left :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) (h.map (Over.forget S)).flip ‹_›
  exact ⟨h'⟩
end GlobalTheory.TorusQuotientGlue
