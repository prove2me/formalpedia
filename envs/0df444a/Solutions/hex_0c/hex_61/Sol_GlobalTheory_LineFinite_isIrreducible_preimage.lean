-- Prove2me | solution 1 for GlobalTheory.LineFinite.isIrreducible_preimage
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:23:49.422624+00:00
-- url     : https://prove2.me/submissions/fe008c20-5e15-4068-a654-19c099bbd777

import Mathlib
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_57.hex_78.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MemNonzeroLocusVia
import Definitions.hex_d4.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_TopologicalKrullDimLeOfFiniteCommonZeros
import Definitions.hex_f3.hex_06.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SignInsert
import Definitions.hex_fe.hex_09.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SectionsSeparatePointsAndTangents
import Definitions.hex_b5.hex_68.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GeometricallyIntegralOfIsIntegralOfIsAlgClosed
import Definitions.hex_35.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LinearMapCompEqOnSmulOfEq
import Theorems.hex_f1.hex_a3.Thm_GlobalTheory_geometricallyIrreducible_of_isAlgClosed
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyKa
open TopologicalSpace
open GlobalTheory GlobalTheory.LineFinite
namespace GlobalTheory.LineFinite
theorem _root_.solution {k K : Type} [Field k] [IsAlgClosed k] [Field K] {A A' : Scheme.{0}} {φ : A' ⟶ A}
    {p : A ⟶ Sp k} {p' : A' ⟶ Sp K} {f : Sp K ⟶ Sp k} [LocallyOfFiniteType p] (h : IsPullback φ p' p f)
    (W : Set A) (hW : IsClosed W) (hi : IsIrreducible W) : IsIrreducible (φ ⁻¹' W) := by
  let I := Scheme.IdealSheafData.vanishingIdeal (X := A) ⟨W, hW⟩
  have hI : Set.range I.subschemeι = W := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]; rfl
  have : IrreducibleSpace I.subscheme := by
    have := Subtype.irreducibleSpace hi
    have e : I.subscheme ≃ₜ W := (I.subschemeι.isClosedEmbedding.isEmbedding.toHomeomorph).trans (Homeomorph.setCongr hI)
    exact e.irreducibleSpace_iff.2 this
  have hg := GlobalTheory.geometricallyIrreducible_of_isAlgClosed (I.subschemeι ≫ p)
  have : IrreducibleSpace ↥(pullback I.subschemeι φ) := hg.1 f (pullback.fst _ _) (pullback.snd _ _ ≫ p')
    ((IsPullback.of_hasPullback I.subschemeι φ).paste_vert h)
  rw [← hI, ← Scheme.Pullback.range_snd, ← Set.image_univ]
  exact (IrreducibleSpace.isIrreducible_univ _).image _ (pullback.snd I.subschemeι φ).continuous.continuousOn
end GlobalTheory.LineFinite
