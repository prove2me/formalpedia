-- Prove2me | solution 1 for GlobalTheory.SimilTheta.exists_ev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:36:35.311116+00:00
-- url     : https://prove2.me/submissions/acac5330-8b10-4235-8f4c-0d39a82c30c2

import Mathlib
import Definitions.hex_75.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_LevBasis
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_21.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KaRuleK
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_86.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsLevelIffAut
import Definitions.hex_d1.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsHolomorphicUniformisationPowerThetaKeyDatu
import Definitions.hex_dd.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_CubeTrivialisationOnUniformisingSpace
import Definitions.hex_d8.hex_88.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsRepresentativesModSimilitudeTransposeStatement
import Definitions.hex_b8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsHolomorphicCoordSimilitudeThetaProductStatement
import Definitions.hex_e6.hex_60.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaCharLevelOneAndHolomorphicParameterStatement
import Definitions.hex_aa.hex_09.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaGeneratorPullbackMulConstInFramesStatement
import Definitions.hex_64.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SimilitudeGeneratorEqExpInFramesStatement
import Definitions.hex_e5.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaUniformisationFrameEqAutomorphyMulStatement
import Definitions.hex_35.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MulTransposeEqOfTransposeMulEq
import Definitions.hex_21.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsHolomorphicThetaOfLevelBasis
import Theorems.hex_92.hex_cb.Thm_GlobalTheory_SimilTheta_germ_stalkClosedPointTo_appLE
import Theorems.hex_f8.hex_db.Thm_GlobalTheory_top_le_preimage_iff_mem
import Theorems.hex_3c.hex_ae.Thm_P2M_GlobalTheory_valAt__comp_7a5ff8fa895a
import Theorems.hex_72.hex_49.Thm_P2M_GlobalTheory_valAt__eq_valAt_cd16e0b92c48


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
open GlobalTheory.KeyPow GlobalTheory.KeyKa
noncomputable section
open GlobalTheory GlobalTheory.SimilTheta
namespace GlobalTheory.SimilTheta
theorem _root_.solution {Y : Scheme.{0}} (p : Sp ℂ ⟶ Y) :
    ∃ (y : Y) (ev : Y.presheaf.stalk y →+* ℂ),
      (∀ (X : Scheme.{0}) (f : Y ⟶ X) (U : X.Opens), f y ∈ U ↔ ⊤ ≤ (p ≫ f) ⁻¹ᵁ U) ∧
      ∀ (X : Scheme.{0}) (f : Y ⟶ X) (U : X.Opens) (a : Γ(X, U)), f y ∈ U → ev (gs f y U a) = valAt' (p ≫ f) U a := by
  refine ⟨p (IsLocalRing.closedPoint ℂ), (Scheme.stalkClosedPointTo (R := .of ℂ) p).hom, fun X f U => ?_,
    fun X f U a h => ?_⟩
  · rw [top_le_preimage_iff_mem, Subsingleton.elim (α := PrimeSpectrum ℂ) default (IsLocalRing.closedPoint ℂ)]
    rfl
  · have hU := (Scheme.preimage_eq_top_of_closedPoint_mem (R := .of ℂ) p (U := f ⁻¹ᵁ U) h).ge
    have e := germ_stalkClosedPointTo_appLE (R := .of ℂ) p (f ⁻¹ᵁ U) h
    rw [gs_eq f _ U h, ← valAt'_comp, valAt'_eq_valAt p hU]
    exact congrArg (fun q => q.hom ((f.app U).hom a)) e
end GlobalTheory.SimilTheta
