-- Prove2me | solution 1 for GlobalTheory.T.siegelFamily_complexPoint_eq_of_same_periodMatrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T07:35:00.490252+00:00
-- url     : https://prove2.me/submissions/263c2e96-352d-4d1c-9b0f-e49463914bf7

import Mathlib
import Definitions.hex_84.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SiegelFamilyComplexPointEqOfSamePeriodMatrix
import Definitions.hex_2f.hex_39.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_GeomIntSelf
import Definitions.hex_b3.hex_b9.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_AtOfNumberField
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_2d.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SiegelFamilyComplexPointEqOfSamePeriodMatrixStatement
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_0b.hex_6e.Thm_GlobalTheory_SiegelPointUnique_eq_of_ptAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.KeyPow GlobalTheory.KeyFam GlobalTheory.ZM GlobalTheory.AbLaw
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Out.Laws → ThetaUnifAV → ∀ (h k : ℕ) (K : Type) [Field K] (ζ : K) (σ : K →+* ℂ) (F : SFam h k ζ), 1 ≤ h → 3 ≤ k → Odd k → σ ζ = Complex.exp (-(2 * Real.pi * Complex.I) / k) → ∀ (τ : Matrix (Fin h) (Fin h) ℂ) (p q : Sp ℂ ⟶ F.X), p ≫ F.s = spMap σ → q ≫ F.s = spMap σ → PtAt F.univ p τ → PtAt F.univ q τ → p = q := by
  first | exact @GlobalTheory.SiegelPointUnique.eq_of_ptAt | exact GlobalTheory.SiegelPointUnique.eq_of_ptAt | (intros; apply GlobalTheory.SiegelPointUnique.eq_of_ptAt <;> assumption)
end _root_.GlobalTheory.T
