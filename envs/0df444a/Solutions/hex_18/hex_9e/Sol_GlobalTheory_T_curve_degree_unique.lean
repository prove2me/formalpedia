-- Prove2me | solution 1 for GlobalTheory.T.curve_degree_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:23:48.986648+00:00
-- url     : https://prove2.me/submissions/f811a6b2-3bbc-40bc-95b6-a1ec21b04c54

import Mathlib
import Definitions.hex_30.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CurveDegreeUnique
import Definitions.hex_ed.hex_d5.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CurveSemiAbelianConjecture
import Definitions.hex_81.hex_15.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_SeparableFormGroupElementFixesUniquePositiveLine
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_59.hex_99.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CurveDegreeUniqueStatement
import Theorems.hex_b3.hex_73.Thm_GlobalTheory_CompanionTheory_Ar_Crv_curveIn_isDeg_unique_of_isCptGen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) (K : Type) [Field K] (C : ACurve K) (z : Spec (CommRingCat.of K) ⟶ X) (Y : CurveIn C z) (Λ : Lat ξ Ω) (n n' : ℤ), IsCptGen ξ → Y.IsDeg Λ n → Y.IsDeg Λ n' → n = n' := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Crv.curveIn_isDeg_unique_of_isCptGen | exact GlobalTheory.CompanionTheory.Ar.Crv.curveIn_isDeg_unique_of_isCptGen | (intros; apply GlobalTheory.CompanionTheory.Ar.Crv.curveIn_isDeg_unique_of_isCptGen <;> assumption)
end _root_.GlobalTheory.T
