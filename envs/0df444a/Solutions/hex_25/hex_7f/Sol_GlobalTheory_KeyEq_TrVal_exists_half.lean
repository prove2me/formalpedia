-- Prove2me | solution 1 for GlobalTheory.KeyEq.TrVal.exists_half
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:06:45.529997+00:00
-- url     : https://prove2.me/submissions/2fe201ac-0766-4544-968a-3254712853c2

import Mathlib
import Definitions.hex_1b.hex_02.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_SameObj
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_75.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_LevBasis
import Definitions.hex_6d.hex_9d.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_KeyFormulaPowOfKeyFormula
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_3b.hex_b9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasisBaseChange
import Definitions.hex_db.hex_86.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_NormalAtScale
import Definitions.hex_7a.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DetNeZeroOfNormalAt
import Definitions.hex_de.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaNormalFormTranslateHalfPeriodStatement
import Definitions.hex_25.hex_76.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyNormalFormDetRatioTwoTorsionTranslate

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
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.KeyPow GlobalTheory.KeyKa
open GlobalTheory.KeyEq
noncomputable section
open GlobalTheory GlobalTheory.KeyEq GlobalTheory.KeyEq.TrVal
namespace GlobalTheory.KeyEq.TrVal
theorem _root_.solution (a : ℂ) (ha : a = 0 ∨ a = 1 / 2) (n : ℤ) :
    ∃ a' : ℂ, (a' = 0 ∨ a' = 1 / 2) ∧ ∃ k : ℤ, a' = a + n / 2 + k := by
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' n <;> rcases ha with rfl | rfl
  · exact ⟨0, .inl rfl, -k, by push_cast; ring⟩
  · exact ⟨1 / 2, .inr rfl, -k, by push_cast; ring⟩
  · exact ⟨1 / 2, .inr rfl, -k, by push_cast; ring⟩
  · exact ⟨0, .inl rfl, -k - 1, by push_cast; ring⟩
end GlobalTheory.KeyEq.TrVal
