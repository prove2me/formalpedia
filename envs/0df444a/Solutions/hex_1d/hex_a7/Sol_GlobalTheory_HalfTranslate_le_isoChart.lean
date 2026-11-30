-- Prove2me | solution 1 for GlobalTheory.HalfTranslate.le_isoChart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:07:02.052249+00:00
-- url     : https://prove2.me/submissions/cd8e001f-de87-4729-900a-d22488c3e8bf

import Mathlib
import Definitions.hex_1b.hex_02.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_SameObj
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_75.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_LevBasis
import Definitions.hex_6d.hex_9d.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_KeyFormulaPowOfKeyFormula
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_e5.hex_96.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LineBundlePowSectionsEqThetaLevel
import Definitions.hex_46.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstOfNormPeriodic
import Definitions.hex_9a.hex_54.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaNormalFormTranslateHalfPeriod
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull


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
open GlobalTheory GlobalTheory.HalfTranslate
open Matrix Complex
variable {X Y : Scheme.{0}}
variable {L : LB X} {L' : LB Y} {F : Y ⟶ X}
namespace GlobalTheory.HalfTranslate
theorem _root_.solution {y : Sp ℂ ⟶ Y} {j : L.ι} {k : L'.ι} (hj : ⊤ ≤ (y ≫ F) ⁻¹ᵁ L.U j) (hk : ⊤ ≤ y ⁻¹ᵁ L'.U k) :
    ⊤ ≤ y ⁻¹ᵁ ((L.pull F).U (fun _ => j) ⊓ L'.U k) := fun _ hq => ⟨mem_pull.2 (hj hq), hk hq⟩
end GlobalTheory.HalfTranslate
