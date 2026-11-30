-- Prove2me | solution 1 for P2M_GlobalTheory_HalfTranslate_valAt__self_d2f5d248cd12
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:47:28.167197+00:00
-- url     : https://prove2.me/submissions/ae331345-20a7-464f-aadc-134c6028e74a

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
import Theorems.hex_f8.hex_4a.Thm_GlobalTheory_HalfTranslate_gm_eq_toStalk
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_a3.hex_86.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_self
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one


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
theorem _root_.solution (hL : L.IsLB) (x : Sp ℂ ⟶ X) {j : L.ι} (hj : ⊤ ≤ x ⁻¹ᵁ L.U j) :
    valAt' x (L.U j ⊓ L.U j) (L.g j j).val = 1 := by
  apply toStalk.injective
  rw [← gm_eq_toStalk x (L.U j ⊓ L.U j) (fun _ hq => ⟨hj hq, hj hq⟩), gm_self hL x pt (hj trivial), map_one, Units.val_one]
end GlobalTheory.HalfTranslate
