-- Prove2me | solution 1 for GlobalTheory.KeyPow.keyFormulaPow_of_keyRule_charZero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T06:07:29.510428+00:00
-- url     : https://prove2.me/submissions/ea8fc00c-bc8a-46ad-aae4-82c48df24851

import Mathlib
import Definitions.hex_6d.hex_9d.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_KeyFormulaPowOfKeyFormula
import Definitions.hex_11.hex_24.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KeyRuleOneOfKeyFormula
import Definitions.hex_76.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyInNormalFormAndArchimedeanConstant
import Definitions.hex_43.hex_95.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ValueAtNormalForm
import Definitions.hex_21.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyRuleCharHalfOfCharZero
import Definitions.hex_da.hex_87.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyFormulaPowOfKeyRuleCharZero
import Theorems.hex_04.hex_2f.Thm_GlobalTheory_KeyPow_keyFormulaPow_of_keyRule_double
import Theorems.hex_45.hex_42.Thm_GlobalTheory_KeyPow_keyRule_charHalf_of_charZero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.KeyPow
namespace GlobalTheory.KeyPow
theorem _root_.solution :
    ThetaUnifAV → ReciprocityTheory.ChartRestriction.G.Key.Chi.InversionStatement →
      ∀ N : ℕ → ℕ, (∀ g, 1 ≤ N g) → GlobalTheory.KeyPow.KeyRule N 2 GlobalTheory.KeyPow.charZero' → GlobalTheory.KeyFormulaPow :=
  fun hT hI N hN h => keyFormulaPow_of_keyRule_double hT N hN (keyRule_charHalf_of_charZero hI N h)
end GlobalTheory.KeyPow
