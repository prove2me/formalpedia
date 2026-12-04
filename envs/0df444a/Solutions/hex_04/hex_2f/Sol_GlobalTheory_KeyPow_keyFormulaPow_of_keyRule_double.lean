-- Prove2me | solution 1 for GlobalTheory.KeyPow.keyFormulaPow_of_keyRule_double
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:05:35.255147+00:00
-- url     : https://prove2.me/submissions/dad0aa3c-6d08-461f-ad2e-b07a4afbe759

import Mathlib
import Definitions.hex_6d.hex_9d.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_KeyFormulaPowOfKeyFormula
import Definitions.hex_11.hex_24.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KeyRuleOneOfKeyFormula
import Definitions.hex_76.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyInNormalFormAndArchimedeanConstant
import Definitions.hex_43.hex_95.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ValueAtNormalForm
import Definitions.hex_21.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyRuleCharHalfOfCharZero
import Definitions.hex_da.hex_87.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyFormulaPowOfKeyRuleCharZero
import Theorems.hex_34.hex_16.Thm_GlobalTheory_KeyPow_keyFormulaPow_of_keyRule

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
theorem _root_.solution (hT : ThetaUnifAV) (N : ℕ → ℕ) (hN : ∀ g, 1 ≤ N g)
    (h : KeyRule (fun g => 2 * N (2 * g)) 1 charHalf) : GlobalTheory.KeyFormulaPow :=
  keyFormulaPow_of_keyRule hT _ (fun g => by have := hN (2 * g); omega) h
end GlobalTheory.KeyPow
