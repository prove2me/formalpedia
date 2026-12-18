-- Prove2me | solution 1 for GlobalTheory.T.rowTestRationalSums_of_finiteSumsMeaningful
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T04:13:08.831109+00:00
-- url     : https://prove2.me/submissions/88d7bf8a-6a83-482d-bbba-23c704a645c5

import Mathlib
import Definitions.hex_05.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowTestRationalSumsOfFiniteSumsMeaningful
import Definitions.hex_e4.hex_db.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_FormulaAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_f1.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowTestRationalSumsOfFiniteSumsMeaningfulStatement
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_1d.hex_3d.Thm_GlobalTheory_RowTest_sumRatK_of_sumOKK


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.RowClaim.SumOKK → GlobalTheory.RowClaim.SumRatK := by
  first | exact @GlobalTheory.RowTest.sumRatK_of_sumOKK | exact GlobalTheory.RowTest.sumRatK_of_sumOKK | (intros; apply GlobalTheory.RowTest.sumRatK_of_sumOKK <;> assumption)
end _root_.GlobalTheory.T
