-- Prove2me | solution 1 for GlobalTheory.T.statement_prime_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:16:40.47596+00:00
-- url     : https://prove2.me/submissions/d43743d8-1808-411f-bc6a-aa60a24961da

import Mathlib
import Definitions.hex_9f.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StatementPrimeField
import Definitions.hex_e2.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GenericFiniteMaps
import Definitions.hex_28.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StatementPrimeFieldStatement
import Theorems.hex_f1.hex_2b.Thm_GlobalTheory_DegChTwo_statementPrimeField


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
theorem _root_.solution : GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps.StatementPrimeField := by
  first | exact @GlobalTheory.DegChTwo.statementPrimeField | exact GlobalTheory.DegChTwo.statementPrimeField | (intros; apply GlobalTheory.DegChTwo.statementPrimeField <;> assumption)
end _root_.GlobalTheory.T
