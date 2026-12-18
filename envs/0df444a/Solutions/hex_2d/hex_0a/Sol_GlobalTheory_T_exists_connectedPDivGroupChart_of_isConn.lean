-- Prove2me | solution 1 for GlobalTheory.T.exists_connectedPDivGroupChart_of_isConn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T03:14:41.243768+00:00
-- url     : https://prove2.me/submissions/db2821f3-cd9f-495f-87b6-a9f41f5e982b

import Mathlib
import Definitions.hex_c8.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConnectedPDivGroupChartOfIsConn
import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_3e.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConnectedPDivGroupChartOfIsConnStatement
import Theorems.hex_67.hex_70.Thm_GlobalTheory_Katz_exists_chart_of_isConn
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (h : (p : K) = 0) (G : PDivGroup p K), G.IsConn → ∃ d, Nonempty (Chart G d) := by
  first | exact @GlobalTheory.Katz.exists_chart_of_isConn | exact GlobalTheory.Katz.exists_chart_of_isConn | (intros; apply GlobalTheory.Katz.exists_chart_of_isConn <;> assumption)
end _root_.GlobalTheory.T
