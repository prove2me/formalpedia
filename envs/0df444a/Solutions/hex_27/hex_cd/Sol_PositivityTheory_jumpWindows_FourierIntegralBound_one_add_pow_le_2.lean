-- Prove2me | solution 2 for PositivityTheory.jumpWindows.FourierIntegralBound.one_add_pow_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:39:47.739117+00:00
-- url     : https://prove2.me/submissions/52d3bcac-d800-42db-b1f7-4c7e9ac961c0

import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
import Definitions.hex_3e.hex_7c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FirstStatementC
import Definitions.hex_c4.hex_42.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_FourierIntegralBound
import Theorems.hex_a7.hex_06.Thm_GlobalTheory_IterationConvergence_main
import Theorems.hex_cf.hex_f9.Thm_GlobalTheory_LocalNormBound_main
import Theorems.hex_57.hex_17.Thm_GlobalTheory_NatMulMemUnitaryExistence_main
import Theorems.hex_a9.hex_db.Thm_UpperTheory_Reformulated_B_OneAddPowLeTwoPowMul_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GlobalTheory.CuspGeneric Topology
open scoped ContDiff
open PositivityTheory PositivityTheory.jumpWindows
open PositivityTheory.jumpWindows.FourierIntegralBound
open Real
namespace PositivityTheory.jumpWindows.FourierIntegralBound
theorem _root_.solution (t : ℝ) (ht : 0 ≤ t) (N : ℕ) : (1 + t) ^ N ≤ 2 ^ N * (1 + t ^ N) :=
  _root_.UpperTheory.Reformulated.B.OneAddPowLeTwoPowMul.main t ht N
end PositivityTheory.jumpWindows.FourierIntegralBound
