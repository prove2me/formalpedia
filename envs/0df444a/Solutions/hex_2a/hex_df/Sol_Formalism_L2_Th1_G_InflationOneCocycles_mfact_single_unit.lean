-- Prove2me | solution 1 for Formalism.L2.Th1.G.InflationOneCocycles.mfact_single_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:21:08.946461+00:00
-- url     : https://prove2.me/submissions/4f0e3f9d-3fc5-44ea-bea7-b7234a0cac49

import Definitions.hex_d8.hex_84.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_StatementV
import Definitions.hex_28.hex_58.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_FinalC
import Definitions.hex_e7.hex_5e.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_CurveJetsUnramifiedHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.G
open Formalism.L2.Th1.C
open Formalism.L2.Th1.A (logSer expSer wpReg)
open Formalism.G (unitBall)
open Formalism.DworkPowerSeriesWeights (JetsIntegral jetPair mfact)
open Formalism.L2.Th1.G.InflationOneCocycles
namespace Formalism.L2.Th1.G.InflationOneCocycles
theorem _root_.solution (n : ℕ) : mfact (Finsupp.single () n) = n.factorial := by
  unfold mfact
  rw [Finsupp.prod_single_index]
  rfl
end Formalism.L2.Th1.G.InflationOneCocycles
