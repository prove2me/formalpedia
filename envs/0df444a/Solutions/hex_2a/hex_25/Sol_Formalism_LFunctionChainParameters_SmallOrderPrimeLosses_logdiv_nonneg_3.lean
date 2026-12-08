-- Prove2me | solution 3 for Formalism.LFunctionChainParameters.SmallOrderPrimeLosses.logdiv_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:42:26.709939+00:00
-- url     : https://prove2.me/submissions/b803a9e6-47ab-48b5-a285-fbc7a30d20df

import Definitions.hex_d1.hex_76.Def_Formalism_SizeWindowBrackets_PrimeClassLossHypothesesSatisfiable
import Definitions.hex_76.hex_2f.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_OneLeThresholdMulPowers
import Definitions.hex_37.hex_12.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_DiscriminantSettingSatisfied
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.LFunctionChainParameters Formalism.LFunctionChainParameters.SmallOrderPrimeLosses
open Finset Classical
open Formalism.LFunctionChainParameters.DeficitSplitLemmas Formalism.LFunctionChainParameters.LErr Formalism.LFunctionChainParameters.PrimeWindowSizeBounds
theorem solution (p : ℕ) : 0 ≤ Real.log (p : ℝ) / (p : ℝ) := by
  try intros
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | nlinarith
  | (simp_all; first | positivity | linarith | omega | norm_num | nlinarith)
  | grind
