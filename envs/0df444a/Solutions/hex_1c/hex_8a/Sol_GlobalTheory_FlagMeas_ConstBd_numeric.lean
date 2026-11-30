-- Prove2me | solution 1 for GlobalTheory.FlagMeas.ConstBd.numeric
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:57:33.178127+00:00
-- url     : https://prove2.me/submissions/6ac12f99-057d-40aa-b787-0ebb46e90e13

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_f2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SqSumEqSumSqAddTwoMulSumLt
import Definitions.hex_b0.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ZetaProdSphereVolumeBounds
import Definitions.hex_f8.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NegLogProdLValEtaLeAndPosStatement
import Definitions.hex_60.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RootDiscrGeThreeHalvesOfIsTotallyComplexStatement
import Definitions.hex_26.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DedekindZetaResidueLeSixteenLogRootDiscrPowStatement
import Definitions.hex_74.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LogUnitarySphereVolumeProductRatioLeLargeRankStatement
import Definitions.hex_03.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitarySphereVolumeProductRatioAndInvBoundsStatement
import Definitions.hex_d8.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneLeDedekindZetaRealValueAndLeZetaPowStatement
import Definitions.hex_4e.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagExplicitConstantLeExpNegHalf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open GlobalTheory GlobalTheory.FlagMeas
open GlobalTheory.FlagMeas.ConstBd
namespace GlobalTheory.FlagMeas.ConstBd
theorem _root_.solution (N s L c : ℝ) (hs : 100 ≤ s) (hN : N = s * s) (hL : 15 ≤ L) (hc0 : 0 ≤ c) (hc : c ≤ 2) :
    N / 3 + (c - (N - 2 * s) * (L - (c + 1)) + 3.49 + s / 2 * (L / 2)) + 2 * (3 + N) + 2 + 1 ≤
      -(1 / 2 * N * L) := by
  have h1 : 100 * s ≤ N := by nlinarith
  have h2 : (N - 2 * s) * (c + 1) ≤ N * 3 := mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have h3 : 100 * s * L ≤ N * L := mul_le_mul_of_nonneg_right h1 (by linarith)
  have h4 : N * 15 ≤ N * L := mul_le_mul_of_nonneg_left hL (by linarith)
  nlinarith
end GlobalTheory.FlagMeas.ConstBd
