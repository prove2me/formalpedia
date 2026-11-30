-- Prove2me | solution 1 for Formalism.MainNotions.ShortIntervalPrimes.l21d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:19:54.028265+00:00
-- url     : https://prove2.me/submissions/874174cb-c0ea-41fc-846d-8bb75de6669b

import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_44.hex_be.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SmoothedRemainderRealIntegralFormula
import Definitions.hex_bb.hex_91.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_ExpNegLeDivPowFour
import Definitions.hex_0a.hex_c9.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_PrimesInProgressionCountLowerBound
import Definitions.hex_a4.hex_5c.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SmallPrimeFactorSumBound
import Definitions.hex_ae.hex_d4.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SmoothedRemainderRealHasDerivBound
import Definitions.hex_7d.hex_bf.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_PsiZeroIntegral
import Definitions.hex_d5.hex_dc.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_HasDerivAtLogSquareAntiderivative
import Definitions.hex_08.hex_b4.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_ShortIntervalImpliesProgressionsStatement
import Definitions.hex_6a.hex_61.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_CharacterEstimateOfHypothesis
import Definitions.hex_83.hex_fc.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_LipschitzWeightAndMinimum
import Definitions.hex_52.hex_df.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_PrimeCongruenceConditions
import Definitions.hex_cc.hex_9d.Def_Formalism_ZetaNonvanishing_GzLipschitz
import Definitions.hex_b4.hex_02.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_EqOfLeOfAbsNormEq
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_d0.hex_5f.Def_Formalism_SharpRestriction_GlobalSchurBounds_FirstClaimLemmaTwoFourOfLemmaTwoThree
import Theorems.hex_54.hex_85.Thm_Formalism_MainNotions_ShortIntervalPrimes_Br_Fc_lipW
import Theorems.hex_73.hex_38.Thm_Formalism_MainNotions_ShortIntervalPrimes_Br_log_form
import Theorems.hex_f4.hex_9f.Thm_Formalism_MainNotions_ShortIntervalPrimes_Br_norm_aChi_le
import Theorems.hex_b3.hex_fd.Thm_Formalism_MainNotions_ShortIntervalPrimes_Br_gChi_ne
import Theorems.hex_5f.hex_48.Thm_Formalism_MainNotions_ShortIntervalPrimes_Br_gChi_one
import Theorems.hex_a4.hex_4a.Thm_Formalism_MainNotions_ShortIntervalPrimes_Br_G_eq_Gz
import Theorems.hex_5d.hex_96.Thm_Formalism_LFunctionChainParameters_ThickSetMeanBounds_AN_lip_triv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ShortIntervalPrimes
open Finset Filter Topology ArithmeticFunction MeasureTheory Formalism.MainNotions.GlobalTheoryTheory
open Formalism.HermitianLattices.GL2PrimeSums (psum psumR Gchi Gone)
open Br
namespace Formalism.MainNotions.ShortIntervalPrimes
theorem _root_.solution {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (a : ℝ) (ha : 0 < a) (w1 w2 : ℝ) (h1 : 0 < w1)
    (h12 : w1 ≤ w2) :
    ‖(w2 : ℂ) * gChi χ (a / w2) - (w1 : ℂ) * gChi χ (a / w1)‖ ≤ 3 * a * Real.log (w2 / w1) := by
  by_cases hχ : χ = 1
  · have h := log_form (fun w : ℝ => w * Formalism.Gz (a / w)) a ha
      (fun w w' hw hw' => by
        rw [Real.norm_eq_abs]; exact Formalism.LFunctionChainParameters.ThickSetMeanBounds.AN.lip_triv a w w' ha hw hw') w1 w2 h1 h12
    rw [gChi_one hχ, gChi_one hχ, G_eq_Gz, G_eq_Gz, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_sub, Complex.norm_real]
    exact h
  · have h := log_form (fun w : ℝ => (w : ℂ) * Fc (aChi χ) (logDerivativeAtOne χ) (a / w)) a ha
      (fun w w' hw hw' => Fc_lipW (aChi χ) (norm_aChi_le χ) (logDerivativeAtOne χ) a w w' ha hw hw') w1 w2 h1 h12
    rw [gChi_ne hχ, gChi_ne hχ]
    exact h
end Formalism.MainNotions.ShortIntervalPrimes
