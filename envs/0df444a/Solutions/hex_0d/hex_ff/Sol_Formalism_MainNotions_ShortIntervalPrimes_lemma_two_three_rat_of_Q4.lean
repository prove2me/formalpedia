-- Prove2me | solution 1 for Formalism.MainNotions.ShortIntervalPrimes.lemma_two_three_rat_of_Q4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:00:50.592571+00:00
-- url     : https://prove2.me/submissions/8f20723f-40e2-4703-9998-6a0f17f85e7a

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
import Theorems.hex_ca.hex_38.Thm_Formalism_MainNotions_ShortIntervalPrimes_Bmod_ge
import Theorems.hex_ad.hex_5c.Thm_Formalism_MainNotions_ShortIntervalPrimes_lemma_two_three_first_Li_lower_bound
import Theorems.hex_59.hex_9b.Thm_Formalism_MainNotions_ShortIntervalPrimes_lemma_two_three_second_of_Q4
import Theorems.hex_cf.hex_73.Thm_Formalism_MainNotions_ShortIntervalPrimes_deg2Bound_rat
import Theorems.hex_29.hex_40.Thm_Formalism_MainNotions_ShortIntervalPrimes_grBound_rat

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
open Br
local notation "OQ" => NumberField.RingOfIntegers ℚ
namespace Formalism.MainNotions.ShortIntervalPrimes
theorem _root_.solution (C0 Cr cr cQ : ℝ) (hC0 : 0 < C0) (hCr : 0 < Cr) (hcr : 0 < cr) (hcQ : 0 < cQ) :
    ∃ C0' c2 : ℝ, 0 < C0' ∧ 0 < c2 ∧
      ∀ Comparison₂, SiegelZeroExceptionalCharacter ℚ Comparison₂ C0 Cr cr cQ → ShortIntervalLowerBound ℚ cQ C0' Cr cr (1 / 100) c2 := by
  obtain ⟨C0', c, h0, hc, hii⟩ := lemma_two_three_second_of_Q4 C0 Cr cr cQ hC0 hCr hcr hcQ
  refine ⟨max C0' (max 60 (2 / cQ)), c, by positivity, hc, ?_⟩
  intro Comparison₂ hQ qq hqq X hX
  have a1 : C0' ≤ max C0' (max 60 (2 / cQ)) := le_max_left _ _
  have a2 : 60 ≤ max C0' (max 60 (2 / cQ)) := (le_max_left _ _).trans (le_max_right _ _)
  have a3 : 2 / cQ ≤ max C0' (max 60 (2 / cQ)) := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨fun be th hth hb1 hb2 hb3 => lemma_two_three_first_Li_lower_bound hcQ a2 a3 hqq hX be th hth hb1 hb2 hb3, ?_⟩
  have hB := Bmod_ge hqq
  exact hii ℚ Comparison₂ hQ grBound_rat deg2Bound_rat qq hqq X
    ((Real.rpow_le_rpow_of_exponent_le (by linarith) a1).trans hX)
end Formalism.MainNotions.ShortIntervalPrimes
