-- Prove2me | solution 1 for Formalism.MainNotions.ShortIntervalPrimes.lemma_two_four_family_of_chebyshev_Q4_means
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:26:45.083155+00:00
-- url     : https://prove2.me/submissions/4502f4e9-9b71-4384-8f2c-9a12bc1bee33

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
import Theorems.hex_a6.hex_0a.Thm_Formalism_MainNotions_ShortIntervalPrimes_fam_eps
import Theorems.hex_6e.hex_3b.Thm_Formalism_MainNotions_ShortIntervalPrimes_lemma_two_four_family_of_Q4_mean_square
import Theorems.hex_2f.hex_1a.Thm_Formalism_MainNotions_ShortIntervalPrimes_second_bound_of_chebyshev_and_means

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
namespace Formalism.MainNotions.ShortIntervalPrimes
theorem _root_.solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (h1 : familyUnitInput Fm) (h8 : FamilyTemperatureAsymptotic Fm)
    (hmu : ∃ C' c' : ℝ, 0 < C' ∧ 0 < c' ∧ ∃ x0 : ℝ, ∀ x ≥ x0, MuBound x eps C' c') : SlopeLemmaFamily Fm := by
  by_cases hE : ∃ x > 1, Nonempty (Fm.Ix x)
  · obtain ⟨xx, hxx, ⟨ii⟩⟩ := hE
    obtain ⟨c1, -, hch⟩ := h1
    obtain ⟨C', c', hC', hc', xm, hm⟩ := hmu
    obtain ⟨C, x0, hC, hx0, h⟩ := second_bound_of_chebyshev_and_means eps C' c' (fam_eps Fm).1 (fam_eps Fm).2 hC' hc' _ c1 (hch xx hxx ii)
    exact lemma_two_four_family_of_Q4_mean_square (fam_eps Fm).1 (fam_eps Fm).2 Fm h8 ⟨C, hC, max x0 xm, lt_of_lt_of_le hx0 (le_max_left _ _),
      fun x hx _ => h x ((le_max_left _ _).trans hx) (hm x ((le_max_right _ _).trans hx))⟩
  · exact ⟨1, one_pos, 2, by norm_num, fun x hx i => absurd ⟨x, by linarith, ⟨i⟩⟩ hE⟩
end Formalism.MainNotions.ShortIntervalPrimes
