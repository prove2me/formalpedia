-- Prove2me | solution 1 for Formalism.MainNotions.ShortIntervalPrimes.lemma_two_two_family_of_count_and_zeros
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:12:30.12766+00:00
-- url     : https://prove2.me/submissions/d3d291fb-1be5-45cd-9952-8a8c3c772b7f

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
import Theorems.hex_89.hex_3e.Thm_Formalism_MainNotions_ShortIntervalPrimes_proposition_eleven_two_of_characters
import Theorems.hex_7b.hex_ec.Thm_Formalism_MainNotions_FamCore_exists_pt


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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory Filter Topology
namespace Formalism.MainNotions.ShortIntervalPrimes
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (h0 : 0 < eps) (h1 : eps < 1) (h6 : FamilySixthHypothesis Fm)
    (h7 : adm7F Fm) (h11 : ComplementTwoFamily Fm) : Conclusion2Family Fm := by
  obtain ⟨Cq, c, hCq, hc, h6⟩ := h6
  obtain ⟨C7, hC7, h7⟩ := h7
  obtain ⟨C11, hC11, h11⟩ := h11
  obtain ⟨y, hy, -, -, ⟨i⟩⟩ := Fm.toFamCore.exists_pt 2
  have hy1 : y > 1 := by linarith
  obtain ⟨C, x0, hC, hx0, h⟩ := proposition_eleven_two_of_characters h0 h1 hCq hc hC7 hC11 (Fm.D y i) (h6 y hy1 i)
    (h7 y hy1 i) (h11 y hy1 i)
  exact ⟨C, hC, x0, hx0, fun x hx j => h x hx _⟩
end Formalism.MainNotions.ShortIntervalPrimes
