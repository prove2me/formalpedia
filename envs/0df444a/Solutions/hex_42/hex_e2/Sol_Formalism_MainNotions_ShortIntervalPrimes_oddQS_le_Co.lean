-- Prove2me | solution 1 for Formalism.MainNotions.ShortIntervalPrimes.oddQS_le_Co
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:58:34.531462+00:00
-- url     : https://prove2.me/submissions/5d12bb6c-e082-471e-862d-1a57aefc6c2f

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
import Theorems.hex_d5.hex_31.Thm_Formalism_HC_Frame_ord_le_o_mul_two_pow
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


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
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (x : ℝ) (hx : Fm.x1 < x) (i : Fm.Ix x) :
    (oddQS (Fm.D x i) : ℝ) ≤ Fm.Co ^ 2 := by
  have h1 := Fm.o_le_Co x i hx
  have h2 := Fm.QS_le_Co x i hx
  generalize Fm.D x i = D at h1 h2 ⊢
  have hQ : D.host.QS ≠ 0 := D.host.QS_pos.ne'
  have h3 : 2 ^ D.R.e ∣ 2 ^ D.host.QS.factorization 2 := by
    apply pow_dvd_pow
    have := (Nat.prime_two.pow_dvd_iff_le_factorization hQ).1 D.host.tower_dvd
    omega
  have h4 : 2 ^ D.R.e * oddQS D ≤ D.host.QS := by
    calc 2 ^ D.R.e * oddQS D ≤ 2 ^ D.host.QS.factorization 2 * oddQS D :=
          Nat.mul_le_mul_right _ (Nat.le_of_dvd (by positivity) h3)
      _ = D.host.QS := Nat.ordProj_mul_ordCompl_eq_self _ 2
  have h5 : D.R.n ≤ D.R.o * 2 ^ D.R.e := D.R.toFrame.ord_le_o_mul_two_pow
  have h4' : (2 : ℝ) ^ D.R.e * oddQS D ≤ D.host.QS := by exact_mod_cast h4
  have h5' : (D.R.n : ℝ) ≤ D.R.o * 2 ^ D.R.e := by exact_mod_cast h5
  have hC : 0 ≤ Fm.Co := (Nat.cast_nonneg _).trans h1
  have hp : (0 : ℝ) < 2 ^ D.R.e := by positivity
  have h6 : (D.R.n : ℝ) ≤ Fm.Co * 2 ^ D.R.e := h5'.trans (mul_le_mul_of_nonneg_right h1 hp.le)
  have h7 : (2 : ℝ) ^ D.R.e * oddQS D ≤ 2 ^ D.R.e * Fm.Co ^ 2 := by
    calc _ ≤ Fm.Co * D.R.n := h4'.trans h2
      _ ≤ Fm.Co * (Fm.Co * 2 ^ D.R.e) := mul_le_mul_of_nonneg_left h6 hC
      _ = _ := by ring
  exact le_of_mul_le_mul_left h7 hp
end Formalism.MainNotions.ShortIntervalPrimes
