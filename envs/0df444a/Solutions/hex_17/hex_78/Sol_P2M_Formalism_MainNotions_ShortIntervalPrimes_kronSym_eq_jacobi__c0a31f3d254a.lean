-- Prove2me | solution 1 for P2M_Formalism_MainNotions_ShortIntervalPrimes_kronSym_eq_jacobi__c0a31f3d254a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:00:32.540941+00:00
-- url     : https://prove2.me/submissions/86c61034-fb9f-4ba3-8940-9451c9958629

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
import Theorems.hex_5b.hex_a5.Thm_Formalism_MainNotions_ShortIntervalPrimes_kronecker_two_eq_chi_eight
import Theorems.hex_59.hex_14.Thm_Formalism_HermitianLattices_GL2a2_kronecker_odd
import Theorems.hex_4d.hex_a3.Thm_Formalism_HermitianLattices_GL2a2_kronecker_two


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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory Filter Topology DirichletCharacter
namespace Formalism.MainNotions.ShortIntervalPrimes
theorem _root_.solution (q n : ℕ) (hq : q % 4 = 3) (hn : n ≠ 0) :
    kronSym (-(q : ℤ)) n = jacobiSym (n : ℤ) q := by
  unfold kronSym
  set v := n.factorization 2 with hv
  set m := n / 2 ^ v with hm
  have hnm : 2 ^ v * m = n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have hodd : Odd m := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    exact Nat.not_dvd_ordCompl Nat.prime_two hn
  have e1 : jacobiSym (n : ℤ) q = jacobiSym 2 q ^ v * jacobiSym (m : ℤ) q := by
    rw [← hnm]; push_cast
    rw [jacobiSym.mul_left, jacobiSym.pow_left]
  rw [e1, Formalism.HermitianLattices.GL2a2.kronecker_odd q m hq hodd, kronecker_two_eq_chi_eight, Formalism.HermitianLattices.GL2a2.kronecker_two q hq, mul_comm]
end Formalism.MainNotions.ShortIntervalPrimes
