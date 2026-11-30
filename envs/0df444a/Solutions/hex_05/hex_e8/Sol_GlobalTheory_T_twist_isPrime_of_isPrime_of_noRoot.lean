-- Prove2me | solution 1 for GlobalTheory.T.twist_isPrime_of_isPrime_of_noRoot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:20:59.182872+00:00
-- url     : https://prove2.me/submissions/e4501452-bc38-4fb9-b7d7-2d1c55d26a82

import Mathlib
import Definitions.hex_5b.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwistIsPrime
import Mathlib
import Definitions.hex_32.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsHorizontalTwist
import Definitions.hex_16.hex_59.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwistIsPrimeStatement
import Theorems.hex_86.hex_cd.Thm_GlobalTheory_CompanionTheory_Ar_Tw_twist_isPrime


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo MeasureTheory GlobalTheory.CompanionTheory.Ar.Tw
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (p : ℕ) (W : Ideal (MRing ι)), W.IsPrime → NoRoot p W → (twist p W).IsPrime := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Tw.twist_isPrime | exact GlobalTheory.CompanionTheory.Ar.Tw.twist_isPrime | (intros; apply GlobalTheory.CompanionTheory.Ar.Tw.twist_isPrime <;> assumption)
end _root_.GlobalTheory.T
