-- Prove2me | solution 1 for GlobalTheory.T.exists_skew_integer_norm_coprime_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:51:16.088964+00:00
-- url     : https://prove2.me/submissions/e4861e9f-c958-405d-9ce1-6090e6b29246

import Mathlib
import Definitions.hex_df.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSkewIntegerNormCoprimePrime
import Definitions.hex_ec.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowersMulZero
import Definitions.hex_c1.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSkewIntegerNormCoprimePrimeStatement
import Theorems.hex_a0.hex_e6.Thm_GlobalTheory_RadCov_SkewUnit_exists_skew_norm_coprime


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.RadCov
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [StarRing E], Formalism.HermitianLatticesTheory.IsCMUnram E → ∀ (ι : Type) [Fintype ι] (φ : ι → E →+* ℂ), Function.Bijective (fun v => InfinitePlace.mk (φ v)) → ∀ p : ℕ, p.Prime → ∃ (δ : 𝓞 E) (N : ℕ), star (δ : E) = -(δ : E) ∧ ¬ p ∣ N ∧ ∏ v, ‖φ v (δ : E)‖ ^ 2 = N := by
  first | exact @GlobalTheory.RadCov.SkewUnit.exists_skew_norm_coprime | exact GlobalTheory.RadCov.SkewUnit.exists_skew_norm_coprime | (intros; apply GlobalTheory.RadCov.SkewUnit.exists_skew_norm_coprime <;> assumption)
end _root_.GlobalTheory.T
