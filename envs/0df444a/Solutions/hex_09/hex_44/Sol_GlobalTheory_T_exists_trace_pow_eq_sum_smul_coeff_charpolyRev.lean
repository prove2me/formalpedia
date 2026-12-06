-- Prove2me | solution 1 for GlobalTheory.T.exists_trace_pow_eq_sum_smul_coeff_charpolyRev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:00:17.80299+00:00
-- url     : https://prove2.me/submissions/d460ff49-a54c-4801-8281-c59e8686d02a

import Mathlib
import Definitions.hex_34.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TracePowEqSumSmulCoeffCharpolyRevPow
import Definitions.hex_4b.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumSumEqSumPair
import Definitions.hex_ff.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TracePowEqSumSmulCoeffCharpolyRevPowStatement
import Theorems.hex_51.hex_fd.Thm_GlobalTheory_trace_pow_eq_sum_smul_coeff_charpolyRev_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.GoodMetric.ChernSpan GlobalTheory.GoodMetric.PolyRep
open scoped Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ n : ℕ, 1 ≤ n → ∃ c : ℕ → ℝ, ∀ (S : Type) [CommRing S] [Algebra ℝ S] (N : ℕ) (L : Matrix (Fin N) (Fin N) S), ∑ k ∈ Finset.range (n + 1), c k • ((Matrix.charpolyRev (-L)) ^ k).coeff n = (L ^ n).trace := by
  first | exact @GlobalTheory.trace_pow_eq_sum_smul_coeff_charpolyRev_pow | exact GlobalTheory.trace_pow_eq_sum_smul_coeff_charpolyRev_pow | (intros; apply GlobalTheory.trace_pow_eq_sum_smul_coeff_charpolyRev_pow <;> assumption)
end _root_.GlobalTheory.T
