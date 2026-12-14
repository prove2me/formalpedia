-- Prove2me | Definitions.hex_c7.hex_78.Def_WSubmissionThreeSumLightTernaryPairedPotentialBatchFinal
-- name    : WSubmissionThreeSumLightTernaryPairedPotentialBatchFinal
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T09:55:45.33526+00:00
-- url     : https://prove2.me/theorems/c7782e44-8822-5d4e-a3e5-57f0098a5305
-- title:
--   W module Submission.ThreeSum.LightTernaryPairedPotentialBatchFinal
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_0c.hex_61.Def_WSubmissionThreeSumLightTernaryPairedPotentialBatch
import Definitions.hex_6f.hex_6c.Def_WSubmissionThreeSumApspLangCalls
import Definitions.hex_e5.hex_c1.Def_WSubmissionThreeSumApspLangLibCopy
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

namespace ThreeSum.LightTernaryPairedPotentialBatch
open Light
open scoped BigOperators

theorem total_eq_of_reads (K base Λ H : ℕ) (μ ν : ℕ→ℤ) (hΛ : 1≤Λ)
    (hread : ∀ i<H, ∀ q<Λ^4, μ (base+i*Λ^4+q)=ν (base+i*Λ^4+q)) :
    total K base Λ μ H=total K base Λ ν H := by
  unfold total
  apply Finset.sum_congr rfl
  intro i hi
  unfold term LightTernaryPairedPotential.prefixSum
  apply Finset.sum_congr rfl
  intro j hj
  unfold LightTernaryPairedPotential.term
  congr 1
  funext q
  exact hread i (Finset.mem_range.mp hi) _ (LightTernaryPairedPolynomial.tensorIndex_lt
    (WeightEnumeration.digit_lt (by omega)) (WeightEnumeration.digit_lt (by omega))
    (WeightEnumeration.digit_lt (by omega)) (WeightEnumeration.digit_lt (by omega)))

theorem receipt_final {lim : Limits} {P : Program} {p d t K base Λ H cutoff : ℕ}
    {argv : List ℤ} {μ : ℕ→ℤ} (hΛ : 1≤Λ) (hend : base+H*Λ^4≤cutoff)
    (h : Meets lim P p d argv μ t
      (fun r ν => r=total K base Λ μ H ∧ Kept μ ν cutoff)) :
    Meets lim P p d argv μ t (fun r ν => r=total K base Λ ν H ∧ Kept μ ν cutoff) := by
  apply h.mono le_rfl
  rintro r ν ⟨hr,hkeep⟩
  refine ⟨hr.trans (total_eq_of_reads K base Λ H μ ν hΛ ?_),hkeep⟩
  intro i hi q hq
  apply Eq.symm
  apply hkeep
  have hh := Nat.mul_le_mul_right (Λ^4) (by omega : i+1≤H)
  nlinarith

end ThreeSum.LightTernaryPairedPotentialBatch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


