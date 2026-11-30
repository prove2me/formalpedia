-- Prove2me | solution 1 for GlobalTheory.TranslateSpan.weight_diff_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:24:56.825506+00:00
-- url     : https://prove2.me/submissions/a10b6f8a-00dd-4848-b85f-0213533a7a70

import Mathlib
import Definitions.hex_0a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExponentialPolynomialCharSpan
import Theorems.hex_5b.hex_d3.Thm_GlobalTheory_TranslateSpan_natDegree_diff_le
import Theorems.hex_1d.hex_80.Thm_GlobalTheory_TranslateSpan_coeff_diff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.TranslateSpan
namespace GlobalTheory.TranslateSpan
theorem _root_.solution (a r : ℂ) (p : ℂ[X]) (hp : p ≠ 0) : weight (diff a a r p) < weight p := by
  have h1 := natDegree_diff_le a a r p
  have h2 := coeff_diff a a r p
  rw [sub_self, zero_mul] at h2
  unfold weight
  rw [if_neg hp]
  split_ifs with h
  · omega
  · have : (diff a a r p).natDegree ≠ p.natDegree := by
      intro e
      rw [← e, coeff_natDegree, leadingCoeff_eq_zero] at h2
      exact h h2
    omega
end GlobalTheory.TranslateSpan
