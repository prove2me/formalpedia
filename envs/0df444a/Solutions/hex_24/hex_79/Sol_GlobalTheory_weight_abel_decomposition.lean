-- Prove2me | solution 1 for GlobalTheory.weight_abel_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:21:46.283988+00:00
-- url     : https://prove2.me/submissions/9feca980-4018-48a7-8f6e-0e34033f4c23

import Mathlib
import Definitions.hex_0b.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightAbelDecomposition
import Theorems.hex_fb.hex_23.Thm_GlobalTheory_abel_sum_Icc_one
import Theorems.hex_d7.hex_14.Thm_GlobalTheory_abel_sum_tail
import Theorems.hex_fe.hex_f4.Thm_GlobalTheory_sum_Icc_one_split

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexOrder Matrix
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    ∀ (N j : ℕ) (lam x : ℕ → ℝ), 1 ≤ j → j < N → -(∑ i ∈ Finset.Icc 1 N, lam i * x i) = (∑ i ∈ Finset.Ico 1 j, (lam i - lam (i + 1)) * -(∑ l ∈ Finset.Icc 1 i, x l)) + (lam j - lam (j + 1)) * -(∑ l ∈ Finset.Icc 1 j, x l) + (∑ i ∈ Finset.Ioo j N, (lam i - lam (i + 1)) * ∑ l ∈ Finset.Icc (i + 1) N, x l) - lam (j + 1) * ∑ l ∈ Finset.Icc 1 N, x l := by
  intro N j lam x hj hjN
  have hI : Finset.Ioo j N = Finset.Ico (j + 1) N := by
    ext i; simp only [Finset.mem_Ioo, Finset.mem_Ico]; omega
  rw [hI, sum_Icc_one_split (fun i => lam i * x i) j N hjN.le, sum_Icc_one_split x j N hjN.le,
    abel_sum_Icc_one lam x j hj, abel_sum_tail lam x j N hjN]
  simp only [mul_neg, Finset.sum_neg_distrib]
  ring
end GlobalTheory
