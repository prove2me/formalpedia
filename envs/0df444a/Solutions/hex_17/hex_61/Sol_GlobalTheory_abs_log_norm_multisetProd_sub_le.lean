-- Prove2me | solution 1 for GlobalTheory.abs_log_norm_multisetProd_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:41:05.964846+00:00
-- url     : https://prove2.me/submissions/a91fa92c-d172-4c4a-9758-4ff7c5cdd32d

import Mathlib
import Definitions.hex_e0.hex_49.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_L2OpNormConjTransposeExpMulSignMulExpSubLe
import Theorems.hex_3f.hex_78.Thm_GlobalTheory_abs_log_norm_sub_re_sub_one_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (s : Multiset ℂ) {t : ℝ} (ht : t < 1)
    (hs : ∀ μ ∈ s, ‖μ - 1‖ ≤ t) :
    s.prod ≠ 0 ∧ |Real.log ‖s.prod‖ - (s.sum - s.card).re| ≤
      s.card * (t ^ 2 / (2 * (1 - t))) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    obtain ⟨h0, h1⟩ := ih fun μ hμ => hs μ (Multiset.mem_cons_of_mem hμ)
    obtain ⟨h2, h3⟩ := abs_log_norm_sub_re_sub_one_le (hs a (Multiset.mem_cons_self a s)) ht
    refine ⟨by simp [h0, h2], ?_⟩
    rw [Multiset.prod_cons, Multiset.sum_cons, Multiset.card_cons, norm_mul,
      Real.log_mul (norm_ne_zero_iff.2 h2) (norm_ne_zero_iff.2 h0)]
    have : Real.log ‖a‖ + Real.log ‖s.prod‖ - (a + s.sum - ((s.card + 1 : ℕ) : ℂ)).re =
        (Real.log ‖a‖ - (a - 1).re) + (Real.log ‖s.prod‖ - (s.sum - s.card).re) := by
      simp only [Complex.sub_re, Complex.add_re, Nat.cast_add, Nat.cast_one, Complex.one_re]
      ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    push_cast
    linarith
end GlobalTheory
