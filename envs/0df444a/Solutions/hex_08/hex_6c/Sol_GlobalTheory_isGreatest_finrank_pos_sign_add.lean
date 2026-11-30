-- Prove2me | solution 1 for GlobalTheory.isGreatest_finrank_pos_sign_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T17:50:05.167471+00:00
-- url     : https://prove2.me/submissions/96fbd42d-428a-4a75-a8de-8ff2030ce950

import Mathlib
import Definitions.hex_e0.hex_49.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_L2OpNormConjTransposeExpMulSignMulExpSubLe
import Theorems.hex_a5.hex_dd.Thm_GlobalTheory_re_dotProduct_diagonal_add_pos_of_support
import Theorems.hex_16.hex_13.Thm_GlobalTheory_re_dotProduct_diagonal_add_neg_of_support
import Theorems.hex_f0.hex_ab.Thm_GlobalTheory_finrank_le_card_of_eq_zero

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
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
namespace GlobalTheory
theorem _root_.solution {j : n → ℂ} (hj : ∀ k, j k = 1 ∨ j k = -1)
    {E : Matrix n n ℂ} (hE : ‖E‖ < 1) :
    IsGreatest {d : ℕ | ∃ W : Submodule ℂ (n → ℂ), Module.finrank ℂ W = d ∧
        ∀ x ∈ W, x ≠ 0 → 0 < (x ⬝ᵥ (diagonal j + E) *ᵥ star x).re}
      (Finset.univ.filter fun k => j k = 1).card := by
  refine ⟨⟨Pi.spanSubset ℂ {k | j k = 1}, ?_, fun x hx hx0 => ?_⟩, ?_⟩
  · rw [Pi.dim_spanSubset, Set.ncard_eq_toFinset_card']
    simp
  · refine re_dotProduct_diagonal_add_pos_of_support hE hx0 fun k hk => ?_
    by_contra h
    exact hk (Pi.mem_spanSubset_iff.1 hx k h)
  · rintro d ⟨W, rfl, hW⟩
    refine finrank_le_card_of_eq_zero _ W fun x hx h0 => ?_
    by_contra hx0
    refine (hW x hx hx0).not_gt (re_dotProduct_diagonal_add_neg_of_support hE hx0 fun k hk => ?_)
    exact (hj k).resolve_left fun h => hk (h0 k (by simpa using h))
end GlobalTheory
