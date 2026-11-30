-- Prove2me | solution 1 for Formalism.HadamardInequality.P.epow_succ_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:59:20.057056+00:00
-- url     : https://prove2.me/submissions/b748b386-aef5-4898-a9e0-85c9145e391a

import Mathlib
import Definitions.hex_6a.hex_19.Def_Formalism_GelfandTransference_Statement
import Definitions.hex_9c.hex_d8.Def_Formalism_GelfandTransference_GelfandCentral
import Definitions.hex_d8.hex_4a.Def_Formalism_GelfandTransference_HadamardGelfand_Gelfand
import Definitions.hex_f4.hex_0d.Def_Formalism_GelfandTransference_HadamardGelfand_Highest

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open Formalism Formalism.HadamardInequality Formalism.HadamardInequality.P
variable {A : Type} [Ring A] {n : ℕ}
namespace Formalism.HadamardInequality.P
theorem _root_.solution (E : Fin n → Fin n → A) :
    ∀ (k : ℕ) (a b : Fin n), epow E (k + 1) a b = ∑ c, epow E k a c * E c b := by
  intro k
  induction k with
  | zero =>
    intro a b
    simp only [epow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq]
  | succ k ih =>
    intro a b
    rw [show epow E (k + 1 + 1) a b = ∑ c, E a c * epow E (k + 1) c b from rfl]
    conv_lhs => enter [2, c]; rw [ih c b, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [show epow E (k + 1) a d = ∑ c, E a c * epow E k c d from rfl, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun c _ => (mul_assoc _ _ _).symm)
end Formalism.HadamardInequality.P
