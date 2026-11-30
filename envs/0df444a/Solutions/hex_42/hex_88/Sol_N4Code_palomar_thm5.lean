-- Prove2me | solution 1 for N4Code.palomar_thm5
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:51:31.32789+00:00
-- url     : https://prove2.me/submissions/1b2efb55-6cf4-4fbc-8e60-090f5f932644

import Definitions.hex_f5.hex_42.Def_N4Code
import Definitions.hex_3c.hex_af.Def_N4Code_Solution
import Theorems.hex_99.hex_5d.Thm_N4Code_optimal_codes_small_n


set_option autoImplicit true

namespace N4Code
theorem _root_.solution (n : ℕ) (hn2 : 2 ≤ n) (hn8 : n ≤ 8) :
    (n ≠ 3 → ∀ C : N4Code.Code n,
      (∀ C' : N4Code.Code n, N4Code.Equivalent C C' → ¬ N4Code.IsLinear C') →
        ∃ D : N4Code.Code n, N4Code.UniversalStrictBetter D C) ∧
      (n = 3 → ∀ C : N4Code.Code 3,
        (∀ C' : N4Code.Code 3, N4Code.Equivalent C C' → ¬ N4Code.InOptimal3 C') →
          ∃ D : N4Code.Code 3, N4Code.UniversalStrictBetter D C) := by
  exact N4Code.optimal_codes_small_n n hn2 hn8
end N4Code
