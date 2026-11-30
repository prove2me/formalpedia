-- Prove2me | solution 1 for N4Code.palomar_thm3
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:49:45.811053+00:00
-- url     : https://prove2.me/submissions/91e5e40d-e362-420e-af76-25e61f3aa9e6

import Definitions.hex_f5.hex_42.Def_N4Code
import Definitions.hex_3c.hex_af.Def_N4Code_Solution
import Theorems.hex_6b.hex_f6.Thm_N4Code_universal_strict_better_of_not_class


set_option autoImplicit true

namespace N4Code
theorem _root_.solution (n : ℕ) (hn : n > 3) (C : N4Code.Code n)
    (hnot : ∀ C' : N4Code.Code n, N4Code.Equivalent C C' →
      ¬ (N4Code.IsLinear C' ∨ N4Code.ClassI C' ∨ N4Code.ClassII C')) :
    ∃ D : N4Code.Code n, N4Code.UniversalStrictBetter D C := by
  exact N4Code.universal_strict_better_of_not_class n hn C hnot
end N4Code
