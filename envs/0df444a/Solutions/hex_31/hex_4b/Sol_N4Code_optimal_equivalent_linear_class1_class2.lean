-- Prove2me | solution 1 for N4Code.optimal_equivalent_linear_class1_class2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:48:59.782872+00:00
-- url     : https://prove2.me/submissions/65329651-20ee-4206-a5d4-82654e1c9a5a

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Theorems.hex_51.hex_dc.Thm_N4Code_equivalent_class_of_no_universal_strict_better

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution (n : ℕ) (hn : n > 3) :
    ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∀ C : Code n,
      OptimalAt C ε →
        ∃ C' : Code n, Equivalent C C' ∧
          (IsLinear C' ∨ ClassI C' ∨ ClassII C') := by
  intro ε hε0 hε1 C hOpt
  exact equivalent_class_of_no_universal_strict_better n hn C (by
    intro D hD
    have hgt : lambda D ε > lambda C ε := hD ε hε0 hε1
    have hge : lambda C ε ≥ lambda D ε := hOpt D
    linarith)
end N4Code
