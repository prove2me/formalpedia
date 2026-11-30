-- Prove2me | solution 1 for N4Code.condition_optimalcode
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:49:35.550025+00:00
-- url     : https://prove2.me/submissions/ee0afdf4-5d16-4241-827c-3b3a9429d7d7

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Theorems.hex_8f.hex_0d.Thm_N4Code_equivalent_linear_of_no_universal_strict_better

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution (n : ℕ) (hn : n > 3)
    (hcond : ∀ C : Code n, ClassI C → count C 1 ≥ 3 →
      ∀ t : Fin n, C t = col1 →
        UniversalBetter (replaceColumn C t (argminType C)) C) :
    ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∀ C : Code n,
      OptimalAt C ε → ∃ C' : Code n, Equivalent C C' ∧ IsLinear C' := by
  intro ε hε0 hε1 C hOpt
  exact equivalent_linear_of_no_universal_strict_better n hn hcond C (by
    intro D hD
    have hgt : lambda D ε > lambda C ε := hD ε hε0 hε1
    have hge : lambda C ε ≥ lambda D ε := hOpt D
    linarith)
end N4Code
