-- Prove2me | solution 1 for N4Code.lm_lift_equiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:48:00.213428+00:00
-- url     : https://prove2.me/submissions/9a1b9f2e-69a1-4141-932e-31a13b8e6874

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_38.hex_f7.Thm_N4Code_equivalent_trans


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} {C Ct : Code n} (hEq : Equivalent C Ct)
    (hres : ∃ C'' : Code n, Equivalent Ct C'' ∧ (IsLinear C'' ∨ ClassI C'' ∨ ClassII C'' ∨ ClassIII C'')) :
    ∃ C' : Code n, Equivalent C C' ∧ (IsLinear C' ∨ ClassI C' ∨ ClassII C' ∨ ClassIII C') := by
  rcases hres with ⟨C'', hEqCt, hIn⟩
  exact ⟨C'', equivalent_trans hEq hEqCt, hIn⟩
end N4Code
