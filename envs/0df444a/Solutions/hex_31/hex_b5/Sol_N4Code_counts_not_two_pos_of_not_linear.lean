-- Prove2me | solution 1 for N4Code.counts_not_two_pos_of_not_linear
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:14:26.705201+00:00
-- url     : https://prove2.me/submissions/3e4ee60a-21ad-49ad-a1a1-bc98195f858a

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n)
    (htypes : ∀ t : Fin n, colVal (C t) = 3 ∨ colVal (C t) = 5 ∨ colVal (C t) = 6)
    (hnlin : ¬ IsLinear C) :
    ¬ ((count C 3 > 0 ∧ count C 5 > 0) ∨ (count C 3 > 0 ∧ count C 6 > 0) ∨
      (count C 5 > 0 ∧ count C 6 > 0)) := by
  intro h2
  apply hnlin
  constructor
  · intro t
    rcases htypes t with hv3 | hv5 | hv6
    · right; left; exact hv3
    · right; right; left; exact hv5
    · right; right; right; exact hv6
  · exact h2
end N4Code
