-- Prove2me | solution 1 for N4Code.gY1_or_gY4_or_gY5_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:33:49.231865+00:00
-- url     : https://prove2.me/submissions/c681aa6f-2d8d-4536-a880-939d72bf72a3

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (dO dP : Word n → ℕ) (t : Fin n) (y : Word n)
    (h1 : dO (flipBit t y) ≤ dO y + 1) (h2 : dO y ≤ dO (flipBit t y) + 1)
    (h3 : dP (flipBit t y) ≤ dP y + 1) (h4 : dP y ≤ dP (flipBit t y) + 1) :
    (gY1 dO dP t y ∨ gY4 dO dP t y ∨ gY5 dO dP t y) ↔
      dO y ≤ min (dP y) (dP (flipBit t y)) := by
  constructor
  · intro hy
    rcases hy with hy | hy | hy
    · rcases hy with hy | hy
      · rcases hy with ⟨ha, hb⟩
        exact le_min ha (le_trans ha (le_of_lt hb))
      · rcases hy with ⟨ha, hb, hc⟩
        exact le_min (le_trans ha hb) ha
    · rcases hy with ⟨ha, hb, hc⟩
      exact le_min (le_of_eq (hb.symm.trans ha.symm)) (le_of_eq hb.symm)
    · rcases hy with ⟨ha, hb, hc⟩
      exact le_min (le_of_lt (lt_of_lt_of_eq hc hb)) (le_of_eq ha.symm)
  · intro h
    have hdP : dO y ≤ dP y := (le_min_iff.mp h).1
    have hdPp : dO y ≤ dP (flipBit t y) := (le_min_iff.mp h).2
    by_cases hcmp : dP y < dP (flipBit t y)
    · exact Or.inl (Or.inl ⟨hdP, hcmp⟩)
    · have hdPp_le : dP (flipBit t y) ≤ dP y := le_of_not_gt hcmp
      by_cases hop : dO (flipBit t y) ≤ dP (flipBit t y)
      · exact Or.inl (Or.inr ⟨hdPp, hdPp_le, hop⟩)
      · have hop' : dP (flipBit t y) < dO (flipBit t y) := lt_of_not_ge hop
        by_cases heq : dP (flipBit t y) = dP y
        · have hdO_eq : dP (flipBit t y) = dO y := by omega
          exact Or.inr (Or.inl ⟨heq.symm, hdO_eq, by omega⟩)
        · have hdPp_lt : dP (flipBit t y) < dP y := lt_of_le_of_ne hdPp_le heq
          have hdO_eq : dP (flipBit t y) = dO y := by omega
          have hdOp_eq : dO (flipBit t y) = dP y := by omega
          exact Or.inr (Or.inr ⟨hdO_eq, hdOp_eq, by omega⟩)
end N4Code
