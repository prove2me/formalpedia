-- Prove2me | solution 1 for SensitivityLocalNumeric.old_le_riseTop
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:56:39.204063+00:00
-- url     : https://prove2.me/submissions/68a69b3d-b97f-4faa-bd9e-f68007e3b0a0

import Definitions.hex_ae.hex_e6.Def_Sensitivity214439_Phase0_Solutions_LocalNumericRecurrence
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Range
import Mathlib.Tactic

namespace SensitivityLocalNumeric
end SensitivityLocalNumeric


/-!
Finite local recurrence evaluator at the exact literal profiles. Heights are
one greater than the source's exact ranks, with zero denoting no accepted rank.
All ordered target pairs and all guard lists of length at most two are covered.
These definitions describe numeric certificates; semantic cost soundness is
provided separately by the event-set lemmas.
-/
open SensitivityLocalNumeric


theorem _root_.solution (r : Recipe) (c : Fin 12) (rest : ℕ) (s : State) (old : ℕ)
    (htop : riseTop r c rest s old < 12) : old ≤ riseTop r c rest s old  := by
  unfold riseTop at htop ⊢
  cases h : (((List.range 12).drop old).find? fun rank =>
      decide (¬ accepts r c (rest + weight r c (rank + 1)) s.left s.right)) with
  | none => rw [h] at htop; simp at htop
  | some x =>
    simp only [Option.getD_some]
    have hx := List.mem_of_find?_eq_some h
    rw [List.range_eq_range', List.drop_range'] at hx
    simp only [List.mem_range'_1] at hx
    omega


