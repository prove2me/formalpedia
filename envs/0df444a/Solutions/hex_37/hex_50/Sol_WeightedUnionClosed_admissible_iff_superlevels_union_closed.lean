-- Prove2me | solution 1 for WeightedUnionClosed.admissible_iff_superlevels_union_closed
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:39:19.513511+00:00
-- url     : https://prove2.me/submissions/066fe734-854d-4719-9aa1-30de7bc4945d

import Definitions.hex_73.hex_32.Def_WeightedUnionClosedCore_9CASZE

open WeightedUnionClosed

theorem solution {α : Type} (J : JoinSemilattice α) (w : α → Nat) :
    IsAdmissible J w ↔ ∀ t : Nat, 1 ≤ t → IsUnionClosed J (superlevel w t) := by
  constructor
  · intro hadm t _ a b ha hb
    have hmin : t ≤ min (w a) (w b) := by
      unfold superlevel at ha hb
      omega
    exact Nat.le_trans hmin (hadm a b)
  · intro hsup a b
    by_cases h0 : min (w a) (w b) = 0
    · rw [h0]; exact Nat.zero_le _
    · have ht : 1 ≤ min (w a) (w b) := by omega
      have ha : superlevel w (min (w a) (w b)) a := by unfold superlevel; omega
      have hb : superlevel w (min (w a) (w b)) b := by unfold superlevel; omega
      exact hsup (min (w a) (w b)) ht a b ha hb
