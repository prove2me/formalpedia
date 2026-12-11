-- Prove2me | solution 1 for Airr_9X9R25.hyp_ten_bipartite_parity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:34:01.550354+00:00
-- url     : https://prove2.me/submissions/04163b63-24a4-4dd5-834c-47ef13a821ae

theorem solution (w1 w2 : Nat) (hw : w2 = w1 + 1 ∨ w1 = w2 + 1) :
    w1 % 2 ≠ w2 % 2 := by
  rcases hw with rfl | rfl <;> omega
