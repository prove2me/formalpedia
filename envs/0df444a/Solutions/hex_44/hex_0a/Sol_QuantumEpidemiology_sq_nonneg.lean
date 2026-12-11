-- Prove2me | solution 1 for QuantumEpidemiology.sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:20:52.720557+00:00
-- url     : https://prove2.me/submissions/4e205465-c74c-4be4-8419-f6cabe8288e0

theorem solution (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n =>
    exact Int.natCast_nonneg (n * n)
  | negSucc n =>
    have h : Int.negSucc n * Int.negSucc n = ((n + 1) * (n + 1) : Nat) := rfl
    rw [h]
    exact Int.natCast_nonneg ((n + 1) * (n + 1))
