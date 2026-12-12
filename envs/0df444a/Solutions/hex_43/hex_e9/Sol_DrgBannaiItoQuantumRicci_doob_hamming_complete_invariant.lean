-- Prove2me | solution 1 for DrgBannaiItoQuantumRicci.doob_hamming_complete_invariant
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T08:58:40.59305+00:00
-- url     : https://prove2.me/submissions/75d0e6b5-9cba-4760-8341-ab9d973b8cd6


theorem solution (d v : Int) (_hd : d ≥ 2) (hv : v ≥ 16) :
    let k := 3 * d
    let a1 := (2 : Int)
    let c2 := (2 : Int)
    let f8 (x : Int) := 4 * (x * x - a1 * x) + (2 * k + a1) * c2 - 4 * k + 4 * c2
    f8 1 = 8 ∧ f8 2 = 12 ∧ f8 (-1) = 24 ∧ f8 (-2) = 44 ∧
    (a1 * v + 4) * c2 < f8 1 * v := by
  intros
  first
    | (exact Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg ‹_› ‹_›) ‹_›) ‹_›)
    | (exact Int.mul_nonneg (Int.mul_nonneg ‹_› ‹_›) ‹_›)
    | (exact Int.mul_nonneg ‹_› ‹_›)
    | grind
    | omega
