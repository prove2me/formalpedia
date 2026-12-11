-- Prove2me | solution 1 for QuantumEpigenetics.T02_trace_preservation_d3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:59:11.025123+00:00
-- url     : https://prove2.me/submissions/6df0953c-ea7b-4910-bb86-938ea75aad1a

theorem solution (p1 p2 p3 : Int) (hsum : p1 + p2 + p3 = 1) :
    let tr2 := p1 * p1 + p2 * p2 + p3 * p3
    (p1 * p1 - tr2 * p1) + (p2 * p2 - tr2 * p2) + (p3 * p3 - tr2 * p3) = 0 := by
  dsimp only
  have h1 : (p1 * p1 - (p1 * p1 + p2 * p2 + p3 * p3) * p1)
      + (p2 * p2 - (p1 * p1 + p2 * p2 + p3 * p3) * p2)
      + (p3 * p3 - (p1 * p1 + p2 * p2 + p3 * p3) * p3)
      = (p1 * p1 + p2 * p2 + p3 * p3) * (1 - (p1 + p2 + p3)) := by
    rw [Int.mul_sub, Int.mul_add, Int.mul_add, Int.mul_one]
    omega
  rw [h1, hsum]
  omega
