-- Prove2me | solution 1 for QuantumMorphogenesis.T15_xy_heisenberg_sum_diff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:21:19.078089+00:00
-- url     : https://prove2.me/submissions/a421ab52-e628-4521-9c29-5a5b9023ba84

theorem solution (cx cy w0 z0 : Int) :
    let a := cy * z0 - w0
    let b := w0 - cx * z0
    a + b = (cy - cx) * z0 ∧ b - a = 2 * w0 - (cx + cy) * z0 := by
  dsimp only
  refine ⟨?_, ?_⟩
  · simp only [Int.sub_mul]; omega
  · simp only [Int.add_mul]; omega
