-- Prove2me | solution 1 for SchurMultiplierRicci.parallelepiped_universal_edge_symmetry
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:06:21.758495+00:00
-- url     : https://prove2.me/submissions/ced3431e-ed75-42c6-8570-beccf85930de

theorem solution (si sj : Int)
    (hi : si = 0 ∨ si = 1) (hj : sj = 0 ∨ sj = 1) :
    -(1 - 2 * si) * (si - sj) = (1 - 2 * sj) * (si - sj) ∧
    (1 - 2 * sj) * (si - sj) = (si - sj) * (si - sj) := by
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> decide
