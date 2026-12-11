-- Prove2me | solution 1 for FrechetJordanPetzMlsi.thm12_extremal_dominates_bulk_for_all_N_ge_3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:38:44.666577+00:00
-- url     : https://prove2.me/submissions/5b054c7b-1810-4e25-9702-12896d7b03a4

theorem solution (N : Int) (hN : N >= 3) :
    2 * (N - 2) * (N + 2) - N * N = N * N - 8 /\ N * N - 8 >= 1 := by
  have hN2 : N * N >= 9 := Int.mul_le_mul hN hN (by omega) (by omega)
  refine ⟨by grind, by omega⟩
