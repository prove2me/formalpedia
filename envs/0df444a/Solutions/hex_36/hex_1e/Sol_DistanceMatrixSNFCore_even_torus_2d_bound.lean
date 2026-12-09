-- Prove2me | solution 1 for DistanceMatrixSNFCore.even_torus_2d_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:47:26.250579+00:00
-- url     : https://prove2.me/submissions/5ba9c906-f1b4-4db2-8ba3-b5dea0e99abe

theorem solution (s1 s2 : Nat) (h1 : s1 ≥ 2) (h2 : s2 ≥ 2) :
    s1 + s2 + 1 ≤ (2 * s1) * (2 * s2) := by
  have ha : 2 * s1 ≥ 4 := by omega
  have hb : 2 * s2 ≥ 4 := by omega
  have hc : (2 * s1) * (2 * s2) ≥ 4 * s2 := Nat.mul_le_mul_right (2 * s2) (by omega : 2 * s1 ≥ 2) |> fun h => by omega
  have hd : (2 * s1) * (2 * s2) ≥ 4 * s1 := Nat.mul_le_mul_left (2 * s1) (by omega : 2 * s2 ≥ 2) |> fun h => by omega
  omega
