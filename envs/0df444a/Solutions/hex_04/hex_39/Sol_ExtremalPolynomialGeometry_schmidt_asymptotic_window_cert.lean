-- Prove2me | solution 1 for ExtremalPolynomialGeometry.schmidt_asymptotic_window_cert
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:40:01.789147+00:00
-- url     : https://prove2.me/submissions/ca0e5bdc-bf60-4832-aaeb-5ddf639761fc

import Definitions.hex_be.hex_64.Def_ExtremalPolynomialGeometry_8ATAFT

open ExtremalPolynomialGeometry

theorem solution
    (piN : Int) (hlo : 314 ≤ piN) (hhi : piN ≤ 315) :
    piN ^ 2 < 100000 ∧
    57600000000 < 6 * piN ^ 4 ∧
    (20 : Int) ^ 2 < 5 * 9 ^ 2 ∧
    (2 * 9) ^ 2 < 64 * 6 := by
  have hhi2 : piN ^ 2 ≤ 315 ^ 2 := by
    have : 315 ^ 2 - piN ^ 2 = (315 - piN) * (315 + piN) := by grind
    have := Int.mul_nonneg (by omega : 0 ≤ 315 - piN) (by omega : 0 ≤ 315 + piN)
    omega
  have hlo2 : 314 ^ 2 ≤ piN ^ 2 := by
    have : piN ^ 2 - 314 ^ 2 = (piN - 314) * (piN + 314) := by grind
    have := Int.mul_nonneg (by omega : 0 ≤ piN - 314) (by omega : 0 ≤ piN + 314)
    omega
  have hlo4 : 314 ^ 4 ≤ piN ^ 4 := by
    have : piN ^ 4 - 314 ^ 4 = (piN ^ 2 - 314 ^ 2) * (piN ^ 2 + 314 ^ 2) := by grind
    have := Int.mul_nonneg (by omega : 0 ≤ piN ^ 2 - 314 ^ 2) (by omega : 0 ≤ piN ^ 2 + 314 ^ 2)
    omega
  exact ⟨by omega, by omega, by decide, by decide⟩
