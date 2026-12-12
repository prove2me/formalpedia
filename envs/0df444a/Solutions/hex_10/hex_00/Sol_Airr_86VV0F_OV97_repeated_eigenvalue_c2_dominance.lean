-- Prove2me | solution 1 for Airr_86VV0F.OV97.repeated_eigenvalue_c2_dominance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:38:51.199251+00:00
-- url     : https://prove2.me/submissions/ca9c5a93-dbd0-4d6e-9876-8abdea5d4d73

import Definitions.hex_29.hex_3a.Def_OV97HermiteBiehlerPluckerAsymptotics_86VV0F
import Theorems.hex_1d.hex_b1.Thm_Airr_86VV0F_OV97_sq_nonneg

open Airr_86VV0F.OV97 Airr_86VV0F.OV97.GInt Airr_86VV0F OV97 GInt

theorem solution
    (α β c K4P q12 Usum Vsum : Int)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hc : 0 ≤ c) (hK : 0 ≤ K4P) (hq : 0 ≤ q12)
    (hU : 2 * K4P ≤ Usum) (hV : 2 * K4P ≤ Vsum) :
    let K4Y := (α - c) * (α - c) * ((β - c) * (β - c)) * K4P
    let C2Phi2 := (α - c) * (α - c) * (α + c) * (β * β + c * c) * Usum +
                  (β - c) * (β - c) * (β + c) * (α * α + c * c) * Vsum +
                  2 * (c * c) * q12 * ((α - β) * (α - β)) * (α + β)
    let excess := 2 * (c * c) * q12 * ((α - β) * (α - β)) * (α + β) +
                  4 * c * K4P * (β * ((α - c) * (α - c)) * (α + c) +
                                 α * ((β - c) * (β - c)) * (β + c))
    2 * (α + β + 2 * c) * K4Y + excess ≤ C2Phi2 ∧ 0 ≤ excess := by
  intro K4Y C2Phi2 excess
  have hA : 0 ≤ (α - c) * (α - c) * (α + c) * (β * β + c * c) :=
    Int.mul_nonneg (Int.mul_nonneg (sq_nonneg _) (by omega))
      (Int.add_nonneg (sq_nonneg β) (sq_nonneg c))
  have hB : 0 ≤ (β - c) * (β - c) * (β + c) * (α * α + c * c) :=
    Int.mul_nonneg (Int.mul_nonneg (sq_nonneg _) (by omega))
      (Int.add_nonneg (sq_nonneg α) (sq_nonneg c))
  have h1 := Int.mul_le_mul_of_nonneg_left hU hA
  have h2 := Int.mul_le_mul_of_nonneg_left hV hB
  have hβsq : β * β + c * c = (β - c) * (β - c) + 2 * β * c := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm c β, Int.mul_assoc 2 β c]; omega
  have hαsq : α * α + c * c = (α - c) * (α - c) + 2 * α * c := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm c α, Int.mul_assoc 2 α c]; omega
  have hexact :
      (α - c) * (α - c) * (α + c) * (β * β + c * c) * (2 * K4P) +
      (β - c) * (β - c) * (β + c) * (α * α + c * c) * (2 * K4P) =
      2 * (α + β + 2 * c) * K4Y +
      4 * c * K4P * (β * ((α - c) * (α - c)) * (α + c) +
                     α * ((β - c) * (β - c)) * (β + c)) := by
    rw [hβsq, hαsq]
    rw [Int.mul_add ((α - c) * (α - c) * (α + c)), Int.add_mul,
        Int.mul_add ((β - c) * (β - c) * (β + c)), Int.add_mul]
    have t1 : (α - c) * (α - c) * (α + c) * ((β - c) * (β - c)) * (2 * K4P) =
        2 * (α + c) * K4Y := by dsimp only [K4Y]; ac_rfl
    have t2 : (β - c) * (β - c) * (β + c) * ((α - c) * (α - c)) * (2 * K4P) =
        2 * (β + c) * K4Y := by dsimp only [K4Y]; ac_rfl
    have t3 : (α - c) * (α - c) * (α + c) * (2 * β * c) * (2 * K4P) =
        4 * c * K4P * (β * ((α - c) * (α - c)) * (α + c)) := by
      have : (2 : Int) * 2 = 4 := rfl; rw [← this]; ac_rfl
    have t4 : (β - c) * (β - c) * (β + c) * (2 * α * c) * (2 * K4P) =
        4 * c * K4P * (α * ((β - c) * (β - c)) * (β + c)) := by
      have : (2 : Int) * 2 = 4 := rfl; rw [← this]; ac_rfl
    have t5 : 2 * (α + c) * K4Y + 2 * (β + c) * K4Y = 2 * (α + β + 2 * c) * K4Y := by
      rw [← Int.add_mul]
      have : 2 * (α + c) + 2 * (β + c) = 2 * (α + β + 2 * c) := by omega
      rw [this]
    have t6 : 4 * c * K4P * (β * ((α - c) * (α - c)) * (α + c)) +
              4 * c * K4P * (α * ((β - c) * (β - c)) * (β + c)) =
              4 * c * K4P * (β * ((α - c) * (α - c)) * (α + c) +
                             α * ((β - c) * (β - c)) * (β + c)) := by
      rw [← Int.mul_add]
    rw [t1, t2, t3, t4]; omega
  constructor
  · omega
  · have e1 : 0 ≤ 2 * (c * c) * q12 * ((α - β) * (α - β)) * (α + β) :=
      Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by decide) (sq_nonneg c)) hq) (sq_nonneg _)) (by omega)
    have e2 : 0 ≤ 4 * c * K4P * (β * ((α - c) * (α - c)) * (α + c) +
                                 α * ((β - c) * (β - c)) * (β + c)) :=
      Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by decide) hc) hK)
        (Int.add_nonneg (Int.mul_nonneg (Int.mul_nonneg hβ (sq_nonneg _)) (by omega))
                        (Int.mul_nonneg (Int.mul_nonneg hα (sq_nonneg _)) (by omega)))
    exact Int.add_nonneg e1 e2
