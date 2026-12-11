-- Prove2me | solution 1 for SpectralRankLambda2.paw_ten_amgm_bound_all_w
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:13:53.055387+00:00
-- url     : https://prove2.me/submissions/4ec68a51-2379-4740-b540-4bba377c9f43

import Definitions.hex_46.hex_16.Def_SpectralRankLambda2Sharp_9EFB35
import Theorems.hex_fa.hex_f3.Thm_SpectralRankLambda2_four_mul_le_sq_add

open SpectralRankLambda2

theorem solution
    (x z y1 y2 L : Nat)
    (hz : 1 ≤ z)
    (hD : L * L < y1 * y2)
    (hEq : x * (z * (y1 * y2 - L * L)) =
      L * L * (y1 * y2 - L * L) + z * (L * L * (y1 + y2) + 2 * L * (y1 * y2))) :
    10 * L ≤ x + z + y1 + y2 := by
  let P := y1 * y2
  let D := P - L * L
  have hDpos : 1 ≤ D := by omega
  have hPD : D + L * L = P := by omega
  -- Step 1: 2*L*z <= z*z + L*L
  have hAMz : 2 * (z * L) ≤ z * z + L * L := by
    have h4 := four_mul_le_sq_add z L
    have hexp : (z + L) * (z + L) = z * z + 2 * (z * L) + L * L := by
      simp only [Nat.add_mul, Nat.mul_add]
      have : L * z = z * L := Nat.mul_comm L z
      rw [this]; omega
    omega
  -- Step 2: 6*L*P <= (y1 + y2)*P + 8*L^3 via 4*P^3 >= (6*L*P - 8*L^3)^2
  have hCubic : 6 * L * P ≤ (y1 + y2) * P + 8 * (L * L * L) := by
    cases Nat.decLe (6 * L * P) (8 * (L * L * L)) with
    | isTrue hle => omega
    | isFalse hgt =>
      let R := 6 * L * P - 8 * (L * L * L)
      have hR : R + 8 * (L * L * L) = 6 * L * P := by omega
      -- Show R*R <= 4 * P * P * P via exact Int polynomial identity:
      -- 4*P^3 - (6*L*P - 8*L^3)^2 = 4*(P - L^2)*(P - 4*L^2)^2 >= 0!
      have hSqPoly : R * R ≤ 4 * (P * P * P) := by
        have hInt :
            (4 : Int) * (P : Int) * (P : Int) * (P : Int) -
              ((6 : Int) * (L : Int) * (P : Int) - 8 * (L : Int) * (L : Int) * (L : Int)) *
              ((6 : Int) * (L : Int) * (P : Int) - 8 * (L : Int) * (L : Int) * (L : Int)) =
            4 * ((P : Int) - (L : Int) * (L : Int)) *
              (((P : Int) - 4 * (L : Int) * (L : Int)) * ((P : Int) - 4 * (L : Int) * (L : Int))) := by
          have expandR :
              ((6 : Int) * (L : Int) * (P : Int) - 8 * (L : Int) * (L : Int) * (L : Int)) *
              ((6 : Int) * (L : Int) * (P : Int) - 8 * (L : Int) * (L : Int) * (L : Int)) =
              36 * ((L : Int) * (L : Int) * (P : Int) * (P : Int)) -
              96 * ((L : Int) * (L : Int) * (L : Int) * (L : Int) * (P : Int)) +
              64 * ((L : Int) * (L : Int) * (L : Int) * (L : Int) * (L : Int) * (L : Int)) := by
            simp only [Int.sub_mul, Int.mul_sub]
            have a1 : (6 : Int) * L * P * (6 * L * P) = 36 * (L * L * P * P) := by
              have : (6 : Int) * 6 = 36 := rfl
              calc (6 : Int) * L * P * (6 * L * P) = (6 * 6) * (L * L * P * P) := by ac_rfl
                _ = 36 * (L * L * P * P) := by rw [this]
            have a2 : (6 : Int) * L * P * (8 * L * L * L) = 48 * (L * L * L * L * P) := by
              have : (6 : Int) * 8 = 48 := rfl
              calc (6 : Int) * L * P * (8 * L * L * L) = (6 * 8) * (L * L * L * L * P) := by ac_rfl
                _ = 48 * (L * L * L * L * P) := by rw [this]
            have a3 : (8 : Int) * L * L * L * (6 * L * P) = 48 * (L * L * L * L * P) := by
              have : (8 : Int) * 6 = 48 := rfl
              calc (8 : Int) * L * L * L * (6 * L * P) = (8 * 6) * (L * L * L * L * P) := by ac_rfl
                _ = 48 * (L * L * L * L * P) := by rw [this]
            have a4 : (8 : Int) * L * L * L * (8 * L * L * L) = 64 * (L * L * L * L * L * L) := by
              have : (8 : Int) * 8 = 64 := rfl
              calc (8 : Int) * L * L * L * (8 * L * L * L) = (8 * 8) * (L * L * L * L * L * L) := by ac_rfl
                _ = 64 * (L * L * L * L * L * L) := by rw [this]
            rw [a1, a2, a3, a4]; omega
          have expandF :
              (4 : Int) * ((P : Int) - (L : Int) * (L : Int)) *
              (((P : Int) - 4 * (L : Int) * (L : Int)) * ((P : Int) - 4 * (L : Int) * (L : Int))) =
              4 * ((P : Int) * (P : Int) * (P : Int)) -
              36 * ((L : Int) * (L : Int) * (P : Int) * (P : Int)) +
              96 * ((L : Int) * (L : Int) * (L : Int) * (L : Int) * (P : Int)) -
              64 * ((L : Int) * (L : Int) * (L : Int) * (L : Int) * (L : Int) * (L : Int)) := by
            simp only [Int.sub_mul, Int.mul_sub]
            have b1 : (4 : Int) * P * (P * P) = 4 * (P * P * P) := by ac_rfl
            have b2 : (4 : Int) * P * (P * (4 * L * L)) = 16 * (L * L * P * P) := by
              have : (4 : Int) * 4 = 16 := rfl
              calc (4 : Int) * P * (P * (4 * L * L)) = (4 * 4) * (L * L * P * P) := by ac_rfl
                _ = 16 * (L * L * P * P) := by rw [this]
            have b3 : (4 : Int) * P * (4 * L * L * P) = 16 * (L * L * P * P) := by
              have : (4 : Int) * 4 = 16 := rfl
              calc (4 : Int) * P * (4 * L * L * P) = (4 * 4) * (L * L * P * P) := by ac_rfl
                _ = 16 * (L * L * P * P) := by rw [this]
            have b4 : (4 : Int) * P * (4 * L * L * (4 * L * L)) = 64 * (L * L * L * L * P) := by
              have : (4 : Int) * 4 * 4 = 64 := rfl
              calc (4 : Int) * P * (4 * L * L * (4 * L * L)) = (4 * 4 * 4) * (L * L * L * L * P) := by ac_rfl
                _ = 64 * (L * L * L * L * P) := by rw [this]
            have b5 : (4 : Int) * (L * L) * (P * P) = 4 * (L * L * P * P) := by ac_rfl
            have b6 : (4 : Int) * (L * L) * (P * (4 * L * L)) = 16 * (L * L * L * L * P) := by
              have : (4 : Int) * 4 = 16 := rfl
              calc (4 : Int) * (L * L) * (P * (4 * L * L)) = (4 * 4) * (L * L * L * L * P) := by ac_rfl
                _ = 16 * (L * L * L * L * P) := by rw [this]
            have b7 : (4 : Int) * (L * L) * (4 * L * L * P) = 16 * (L * L * L * L * P) := by
              have : (4 : Int) * 4 = 16 := rfl
              calc (4 : Int) * (L * L) * (4 * L * L * P) = (4 * 4) * (L * L * L * L * P) := by ac_rfl
                _ = 16 * (L * L * L * L * P) := by rw [this]
            have b8 : (4 : Int) * (L * L) * (4 * L * L * (4 * L * L)) = 64 * (L * L * L * L * L * L) := by
              have : (4 : Int) * 4 * 4 = 64 := rfl
              calc (4 : Int) * (L * L) * (4 * L * L * (4 * L * L)) = (4 * 4 * 4) * (L * L * L * L * L * L) := by ac_rfl
                _ = 64 * (L * L * L * L * L * L) := by rw [this]
            rw [b1, b2, b3, b4, b5, b6, b7, b8]; omega
          rw [expandR, expandF]
          have b0 : (4 : Int) * P * P * P = 4 * (P * P * P) := by ac_rfl
          rw [b0]; omega
        have hRHS_nn : (0 : Int) ≤ 4 * ((P : Int) - (L : Int) * (L : Int)) *
            (((P : Int) - 4 * (L : Int) * (L : Int)) * ((P : Int) - 4 * (L : Int) * (L : Int))) := by
          have h1 : (0 : Int) ≤ 4 * ((P : Int) - (L : Int) * (L : Int)) := by omega
          have h2 : (0 : Int) ≤ ((P : Int) - 4 * (L : Int) * (L : Int)) * ((P : Int) - 4 * (L : Int) * (L : Int)) := by
            cases Int.le_total 0 ((P : Int) - 4 * (L : Int) * (L : Int)) with
            | inl hp => exact Int.mul_nonneg hp hp
            | inr hn =>
              have hnn : (0 : Int) ≤ -((P : Int) - 4 * (L : Int) * (L : Int)) := by omega
              have hmul := Int.mul_nonneg hnn hnn
              rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at hmul
              exact hmul
          exact Int.mul_nonneg h1 h2
        have hCastR : (R : Int) = (6 : Int) * (L : Int) * (P : Int) - 8 * (L : Int) * (L : Int) * (L : Int) := by
          have h1 : ((R + 8 * (L * L * L) : Nat) : Int) = ((6 * L * P : Nat) : Int) := congrArg Nat.cast hR
          simp only [Int.natCast_add, Int.natCast_mul] at h1
          have h8 : ((8 : Nat) : Int) = 8 := rfl
          have h6 : ((6 : Nat) : Int) = 6 := rfl
          rw [h8, h6] at h1
          have h2 : (8 : Int) * ((L : Int) * (L : Int) * (L : Int)) = 8 * (L : Int) * (L : Int) * (L : Int) := by ac_rfl
          rw [h2] at h1
          omega
        have hRR : (R : Int) * (R : Int) ≤ (4 : Int) * (P : Int) * (P : Int) * (P : Int) := by
          rw [hCastR]; omega
        have hNat : ((R * R : Nat) : Int) ≤ ((4 * (P * P * P) : Nat) : Int) := by
          have c1 : ((R * R : Nat) : Int) = (R : Int) * (R : Int) := Int.natCast_mul R R
          have c2 : ((4 * (P * P * P) : Nat) : Int) = (4 : Int) * (P : Int) * (P : Int) * (P : Int) := by
            simp only [Int.natCast_mul]; ac_rfl
          rw [c1, c2]; exact hRR
        exact Int.ofNat_le.mp hNat
      have hSqY : 4 * (P * P * P) ≤ ((y1 + y2) * P) * ((y1 + y2) * P) := by
        have h4 := four_mul_le_sq_add y1 y2
        have hL : 4 * (P * P * P) = (4 * P) * (P * P) := by ac_rfl
        have hR2 : ((y1 + y2) * P) * ((y1 + y2) * P) = ((y1 + y2) * (y1 + y2)) * (P * P) := by ac_rfl
        rw [hL, hR2]
        exact Nat.mul_le_mul_right (P * P) h4
      have hRle : R ≤ (y1 + y2) * P := by
        cases Nat.decLe R ((y1 + y2) * P) with
        | isTrue h => exact h
        | isFalse h =>
          have hlt : (y1 + y2) * P < R := by omega
          have hlt2 : ((y1 + y2) * P) * ((y1 + y2) * P) < R * R := Nat.mul_lt_mul_of_lt_of_lt hlt hlt
          omega
      omega
  -- Step 3: Multiply hAMz by D and hCubic by z, then combine with hEq!
  have hM1 : 2 * L * (z * D) ≤ z * z * D + L * L * D := by
    have hL : 2 * L * (z * D) = D * (2 * (z * L)) := by ac_rfl
    have hR : z * z * D + L * L * D = D * (z * z + L * L) := by
      rw [Nat.mul_add]
      have a : D * (z * z) = z * z * D := by ac_rfl
      have b : D * (L * L) = L * L * D := by ac_rfl
      rw [a, b]
    rw [hL, hR]
    exact Nat.mul_le_mul_left D hAMz
  have hM2 : 8 * L * (z * D) ≤ z * ((y1 + y2) * D + L * L * (y1 + y2) + 2 * L * P) := by
    have hCore : 8 * L * D ≤ (y1 + y2) * D + L * L * (y1 + y2) + 2 * L * P := by
      have hYP : (y1 + y2) * D + L * L * (y1 + y2) = (y1 + y2) * P := by
        have h1 : L * L * (y1 + y2) = (y1 + y2) * (L * L) := Nat.mul_comm _ _
        rw [h1, ← Nat.mul_add, hPD]
      have h8D : 8 * L * D + 8 * (L * L * L) = 8 * L * P := by
        have h1 : 8 * (L * L * L) = (8 * L) * (L * L) := by ac_rfl
        rw [h1, ← Nat.mul_add, hPD]
      have h8P : 8 * L * P = 6 * L * P + 2 * L * P := by
        have h62 : 8 = 6 + 2 := rfl
        have : 8 * L * P = (6 + 2) * (L * P) := by rw [← h62]; ac_rfl
        rw [this, Nat.add_mul]; ac_rfl
      omega
    have hL : 8 * L * (z * D) = z * (8 * L * D) := by ac_rfl
    rw [hL]
    exact Nat.mul_le_mul_left z hCore
  have hTotal : z * D * (10 * L) ≤ z * D * (x + z + y1 + y2) := by
    have hLHS : z * D * (10 * L) = 2 * L * (z * D) + 8 * L * (z * D) := by
      have h10 : 10 * L = 2 * L + 8 * L := by omega
      rw [h10, Nat.mul_add]
      have a : z * D * (2 * L) = 2 * L * (z * D) := by ac_rfl
      have b : z * D * (8 * L) = 8 * L * (z * D) := by ac_rfl
      rw [a, b]
    have hRHS : z * D * (x + z + y1 + y2) =
        x * (z * D) + z * z * D + z * ((y1 + y2) * D) := by
      have hgp : x + z + y1 + y2 = x + z + (y1 + y2) := by omega
      rw [hgp, Nat.mul_add, Nat.mul_add]
      have a : z * D * x = x * (z * D) := by ac_rfl
      have b : z * D * z = z * z * D := by ac_rfl
      have c : z * D * (y1 + y2) = z * ((y1 + y2) * D) := by ac_rfl
      rw [a, b, c]
    have hEq' : x * (z * D) = L * L * D + z * (L * L * (y1 + y2) + 2 * L * P) := hEq
    have hZadd : z * ((y1 + y2) * D + L * L * (y1 + y2) + 2 * L * P) =
        z * ((y1 + y2) * D) + z * (L * L * (y1 + y2) + 2 * L * P) := by
      have hassoc : (y1 + y2) * D + L * L * (y1 + y2) + 2 * L * P =
          (y1 + y2) * D + (L * L * (y1 + y2) + 2 * L * P) := by omega
      rw [hassoc, Nat.mul_add]
    rw [hLHS, hRHS, hEq']
    rw [hZadd] at hM2
    omega
  exact Nat.le_of_mul_le_mul_left hTotal (Nat.mul_pos hz hDpos)
