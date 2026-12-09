-- Prove2me | solution 1 for KPathInertiaSylvesterCore.thm2_exact_periodic_inertia_and_density_universal
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:23:47.147953+00:00
-- url     : https://prove2.me/submissions/9ec2ae8f-8ac1-474b-92a9-bdb8577cc805

import Theorems.hex_37.hex_cc.Thm_KPathInertiaSylvesterCore_nat_mul_pred_even

open KPathInertiaSylvesterCore

theorem solution (m : Nat) (hm : 1 ≤ m) :
    -- (a) Odd k = 2*m + 1, h = 2*m, L = 2*k*h:
    (let k := 2 * m + 1
     let h := 2 * m
     let L := 2 * k * h
     let nC := 2 * m * (m - 1)
     let nT := 2 * m * m
     (L - h) - h = L - 2 * h ∧
     nC + h = nT ∧
     4 * k * nT = h * L) ∧
    -- (b) Even k = 2*m, h = 2*m - 1, P = k*h:
    (let k := 2 * m
     let h := 2 * m - 1
     let P := k * h
     let nC := (m - 1) * (m - 2)
     let nT := m * (m - 1)
     (P - h) - (h - 1) = P - (2 * h - 1) ∧
     (2 ≤ m → nC + (h - 1) = nT) ∧
     (∃ r : Nat, nT = 2 * r) ∧
     4 * h * nT = (k - 2) * P) := by
  constructor
  · dsimp only
    refine ⟨?_, ?_, ?_⟩
    · have hle : 2 * (2 * m) ≤ 2 * (2 * m + 1) * (2 * m) := by
        have h1 : 1 ≤ 2 * m + 1 := by omega
        have h2 : 2 * 1 * (2 * m) ≤ 2 * (2 * m + 1) * (2 * m) :=
          Nat.mul_le_mul_right (2 * m) (Nat.mul_le_mul_left 2 h1)
        simpa using h2
      omega
    · cases m with
      | zero => omega
      | succ p =>
        change 2 * (p + 1) * p + 2 * (p + 1) = 2 * (p + 1) * (p + 1)
        have : 2 * (p + 1) * (p + 1) = 2 * (p + 1) * p + 2 * (p + 1) * 1 :=
          Nat.mul_add (2 * (p + 1)) p 1
        omega
    · have hL : 4 * (2 * m + 1) * (2 * m * m) = 8 * (m * m * (2 * m + 1)) := by
        calc
          4 * (2 * m + 1) * (2 * m * m)
              = 4 * ((2 * m + 1) * (2 * (m * m))) := by rw [Nat.mul_assoc, Nat.mul_assoc 2]
          _ = 4 * (2 * ((2 * m + 1) * (m * m))) := by rw [Nat.mul_left_comm (2 * m + 1) 2 (m * m)]
          _ = (4 * 2) * ((m * m) * (2 * m + 1)) := by rw [← Nat.mul_assoc, Nat.mul_comm (2 * m + 1) (m * m)]
          _ = 8 * (m * m * (2 * m + 1)) := rfl
      have hR : (2 * m) * (2 * (2 * m + 1) * (2 * m)) = 8 * (m * m * (2 * m + 1)) := by
        calc
          (2 * m) * (2 * (2 * m + 1) * (2 * m))
              = (2 * m) * ((2 * m) * (2 * (2 * m + 1))) := by rw [Nat.mul_comm (2 * (2 * m + 1)) (2 * m)]
          _ = ((2 * m) * (2 * m)) * (2 * (2 * m + 1)) := by rw [← Nat.mul_assoc]
          _ = (4 * (m * m)) * (2 * (2 * m + 1)) := by
              have h4 : (2 * m) * (2 * m) = 4 * (m * m) := by
                calc
                  (2 * m) * (2 * m) = 2 * (m * (2 * m)) := Nat.mul_assoc 2 m (2 * m)
                  _ = 2 * (2 * (m * m)) := by rw [Nat.mul_left_comm m 2 m]
                  _ = (2 * 2) * (m * m) := (Nat.mul_assoc 2 2 (m * m)).symm
                  _ = 4 * (m * m) := rfl
              rw [h4]
          _ = 4 * ((m * m) * (2 * (2 * m + 1))) := Nat.mul_assoc 4 (m * m) (2 * (2 * m + 1))
          _ = 4 * (2 * ((m * m) * (2 * m + 1))) := by rw [Nat.mul_left_comm (m * m) 2 (2 * m + 1)]
          _ = (4 * 2) * (m * m * (2 * m + 1)) := (Nat.mul_assoc 4 2 _).symm
          _ = 8 * (m * m * (2 * m + 1)) := rfl
      rw [hL, hR]
  · dsimp only
    refine ⟨?_, ?_, nat_mul_pred_even m, ?_⟩
    · have hle : 2 * (2 * m - 1) - 1 ≤ (2 * m) * (2 * m - 1) := by
        have h1 : 2 ≤ 2 * m := by omega
        have h2 : 2 * (2 * m - 1) ≤ (2 * m) * (2 * m - 1) :=
          Nat.mul_le_mul_right (2 * m - 1) h1
        omega
      omega
    · intro hm2
      cases m with
      | zero => omega
      | succ p =>
        cases p with
        | zero => omega
        | succ q =>
          change (q + 1) * q + (2 * (q + 2) - 2) = (q + 2) * (q + 1)
          have h1 : (q + 2) * (q + 1) = (q + 1) * q + (q + 1) * 2 := by
            rw [Nat.mul_comm (q + 2) (q + 1)]
            exact Nat.mul_add (q + 1) q 2
          omega
    · cases m with
      | zero => omega
      | succ p =>
        change 4 * (2 * p + 1) * ((p + 1) * p) = (2 * p) * ((2 * (p + 1)) * (2 * p + 1))
        calc
          4 * (2 * p + 1) * ((p + 1) * p)
              = 4 * ((p + 1) * p) * (2 * p + 1) := by
                rw [Nat.mul_assoc 4, Nat.mul_comm (2 * p + 1) ((p + 1) * p), ← Nat.mul_assoc]
          _ = ((2 * p) * (2 * (p + 1))) * (2 * p + 1) := by
                have h4 : 4 * ((p + 1) * p) = (2 * p) * (2 * (p + 1)) := by
                  calc
                    4 * ((p + 1) * p) = (2 * 2) * (p * (p + 1)) := by rw [Nat.mul_comm (p + 1) p]
                    _ = 2 * (2 * (p * (p + 1))) := Nat.mul_assoc 2 2 _
                    _ = 2 * (p * (2 * (p + 1))) := by rw [Nat.mul_left_comm 2 p (p + 1)]
                    _ = (2 * p) * (2 * (p + 1)) := (Nat.mul_assoc 2 p _).symm
                rw [h4]
          _ = (2 * p) * ((2 * (p + 1)) * (2 * p + 1)) := Nat.mul_assoc _ _ _
