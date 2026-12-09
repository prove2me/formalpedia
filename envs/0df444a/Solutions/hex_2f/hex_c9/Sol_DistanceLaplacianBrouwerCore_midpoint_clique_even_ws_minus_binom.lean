-- Prove2me | solution 1 for DistanceLaplacianBrouwerCore.midpoint_clique_even_ws_minus_binom
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T16:03:31.269008+00:00
-- url     : https://prove2.me/submissions/1baa6b85-15aa-4e9c-b10e-f78e5556ba75

import Definitions.hex_5c.hex_c9.Def_DistanceLaplacianBrouwerCore_9JRBJD

open DistanceLaplacianBrouwerCore

theorem solution (p h : Nat) (hh : 1 ≤ h) :
    2 * (p * p * p - p) + 6 * p * p * (p + 2 * h + 1) + 6 * p =
    (2 * p) * (2 * p + 1) * (2 * p + 2) + 6 * (2 * h - 1) * (p * p) := by
  have hp : p ≤ p * p * p := by
    cases p with
    | zero => simp
    | succ k =>
      have h1 : 1 ≤ (k + 1) * (k + 1) := Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos k)
      calc k + 1 = (k + 1) * 1 := (Nat.mul_one _).symm
        _ ≤ (k + 1) * ((k + 1) * (k + 1)) := Nat.mul_le_mul_left _ h1
        _ = (k + 1) * (k + 1) * (k + 1) := (Nat.mul_assoc _ _ _).symm
  obtain ⟨h', rfl⟩ := Nat.exists_eq_add_of_le hh
  have hsub : 2 * (1 + h') - 1 = 2 * h' + 1 := by omega
  rw [hsub]
  have hp3 : 2 * (p * p * p - p) + 2 * p = 2 * (p * p * p) := by omega
  have hl1 : 2 * (p * p * p - p) + 6 * p * p * (p + 2 * (1 + h') + 1) + 6 * p =
      (2 * (p * p * p - p) + 2 * p) + 6 * (p * p) * (p + 2 * h' + 3) + 4 * p := by
    have harg : p + 2 * (1 + h') + 1 = p + 2 * h' + 3 := by omega
    rw [harg, Nat.mul_assoc 6 p p]
    omega
  rw [hl1, hp3]
  have hL : 2 * (p * p * p) + 6 * (p * p) * (p + 2 * h' + 3) + 4 * p =
      8 * (p * p * p) + 12 * ((p * p) * h') + 18 * (p * p) + 4 * p := by
    have h6 : 6 * (p * p) * (p + 2 * h' + 3) =
        6 * (p * p * p) + 12 * ((p * p) * h') + 18 * (p * p) := by
      have ha : 6 * (p * p) * (2 * h') = 12 * ((p * p) * h') := by
        calc 6 * (p * p) * (2 * h') = 6 * ((p * p) * (2 * h')) := Nat.mul_assoc _ _ _
          _ = 6 * (2 * ((p * p) * h')) := by rw [Nat.mul_left_comm (p * p) 2 h']
          _ = 12 * ((p * p) * h') := (Nat.mul_assoc 6 2 _).symm
      have hb : 6 * (p * p) * 3 = 18 * (p * p) := by
        calc 6 * (p * p) * 3 = 3 * (6 * (p * p)) := Nat.mul_comm _ _
          _ = 18 * (p * p) := (Nat.mul_assoc 3 6 _).symm
      have hc : 6 * (p * p) * p = 6 * (p * p * p) := Nat.mul_assoc 6 (p * p) p
      simp only [Nat.mul_add, ha, hb, hc]
    omega
  have hR : (2 * p) * (2 * p + 1) * (2 * p + 2) + 6 * (2 * h' + 1) * (p * p) =
      8 * (p * p * p) + 12 * ((p * p) * h') + 18 * (p * p) + 4 * p := by
    have h12 : (2 * p) * (2 * p + 1) = 4 * (p * p) + 2 * p := by
      have h2p : (2 * p) * (2 * p) = 4 * (p * p) := by
        calc (2 * p) * (2 * p) = 2 * (p * (2 * p)) := Nat.mul_assoc _ _ _
          _ = 2 * (2 * (p * p)) := by rw [Nat.mul_left_comm p 2 p]
          _ = 4 * (p * p) := (Nat.mul_assoc 2 2 _).symm
      simp only [Nat.mul_add, Nat.mul_one, h2p]
    have h123 : (2 * p) * (2 * p + 1) * (2 * p + 2) = 8 * (p * p * p) + 12 * (p * p) + 4 * p := by
      rw [h12]
      have ha : (4 * (p * p)) * (2 * p) = 8 * (p * p * p) := by
        calc 4 * (p * p) * (2 * p) = 4 * ((p * p) * (2 * p)) := Nat.mul_assoc _ _ _
          _ = 4 * (2 * ((p * p) * p)) := by rw [Nat.mul_left_comm (p * p) 2 p]
          _ = 8 * (p * p * p) := (Nat.mul_assoc 4 2 _).symm
      have hb : (4 * (p * p)) * 2 = 8 * (p * p) := by
        calc 4 * (p * p) * 2 = 2 * (4 * (p * p)) := Nat.mul_comm _ _
          _ = 8 * (p * p) := (Nat.mul_assoc 2 4 _).symm
      have hc : (2 * p) * (2 * p) = 4 * (p * p) := by
        calc (2 * p) * (2 * p) = 2 * (p * (2 * p)) := Nat.mul_assoc _ _ _
          _ = 2 * (2 * (p * p)) := by rw [Nat.mul_left_comm p 2 p]
          _ = 4 * (p * p) := (Nat.mul_assoc 2 2 _).symm
      have hd : (2 * p) * 2 = 4 * p := by omega
      simp only [Nat.mul_add, Nat.add_mul, ha, hb, hc, hd]
      omega
    have hrem : 6 * (2 * h' + 1) * (p * p) = 12 * ((p * p) * h') + 6 * (p * p) := by
      have ha : (6 * (2 * h')) * (p * p) = 12 * ((p * p) * h') := by
        calc 6 * (2 * h') * (p * p) = (12 * h') * (p * p) := by rw [← Nat.mul_assoc 6 2]
          _ = 12 * (h' * (p * p)) := Nat.mul_assoc 12 _ _
          _ = 12 * ((p * p) * h') := by rw [Nat.mul_comm h' (p * p)]
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, ha]
    rw [h123, hrem]
    omega
  rw [hL, hR]
