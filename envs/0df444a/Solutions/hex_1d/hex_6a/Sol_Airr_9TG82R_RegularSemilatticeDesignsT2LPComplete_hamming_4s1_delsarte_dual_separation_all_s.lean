-- Prove2me | solution 1 for Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.hamming_4s1_delsarte_dual_separation_all_s
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:23:01.081333+00:00
-- url     : https://prove2.me/submissions/b3770484-8919-4309-982b-793ac09f9704

import Definitions.hex_cb.hex_1c.Def_RegularSemilatticeDesignsT2LPComplete_9TG82R
import Theorems.hex_a6.hex_00.Thm_Airr_9TG82R_RegularSemilatticeDesignsT2LPComplete_dualPoly4s1_at_zero
import Theorems.hex_9b.hex_92.Thm_Airr_9TG82R_RegularSemilatticeDesignsT2LPComplete_dualPoly4s1_nonneg
import Theorems.hex_75.hex_ae.Thm_Airr_9TG82R_RegularSemilatticeDesignsT2LPComplete_sumInt_add
import Theorems.hex_53.hex_bb.Thm_Airr_9TG82R_RegularSemilatticeDesignsT2LPComplete_sumInt_congr
import Theorems.hex_04.hex_e4.Thm_Airr_9TG82R_RegularSemilatticeDesignsT2LPComplete_sumInt_mul_left

open Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.RatQ Airr_9TG82R RegularSemilatticeDesignsT2LPComplete RatQ

theorem solution :
    (∀ s : Nat, 1 ≤ s →
      let m := 4 * s + 1
      (∀ i : Nat, 0 ≤ dualPoly4s1 s i) ∧
      dualPoly4s1 s 0 = 4 * (s : Int) * (4 * (s : Int) + 4) ∧
      dualPoly4s1 s (2 * s) = 0 ∧
      dualPoly4s1 s (2 * s + 1) = 0 ∧
      dualPoly4s1 s (2 * s + 2) = 0 ∧
      (1 + ((m : Int)) * altSign (2 * s + 1) = -(4 * (s : Int))) ∧
      (∀ (a : Nat → Int) (scale B : Int),
        a 0 = scale →
        (∀ i, i ≤ m → 0 ≤ a i) →
        sumInt (m + 1) a = B →
        sumInt (m + 1) (fun i => ((m : Int) - 2 * (i : Int)) * a i) = 0 →
        sumInt (m + 1) (fun i => (((m : Int) - 2 * (i : Int)) * ((m : Int) - 2 * (i : Int)) - (m : Int)) * a i) = 0 →
        0 ≤ sumInt (m + 1) (fun i => altSign i * a i) →
        (4 * (s : Int) + 4) * scale ≤ B)) ∧
    (∀ v : Int, 3 ≤ v →
      let m := v * v - 1
      let k := v - 1
      let cB_num := m * (m - 1) + (1 - 2 * k - 1) * m * v + k * (k + 1) * (v * v)
      let c0 := (m - k) * (m - k - 1)
      let rao := 1 + (v - 1) * m
      cB_num = (v - 1) * (v * v - 2) ∧
      0 < cB_num ∧
      c0 = v * (v - 1) * (v * v - v - 1) ∧
      rao < (v - 1) * (v * v) ∧
      ((v - 1) * (v * v)) * cB_num < (v * v) * c0) := by
  constructor
  · intro s hs
    dsimp only
    refine ⟨dualPoly4s1_nonneg s, dualPoly4s1_at_zero s, ?_, ?_, ?_, ?_, ?_⟩
    · unfold dualPoly4s1 altSign
      have hev : (2 * s) % 2 = 0 := by omega
      simp only [hev, ↓reduceIte]
      have hu : ((4 * s + 1 : Nat) : Int) - 2 * ((2 * s : Nat) : Int) = 1 := by omega
      rw [hu]; decide
    · unfold dualPoly4s1 altSign
      have hodd : ¬ ((2 * s + 1) % 2 = 0) := by omega
      simp only [hodd, ↓reduceIte]
      have hu : ((4 * s + 1 : Nat) : Int) - 2 * ((2 * s + 1 : Nat) : Int) = -1 := by omega
      rw [hu]; decide
    · unfold dualPoly4s1 altSign
      have hev : (2 * s + 2) % 2 = 0 := by omega
      simp only [hev, ↓reduceIte]
      have hu : ((4 * s + 1 : Nat) : Int) - 2 * ((2 * s + 2 : Nat) : Int) = -3 := by omega
      rw [hu]; decide
    · unfold altSign
      have hodd : ¬ ((2 * s + 1) % 2 = 0) := by omega
      simp only [hodd, ↓reduceIte]; omega
    · intro a scale B ha0 ha_nn hB hK1 hK2 hKm
      have hsplit0 : ∀ n : Nat, ∀ f : Nat → Int,
          (∀ i, 1 ≤ i → i < n + 1 → 0 ≤ f i) → f 0 ≤ sumInt (n + 1) f := by
        intro n f hf
        induction n with
        | zero => change f 0 ≤ 0 + f 0; omega
        | succ k ih =>
          change f 0 ≤ sumInt (k + 1) f + f (k + 1)
          have h1 := ih (fun i h1 h2 => hf i h1 (Nat.lt_succ_of_lt h2))
          have h2 := hf (k + 1) (by omega) (Nat.lt_succ_self (k + 1))
          omega
      have hge0 : dualPoly4s1 s 0 * a 0 ≤ sumInt (4 * s + 1 + 1) (fun i => dualPoly4s1 s i * a i) :=
        hsplit0 (4 * s + 1) (fun i => dualPoly4s1 s i * a i) (fun i _ hi =>
          Int.mul_nonneg (dualPoly4s1_nonneg s i) (ha_nn i (Nat.lt_succ_iff.mp hi)))
      have hsum_id : sumInt (4 * s + 1 + 1) (fun i => dualPoly4s1 s i * a i) =
          4 * (s : Int) * B +
          2 * sumInt (4 * s + 1 + 1) (fun i => (((4 * s + 1 : Nat) : Int) - 2 * (i : Int)) * a i) +
          sumInt (4 * s + 1 + 1) (fun i => ((((4 * s + 1 : Nat) : Int) - 2 * (i : Int)) * (((4 * s + 1 : Nat) : Int) - 2 * (i : Int)) - ((4 * s + 1 : Nat) : Int)) * a i) +
          (-2) * sumInt (4 * s + 1 + 1) (fun i => altSign i * a i) := by
        have hpt : ∀ i, i < 4 * s + 1 + 1 →
            dualPoly4s1 s i * a i =
              ((4 * (s : Int) * a i + 2 * ((((4 * s + 1 : Nat) : Int) - 2 * (i : Int)) * a i)) +
               ((((4 * s + 1 : Nat) : Int) - 2 * (i : Int)) * (((4 * s + 1 : Nat) : Int) - 2 * (i : Int)) - ((4 * s + 1 : Nat) : Int)) * a i) +
              (-2) * (altSign i * a i) := by
          intro i _
          unfold dualPoly4s1
          generalize (((4 * s + 1 : Nat) : Int) - 2 * (i : Int)) = U
          have hm4 : ((4 * s + 1 : Nat) : Int) - 1 = 4 * (s : Int) := by omega
          rw [Int.sub_mul, Int.sub_mul, Int.add_mul, Int.sub_mul, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
          have h1 : (4 * (s : Int)) * a i = (((4 * s + 1 : Nat) : Int) - 1) * a i := by rw [hm4]
          rw [h1, Int.sub_mul, Int.one_mul]; omega
        rw [sumInt_congr (4 * s + 1 + 1) _ _ hpt, sumInt_add, sumInt_add, sumInt_add,
            ← sumInt_mul_left, ← sumInt_mul_left, ← sumInt_mul_left, hB]
      rw [hsum_id, hK1, hK2, ha0, dualPoly4s1_at_zero s] at hge0
      have hnegKm : (-2) * sumInt (4 * s + 1 + 1) (fun i => altSign i * a i) ≤ 0 := by omega
      have h4s_le : 4 * (s : Int) * ((4 * (s : Int) + 4) * scale) ≤ 4 * (s : Int) * B := by
        have hass : 4 * (s : Int) * (4 * (s : Int) + 4) * scale =
            4 * (s : Int) * ((4 * (s : Int) + 4) * scale) := by ac_rfl
        omega
      have hdiff_nn : 0 ≤ 4 * (s : Int) * (B - (4 * (s : Int) + 4) * scale) := by
        rw [Int.mul_sub]; omega
      cases Int.decLe ((4 * (s : Int) + 4) * scale) B with
      | isTrue hok => exact hok
      | isFalse hbad =>
        exfalso
        have hneg : 4 * (s : Int) * (B - (4 * (s : Int) + 4) * scale) < 0 := by
          have := Int.mul_pos (show 0 < 4 * (s : Int) by omega) (show 0 < (4 * (s : Int) + 4) * scale - B by omega)
          rw [Int.mul_sub] at this hdiff_nn; omega
        omega
  · intro v hv
    dsimp only
    have hv2 : 9 ≤ v * v := Int.mul_le_mul hv hv (by omega) (by omega)
    have hcB : (v * v - 1) * (v * v - 1 - 1) + (1 - 2 * (v - 1) - 1) * (v * v - 1) * v +
        (v - 1) * (v - 1 + 1) * (v * v) = (v - 1) * (v * v - 2) := by
      have h1 : (v * v - 1) * (v * v - 1 - 1) = (v * v) * (v * v) - 3 * (v * v) + 2 := by
        have hs : v * v - 1 - 1 = v * v - 2 := by omega
        rw [hs, Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
      have h2 : (1 - 2 * (v - 1) - 1) * (v * v - 1) * v =
          -2 * ((v * v) * (v * v)) + 2 * (v * (v * v)) + 2 * (v * v) - 2 * v := by
        have hs : 1 - 2 * (v - 1) - 1 = 2 - 2 * v := by omega
        rw [hs, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.sub_mul, Int.sub_mul, Int.sub_mul]
        have c1 : 2 * (v * v) * v = 2 * (v * (v * v)) := by ac_rfl
        have c2 : 2 * v * (v * v) * v = 2 * ((v * v) * (v * v)) := by ac_rfl
        have c3 : 2 * v * 1 * v = 2 * (v * v) := by ac_rfl
        rw [c1, c2, c3]; omega
      have h3 : (v - 1) * (v - 1 + 1) * (v * v) = (v * v) * (v * v) - v * (v * v) := by
        have hs : v - 1 + 1 = v := by omega
        rw [hs, Int.sub_mul, Int.sub_mul]
        have c2 : 1 * v * (v * v) = v * (v * v) := by ac_rfl
        rw [c2]
      have h4 : (v - 1) * (v * v - 2) = v * (v * v) - v * v - 2 * v + 2 := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
      omega
    have hcB_pos : 0 < (v - 1) * (v * v - 2) := Int.mul_pos (by omega) (by omega)
    have hc0 : (v * v - 1 - (v - 1)) * (v * v - 1 - (v - 1) - 1) =
        v * (v - 1) * (v * v - v - 1) := by
      have s1 : v * v - 1 - (v - 1) = v * (v - 1) := by rw [Int.mul_sub, Int.mul_one]; omega
      have s2 : v * (v - 1) - 1 = v * v - v - 1 := by rw [Int.mul_sub, Int.mul_one]
      rw [s1, s2]
    have hrao : 1 + (v - 1) * (v * v - 1) < (v - 1) * (v * v) := by
      rw [Int.mul_sub, Int.mul_one]; omega
    have hbeat : ((v - 1) * (v * v)) * ((v - 1) * (v * v - 2)) <
        (v * v) * (v * (v - 1) * (v * v - v - 1)) := by
      have hdiff : (v * v) * (v * (v - 1) * (v * v - v - 1)) -
          ((v - 1) * (v * v)) * ((v - 1) * (v * v - 2)) =
          (v * v) * (v - 1) * (v - 2) := by
        have hL : (v * v) * (v * (v - 1) * (v * v - v - 1)) =
            ((v * v) * (v - 1)) * (v * (v * v - v - 1)) := by ac_rfl
        have hR : ((v - 1) * (v * v)) * ((v - 1) * (v * v - 2)) =
            ((v * v) * (v - 1)) * ((v - 1) * (v * v - 2)) := by ac_rfl
        rw [hL, hR, ← Int.mul_sub]
        have hi : v * (v * v - v - 1) - (v - 1) * (v * v - 2) = v - 2 := by
          rw [Int.mul_sub, Int.mul_sub, Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
        rw [hi]
      have hpos : 0 < (v * v) * (v - 1) * (v - 2) :=
        Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)
      omega
    refine ⟨hcB, by omega, hc0, hrao, ?_⟩
    rw [hcB, hc0]; exact hbeat
