-- Prove2me | solution 1 for AllKCycleCompleteSNFCore.thm1_all_kcycle_coprimality_core
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T09:54:55.682355+00:00
-- url     : https://prove2.me/submissions/de7d7fb6-cce0-4902-ab9e-7ad7f52dcfd0

import Definitions.hex_d2.hex_b4.Def_AllKCycleCompleteSNFCore_8QASAT
import Theorems.hex_49.hex_6e.Thm_AllKCycleCompleteSNFCore_coprime_consecutive
import Theorems.hex_9d.hex_36.Thm_AllKCycleCompleteSNFCore_coprime_div_gcd
import Theorems.hex_fa.hex_c9.Thm_AllKCycleCompleteSNFCore_coprime_k_succ_mul
import Theorems.hex_cf.hex_41.Thm_AllKCycleCompleteSNFCore_coprime_of_dvd_right
import Theorems.hex_ba.hex_b7.Thm_AllKCycleCompleteSNFCore_dvd_of_coprime_mul

open AllKCycleCompleteSNFCore

theorem solution (n k D : Nat) (hn : n > 0) :
    let B := (D - 1) * k + 1
    let g_k := Nat.gcd n k
    let g_A := Nat.gcd n (D * k)
    let g_B := Nat.gcd n B
    let g_AB := Nat.gcd g_A g_B
    let q := g_A / g_k
    (Nat.gcd k B = 1) ∧
    (g_k ∣ g_A) ∧
    (Nat.gcd g_k g_B = 1) ∧
    (Nat.gcd g_k g_AB = 1) ∧
    (q ∣ D) ∧
    (g_AB ∣ q) ∧
    (Nat.gcd (D / q) (n / g_A) = 1) ∧
    (Nat.gcd (n - B) (n - B + 1) = 1) := by
  intro B g_k g_A g_B g_AB q
  have hgk_pos : g_k > 0 := Nat.gcd_pos_of_pos_left k hn
  have hgA_pos : g_A > 0 := Nat.gcd_pos_of_pos_left (D * k) hn
  have hgk_dvd_gA : g_k ∣ g_A :=
    Nat.dvd_gcd (Nat.gcd_dvd_left n k) (Nat.dvd_trans (Nat.gcd_dvd_right n k) (Nat.dvd_mul_left k D))
  have hq_mul : g_k * q = g_A := Nat.mul_div_cancel' hgk_dvd_gA
  have hcop_gk_gB : Nat.gcd g_k g_B = 1 := by
    have hd1 : Nat.gcd g_k g_B ∣ k := Nat.dvd_trans (Nat.gcd_dvd_left g_k g_B) (Nat.gcd_dvd_right n k)
    have hd2 : Nat.gcd g_k g_B ∣ B := Nat.dvd_trans (Nat.gcd_dvd_right g_k g_B) (Nat.gcd_dvd_right n B)
    have hd3 : Nat.gcd g_k g_B ∣ Nat.gcd k B := Nat.dvd_gcd hd1 hd2
    rw [coprime_k_succ_mul k (D - 1)] at hd3
    exact Nat.eq_one_of_dvd_one hd3
  have hcop_gk_gAB : Nat.gcd g_k g_AB = 1 :=
    coprime_of_dvd_right hcop_gk_gB (Nat.gcd_dvd_right g_A g_B)
  have hcop_nk : Nat.gcd (n / g_k) (k / g_k) = 1 := coprime_div_gcd hgk_pos
  have hq_eq : q = Nat.gcd (n / g_k) D := by
    have hq_dvd_n : q ∣ n / g_k := by
      have h1 : g_k * q ∣ g_k * (n / g_k) := by
        rw [hq_mul, Nat.mul_div_cancel' (Nat.gcd_dvd_left n k)]
        exact Nat.gcd_dvd_left n (D * k)
      exact (Nat.mul_dvd_mul_iff_left hgk_pos).mp h1
    have hq_dvd_Dk : q ∣ (k / g_k) * D := by
      have h1 : g_k * q ∣ g_k * ((k / g_k) * D) := by
        rw [hq_mul, ← Nat.mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right n k), Nat.mul_comm k D]
        exact Nat.gcd_dvd_right n (D * k)
      exact (Nat.mul_dvd_mul_iff_left hgk_pos).mp h1
    have hcop_qk : Nat.gcd q (k / g_k) = 1 := by
      rw [Nat.gcd_comm]
      exact coprime_of_dvd_right (by rw [Nat.gcd_comm]; exact hcop_nk) hq_dvd_n
    have hq_dvd_D : q ∣ D := dvd_of_coprime_mul hcop_qk hq_dvd_Dk
    have h1 : q ∣ Nat.gcd (n / g_k) D := Nat.dvd_gcd hq_dvd_n hq_dvd_D
    have h2 : Nat.gcd (n / g_k) D ∣ q := by
      have hmul : g_k * Nat.gcd (n / g_k) D ∣ g_k * q := by
        rw [hq_mul]
        apply Nat.dvd_gcd
        · have := Nat.mul_dvd_mul_left g_k (Nat.gcd_dvd_left (n / g_k) D)
          rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left n k)] at this
          exact this
        · have hD := Nat.mul_dvd_mul_left g_k (Nat.gcd_dvd_right (n / g_k) D)
          have hDk : g_k * D ∣ D * k := by
            rw [Nat.mul_comm g_k D]
            exact Nat.mul_dvd_mul_left D (Nat.gcd_dvd_right n k)
          exact Nat.dvd_trans hD hDk
      exact (Nat.mul_dvd_mul_iff_left hgk_pos).mp hmul
    exact Nat.dvd_antisymm h1 h2
  have hq_pos : q > 0 := by
    have : g_k * q > 0 := by rw [hq_mul]; exact hgA_pos
    exact Nat.pos_of_mul_pos_left this
  refine ⟨coprime_k_succ_mul k (D - 1), hgk_dvd_gA, hcop_gk_gB, hcop_gk_gAB, ?_, ?_, ?_, coprime_consecutive (n - B)⟩
  · rw [hq_eq]; exact Nat.gcd_dvd_right (n / g_k) D
  · have hdvd : g_AB ∣ g_k * q := by rw [hq_mul]; exact Nat.gcd_dvd_left g_A g_B
    exact dvd_of_coprime_mul (by rw [Nat.gcd_comm]; exact hcop_gk_gAB) hdvd
  · have hn_div : n / g_A = (n / g_k) / q := by
      rw [← hq_mul, Nat.div_div_eq_div_mul]
    rw [hn_div, hq_eq, Nat.gcd_comm]
    exact coprime_div_gcd (by rw [← hq_eq]; exact hq_pos)
