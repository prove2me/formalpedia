-- Prove2me | solution 1 for AllKCycleCompleteSNFCore.thm2_lcm_mu_and_unit_coprimality_core
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T09:55:12.225904+00:00
-- url     : https://prove2.me/submissions/1ad28c39-a2ac-4c6e-932e-a0ea58dcd55b

import Definitions.hex_d2.hex_b4.Def_AllKCycleCompleteSNFCore_8QASAT
import Theorems.hex_9d.hex_36.Thm_AllKCycleCompleteSNFCore_coprime_div_gcd
import Theorems.hex_77.hex_29.Thm_AllKCycleCompleteSNFCore_coprime_mul_dvd_of_dvd
import Theorems.hex_cf.hex_41.Thm_AllKCycleCompleteSNFCore_coprime_of_dvd_right
import Theorems.hex_2e.hex_1e.Thm_AllKCycleCompleteSNFCore_thm1_all_kcycle_coprimality_core

open AllKCycleCompleteSNFCore

theorem solution (n k D : Nat) (hn : n > 0) :
    let B := (D - 1) * k + 1
    let g_k := Nat.gcd n k
    let g_A := Nat.gcd n (D * k)
    let g_B := Nat.gcd n B
    let g_AB := Nat.gcd g_A g_B
    let q := g_A / g_k
    let L := g_A * (g_B / g_AB)
    let mu := n / L
    (L ∣ n) ∧
    (mu ∣ n / g_A) ∧
    (mu ∣ n / g_B) ∧
    (Nat.gcd (D / q) mu = 1) ∧
    (Nat.gcd (B / g_B) mu = 1) := by
  intro B g_k g_A g_B g_AB q L mu
  have hgA_pos : g_A > 0 := Nat.gcd_pos_of_pos_left (D * k) hn
  have hgB_pos : g_B > 0 := Nat.gcd_pos_of_pos_left B hn
  have hgAB_pos : g_AB > 0 := Nat.gcd_pos_of_pos_left g_B hgA_pos
  have hgAB_dvd_gA : g_AB ∣ g_A := Nat.gcd_dvd_left g_A g_B
  have hgAB_dvd_gB : g_AB ∣ g_B := Nat.gcd_dvd_right g_A g_B
  have hcop_tilde : Nat.gcd (g_A / g_AB) (g_B / g_AB) = 1 := coprime_div_gcd hgAB_pos
  have hL_dvd_n : L ∣ n := by
    have hA_div : g_A / g_AB ∣ n / g_AB := by
      have h1 : g_AB * (g_A / g_AB) ∣ g_AB * (n / g_AB) := by
        rw [Nat.mul_div_cancel' hgAB_dvd_gA,
            Nat.mul_div_cancel' (Nat.dvd_trans hgAB_dvd_gA (Nat.gcd_dvd_left n (D * k)))]
        exact Nat.gcd_dvd_left n (D * k)
      exact (Nat.mul_dvd_mul_iff_left hgAB_pos).mp h1
    have hB_div : g_B / g_AB ∣ n / g_AB := by
      have h1 : g_AB * (g_B / g_AB) ∣ g_AB * (n / g_AB) := by
        rw [Nat.mul_div_cancel' hgAB_dvd_gB,
            Nat.mul_div_cancel' (Nat.dvd_trans hgAB_dvd_gA (Nat.gcd_dvd_left n (D * k)))]
        exact Nat.gcd_dvd_left n B
      exact (Nat.mul_dvd_mul_iff_left hgAB_pos).mp h1
    have hmul := coprime_mul_dvd_of_dvd hcop_tilde hA_div hB_div
    have h2 := Nat.mul_dvd_mul_left g_AB hmul
    rw [← Nat.mul_assoc, Nat.mul_div_cancel' hgAB_dvd_gA,
        Nat.mul_div_cancel' (Nat.dvd_trans hgAB_dvd_gA (Nat.gcd_dvd_left n (D * k)))] at h2
    exact h2
  have hL_eq_B : L = g_B * (g_A / g_AB) := by
    have h1 : g_AB * L = g_AB * (g_B * (g_A / g_AB)) := by
      calc g_AB * (g_A * (g_B / g_AB))
          = g_A * (g_AB * (g_B / g_AB)) := Nat.mul_left_comm g_AB g_A (g_B / g_AB)
        _ = g_A * g_B := by rw [Nat.mul_div_cancel' hgAB_dvd_gB]
        _ = g_B * g_A := Nat.mul_comm g_A g_B
        _ = g_B * (g_AB * (g_A / g_AB)) := by rw [Nat.mul_div_cancel' hgAB_dvd_gA]
        _ = g_AB * (g_B * (g_A / g_AB)) := (Nat.mul_left_comm g_AB g_B (g_A / g_AB)).symm
    exact Nat.eq_of_mul_eq_mul_left hgAB_pos h1
  have hmu_dvd_nA : mu ∣ n / g_A := by
    refine ⟨g_B / g_AB, ?_⟩
    have h1 : g_A * (n / g_A) = g_A * (mu * (g_B / g_AB)) := by
      rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left n (D * k))]
      calc n = L * mu := (Nat.mul_div_cancel' hL_dvd_n).symm
        _ = (g_A * (g_B / g_AB)) * mu := rfl
        _ = g_A * ((g_B / g_AB) * mu) := Nat.mul_assoc g_A (g_B / g_AB) mu
        _ = g_A * (mu * (g_B / g_AB)) := by rw [Nat.mul_comm (g_B / g_AB) mu]
    exact Nat.eq_of_mul_eq_mul_left hgA_pos h1
  have hmu_dvd_nB : mu ∣ n / g_B := by
    refine ⟨g_A / g_AB, ?_⟩
    have h1 : g_B * (n / g_B) = g_B * (mu * (g_A / g_AB)) := by
      rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left n B)]
      calc n = L * mu := (Nat.mul_div_cancel' hL_dvd_n).symm
        _ = (g_B * (g_A / g_AB)) * mu := by rw [hL_eq_B]
        _ = g_B * ((g_A / g_AB) * mu) := Nat.mul_assoc g_B (g_A / g_AB) mu
        _ = g_B * (mu * (g_A / g_AB)) := by rw [Nat.mul_comm (g_A / g_AB) mu]
    exact Nat.eq_of_mul_eq_mul_left hgB_pos h1
  have hcop_Dq_nA : Nat.gcd (D / q) (n / g_A) = 1 :=
    (thm1_all_kcycle_coprimality_core n k D hn).2.2.2.2.2.2.1
  have hcop_BgB_nB : Nat.gcd (B / g_B) (n / g_B) = 1 := by
    rw [Nat.gcd_comm]
    exact coprime_div_gcd hgB_pos
  exact ⟨hL_dvd_n, hmu_dvd_nA, hmu_dvd_nB,
         coprime_of_dvd_right hcop_Dq_nA hmu_dvd_nA,
         coprime_of_dvd_right hcop_BgB_nB hmu_dvd_nB⟩
