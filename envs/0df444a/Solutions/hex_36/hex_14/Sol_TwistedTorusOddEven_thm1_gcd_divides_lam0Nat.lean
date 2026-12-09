-- Prove2me | solution 1 for TwistedTorusOddEven.thm1_gcd_divides_lam0Nat
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T17:14:23.948826+00:00
-- url     : https://prove2.me/submissions/6f87dadb-c086-4a12-ac04-6701529901e7

import Definitions.hex_cb.hex_e8.Def_TwistedTorusOddEvenCore_8DVBVN
import Theorems.hex_f5.hex_1a.Thm_TwistedTorusOddEven_thm1_g_divides_four_lam0
import Theorems.hex_0d.hex_61.Thm_TwistedTorusOddEven_thm1_lam0Nat_eq

open TwistedTorusOddEven

theorem solution (p r : Nat) (hr : r ≥ 1) :
    let g := Nat.gcd (2 * p + 1) (2 * (r - 1))
    g ∣ lam0Nat p r := by
  intro g
  have hg_dvd_q : g ∣ (2 * p + 1) := Nat.gcd_dvd_left _ _
  have hg_dvd_m : g ∣ (2 * (r - 1)) := Nat.gcd_dvd_right _ _
  have hg_odd : Nat.Coprime g 2 := by
    have hq_odd : Nat.Coprime (2 * p + 1) 2 := by
      rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec]
      have hmod : (2 * p + 1) % 2 = 1 := by omega
      rw [hmod]
      rfl
    exact hq_odd.coprime_dvd_left hg_dvd_q
  have hg_cop4 : Nat.Coprime g 4 := by
    have h4 : (4 : Nat) = 2 * 2 := rfl
    rw [h4]
    exact hg_odd.mul_right hg_odd
  have h4_dvd_int : (g : Int) ∣ (4 * lam0 (p : Int) (r : Int)) := by
    apply thm1_g_divides_four_lam0 (p : Int) (r : Int) (g : Int)
    · exact Int.ofNat_dvd.mpr hg_dvd_q
    · have hint : ((2 * (r - 1) : Nat) : Int) = 2 * (r : Int) - 2 := by omega
      rw [← hint]
      exact Int.ofNat_dvd.mpr hg_dvd_m
  have h4_dvd_nat : g ∣ (4 * lam0Nat p r) := by
    rw [← Int.ofNat_dvd]
    have hcast : ((4 * lam0Nat p r : Nat) : Int) = 4 * lam0 (p : Int) (r : Int) := by
      rw [Int.natCast_mul, thm1_lam0Nat_eq p r hr]
      rfl
    rw [hcast]
    exact h4_dvd_int
  exact hg_cop4.dvd_of_dvd_mul_left h4_dvd_nat
