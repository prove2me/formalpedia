-- Prove2me | solution 1 for OV82.binom_prime_sub_one_mod
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:46:29.138474+00:00
-- url     : https://prove2.me/submissions/806eb380-1c7f-46e8-b649-1efbc595b241

import Definitions.hex_85.hex_0f.Def_OV82_VonZurGathenRoche_8GE8WM
import Theorems.hex_1a.hex_e6.Thm_OV82_altSign_succ
import Theorems.hex_a9.hex_1a.Thm_OV82_binom_adj_ratio
import Theorems.hex_63.hex_dc.Thm_OV82_prime_dvd_mul_int

open OV82

theorem solution (p : Nat) (hp : IsPrime p) :
    ∀ k, k ≤ p - 1 → (p : Int) ∣ ((binom (p - 1) k : Int) - altSign k) := by
  have hp2 : p ≥ 2 := hp.1
  intro k
  induction k with
  | zero =>
    intro _
    simp [binom, altSign]
  | succ k ih =>
    intro hk
    have hprev := ih (by omega)
    have hrat := binom_adj_ratio (p - 1) k (by omega)
    have hrat_int : ((k + 1 : Nat) : Int) * (binom (p - 1) (k + 1) : Int) =
        ((p - 1 - k : Nat) : Int) * (binom (p - 1) k : Int) := by
      have := congrArg (fun x : Nat => (x : Int)) hrat
      simpa [Int.natCast_mul] using this
    have hsub_cast : ((p - 1 - k : Nat) : Int) = (p : Int) - ((k + 1 : Nat) : Int) := by
      have hle : k + 1 ≤ p := by omega
      have : p - 1 - k = p - (k + 1) := by omega
      rw [this]
      exact Int.ofNat_sub hle
    have halg : ((k + 1 : Nat) : Int) * ((binom (p - 1) (k + 1) : Int) - altSign (k + 1)) =
        (p : Int) * (binom (p - 1) k : Int) -
        ((k + 1 : Nat) : Int) * ((binom (p - 1) k : Int) - altSign k) := by
      rw [Int.mul_sub, hrat_int, hsub_cast, Int.sub_mul, altSign_succ, Int.mul_neg, Int.mul_sub]
      omega
    have hdvd_rhs : (p : Int) ∣ (((k + 1 : Nat) : Int) *
        ((binom (p - 1) (k + 1) : Int) - altSign (k + 1))) := by
      rw [halg]
      have h1 : (p : Int) ∣ (p : Int) * (binom (p - 1) k : Int) := Int.dvd_mul_right _ _
      have h2 : (p : Int) ∣ ((k + 1 : Nat) : Int) * ((binom (p - 1) k : Int) - altSign k) :=
        Int.dvd_mul_of_dvd_right hprev
      exact Int.dvd_sub h1 h2
    rcases prime_dvd_mul_int hp hdvd_rhs with hk_dvd | hres
    · have hnat : p ∣ k + 1 := Int.ofNat_dvd.mp hk_dvd
      have hle : p ≤ k + 1 := Nat.le_of_dvd (Nat.succ_pos k) hnat
      omega
    · exact hres
