-- Prove2me | solution 1 for Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.binomNat_mul_fact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:16:52.550589+00:00
-- url     : https://prove2.me/submissions/dfa317de-a01a-45cc-acf7-edd2115c2e74

import Definitions.hex_cb.hex_1c.Def_RegularSemilatticeDesignsT2LPComplete_9TG82R
import Theorems.hex_13.hex_02.Thm_Airr_9TG82R_RegularSemilatticeDesignsT2LPComplete_fallFactInt_succ_succ
import Theorems.hex_06.hex_91.Thm_Airr_9TG82R_RegularSemilatticeDesignsT2LPComplete_fallFactInt_zero_succ

open Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.RatQ Airr_9TG82R RegularSemilatticeDesignsT2LPComplete RatQ

theorem solution (n : Nat) :
    ∀ r : Nat, (binomNat n r : Int) * (factNat r : Int) = fallFactInt (n : Int) r := by
  induction n with
  | zero =>
    intro r
    cases r with
    | zero => simp [binomNat, factNat, fallFactInt]
    | succ k => simp [binomNat, fallFactInt_zero_succ k]
  | succ m ih =>
    intro r
    cases r with
    | zero => simp [binomNat, factNat, fallFactInt]
    | succ k =>
      have ih1 := ih k
      have ih2 := ih (k + 1)
      have hcast : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
      rw [hcast, fallFactInt_succ_succ (m : Int) k]
      simp only [binomNat, factNat]
      have hc1 : ((binomNat m k + binomNat m (k + 1) : Nat) : Int) =
          (binomNat m k : Int) + (binomNat m (k + 1) : Int) := Int.natCast_add _ _
      have hc2 : (((k + 1) * factNat k : Nat) : Int) = ((k + 1 : Nat) : Int) * (factNat k : Int) :=
        Int.natCast_mul _ _
      rw [hc1, Int.add_mul]
      have hterm1 : (binomNat m k : Int) * (((k + 1) * factNat k : Nat) : Int) =
          ((k + 1 : Nat) : Int) * fallFactInt (m : Int) k := by
        rw [hc2]
        have t : (binomNat m k : Int) * (((k + 1 : Nat) : Int) * (factNat k : Int)) =
            ((k + 1 : Nat) : Int) * ((binomNat m k : Int) * (factNat k : Int)) := by ac_rfl
        rw [t, ih1]
      have hterm2 : (binomNat m (k + 1) : Int) * (((k + 1) * factNat k : Nat) : Int) =
          fallFactInt (m : Int) k * ((m : Int) - (k : Int)) := by
        exact ih2
      rw [hterm1, hterm2]
      have hcomb : ((k + 1 : Nat) : Int) * fallFactInt (m : Int) k +
          fallFactInt (m : Int) k * ((m : Int) - (k : Int)) =
          ((m : Int) + 1) * fallFactInt (m : Int) k := by
        rw [Int.mul_comm (fallFactInt (m : Int) k), ← Int.add_mul]
        congr 1; omega
      exact hcomb
