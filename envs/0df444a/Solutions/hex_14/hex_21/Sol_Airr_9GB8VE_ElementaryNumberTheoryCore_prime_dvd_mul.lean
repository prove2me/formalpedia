-- Prove2me | solution 1 for Airr_9GB8VE.ElementaryNumberTheoryCore.prime_dvd_mul
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:57:27.324025+00:00
-- url     : https://prove2.me/submissions/0b3b3cf1-b4dd-4ffc-8674-18897be32d69

import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE
import Theorems.hex_1b.hex_93.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_bezout
import Theorems.hex_02.hex_b6.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_gcd_eq_one_of_prime_not_dvd

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem solution {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases hpa : p ∣ a
  · exact Or.inl hpa
  · right
    have hg : Nat.gcd p a = 1 := gcd_eq_one_of_prime_not_dvd hp hpa
    rcases bezout p a with ⟨u, v, huv⟩
    rw [hg] at huv
    change (1 : Int) = u * (p : Int) + v * (a : Int) at huv
    rcases h with ⟨k, hk⟩
    have hab : (a : Int) * (b : Int) = (p : Int) * (k : Int) := by
      have := congrArg Int.ofNat hk
      simpa [Int.natCast_mul] using this
    have hbi : (b : Int) = (p : Int) * (u * (b : Int) + v * (k : Int)) := by
      calc (b : Int) = (1 : Int) * (b : Int) := (Int.one_mul _).symm
        _ = (u * (p : Int) + v * (a : Int)) * (b : Int) := by rw [huv]
        _ = u * (p : Int) * (b : Int) + v * ((a : Int) * (b : Int)) := by
            rw [Int.add_mul, Int.mul_assoc v]
        _ = u * (p : Int) * (b : Int) + v * ((p : Int) * (k : Int)) := by rw [hab]
        _ = (p : Int) * (u * (b : Int)) + (p : Int) * (v * (k : Int)) := by
            rw [Int.mul_comm u (p : Int), Int.mul_assoc (p : Int), Int.mul_left_comm v (p : Int)]
        _ = (p : Int) * (u * (b : Int) + v * (k : Int)) := (Int.mul_add _ _ _).symm
    exact Int.ofNat_dvd.mp ⟨u * (b : Int) + v * (k : Int), hbi⟩
