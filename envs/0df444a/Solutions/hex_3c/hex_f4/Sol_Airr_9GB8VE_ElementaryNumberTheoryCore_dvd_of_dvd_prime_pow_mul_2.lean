-- Prove2me | solution 2 for Airr_9GB8VE.ElementaryNumberTheoryCore.dvd_of_dvd_prime_pow_mul
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:00:47.428104+00:00
-- url     : https://prove2.me/submissions/3896a05c-04bb-4080-a852-e31a8174311a

import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE
import Theorems.hex_1b.hex_93.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_bezout
import Theorems.hex_02.hex_b6.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_gcd_eq_one_of_prime_not_dvd

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem solution {p e m d : Nat} (hp : IsPrime p) (hnd : ¬(p ∣ d))
    (hdvd : d ∣ p ^ e * m) : d ∣ m := by
  induction e with
  | zero => simpa using hdvd
  | succ e ih =>
    apply ih
    rw [Nat.pow_succ, Nat.mul_comm (p ^ e) p, Nat.mul_assoc] at hdvd
    have hg : Nat.gcd p d = 1 := gcd_eq_one_of_prime_not_dvd hp hnd
    rcases bezout p d with ⟨u, v, huv⟩
    rw [hg] at huv
    change (1 : Int) = u * (p : Int) + v * (d : Int) at huv
    rcases hdvd with ⟨q, hq⟩
    have hpm : (p : Int) * ((p ^ e * m : Nat) : Int) = (d : Int) * (q : Int) := by
      have := congrArg Int.ofNat hq; simpa [Int.natCast_mul] using this
    have hzi : ((p ^ e * m : Nat) : Int) = (d : Int) * (u * (q : Int) + v * ((p ^ e * m : Nat) : Int)) := by
      calc ((p ^ e * m : Nat) : Int) = (1 : Int) * ((p ^ e * m : Nat) : Int) := (Int.one_mul _).symm
        _ = (u * (p : Int) + v * (d : Int)) * ((p ^ e * m : Nat) : Int) := by rw [huv]
        _ = u * ((p : Int) * ((p ^ e * m : Nat) : Int)) + v * (d : Int) * ((p ^ e * m : Nat) : Int) := by
            rw [Int.add_mul, Int.mul_assoc u]
        _ = u * ((d : Int) * (q : Int)) + v * (d : Int) * ((p ^ e * m : Nat) : Int) := by rw [hpm]
        _ = (d : Int) * (u * (q : Int)) + (d : Int) * (v * ((p ^ e * m : Nat) : Int)) := by
            rw [Int.mul_left_comm u (d : Int), Int.mul_comm v (d : Int), Int.mul_assoc (d : Int)]
        _ = (d : Int) * (u * (q : Int) + v * ((p ^ e * m : Nat) : Int)) := (Int.mul_add _ _ _).symm
    exact Int.ofNat_dvd.mp ⟨u * (q : Int) + v * ((p ^ e * m : Nat) : Int), hzi⟩
