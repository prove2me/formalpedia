-- Prove2me | solution 2 for Airr_9GB8VE.ElementaryNumberTheoryCore.bezout
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:56:54.11051+00:00
-- url     : https://prove2.me/submissions/c1d71455-ee70-48db-9b7d-16f3d22ffac7

import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE
import Theorems.hex_4e.hex_f3.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_strongInd

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem solution (a b : Nat) : ∃ u v : Int, (Nat.gcd a b : Int) = u * a + v * b := by
  induction b using strongInd generalizing a with
  | _ b ih =>
    by_cases hb : b = 0
    · subst hb
      exact ⟨1, 0, by simp⟩
    · have hmod_lt : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero hb)
      rcases ih (a % b) hmod_lt b with ⟨u, v, huv⟩
      have hgcd : Nat.gcd a b = Nat.gcd b (a % b) := by
        rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
      have hdiv : ((a % b : Nat) : Int) = (a : Int) - ((a / b : Nat) : Int) * (b : Int) := by
        have hnat := Nat.div_add_mod a b
        have hint : (b : Int) * ((a / b : Nat) : Int) + ((a % b : Nat) : Int) = (a : Int) := by
          have := congrArg Int.ofNat hnat
          simpa [Int.natCast_add, Int.natCast_mul] using this
        rw [Int.mul_comm] at hint
        omega
      refine ⟨v, u - v * ((a / b : Nat) : Int), ?_⟩
      rw [hgcd, huv, hdiv, Int.mul_sub, Int.sub_mul]
      have : v * (((a / b : Nat) : Int) * (b : Int)) = v * ((a / b : Nat) : Int) * (b : Int) :=
        (Int.mul_assoc _ _ _).symm
      rw [this]
      omega
