-- Prove2me | solution 1 for OrientedProductFreeDichotomy.cardFinAux_update_lt
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:04:07.590304+00:00
-- url     : https://prove2.me/submissions/dd05791d-8f17-4a82-abae-462afe82be03

import Definitions.hex_e4.hex_0d.Def_OrientedProductFreeDichotomy_9SD8PE
import Theorems.hex_97.hex_b3.Thm_OrientedProductFreeDichotomy_cardFinAux_update_ge
import Theorems.hex_3b.hex_23.Thm_OrientedProductFreeDichotomy_ite_eq_left_of
import Theorems.hex_3e.hex_a6.Thm_OrientedProductFreeDichotomy_ite_eq_right_of

open OrientedProductFreeDichotomy

theorem solution {n : Nat} (P : Fin n → Bool) (i : Fin n) (v : Bool) :
    ∀ (k : Nat) (hk : k ≤ n), i.val < k →
      cardFinAux (updateFin P i v) k hk + boolToNat (P i) =
        cardFinAux P k hk + boolToNat v
  | 0, _, hlt => absurd hlt (Nat.not_lt_zero i.val)
  | k + 1, hk, hlt => by
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with
    | inl hlt' =>
      have hne : (⟨k, hk⟩ : Fin n) ≠ i := by
        intro heq
        have hval : k = i.val := congrArg Fin.val heq
        have hbad : k < k := hval ▸ hlt'
        exact Nat.lt_irrefl k hbad
      have ih := solution P i v k (Nat.le_of_succ_le hk) hlt'
      dsimp [cardFinAux, updateFin]
      rw [ite_eq_right_of hne]
      rw [Nat.add_right_comm, ih, Nat.add_right_comm]
    | inr heqv =>
      have hfi : (⟨k, hk⟩ : Fin n) = i := Fin.ext heqv.symm
      have hge := cardFinAux_update_ge P i v k (Nat.le_of_succ_le hk) (Nat.le_of_eq heqv.symm)
      dsimp [cardFinAux, updateFin]
      rw [ite_eq_left_of hfi, hge, hfi]
      exact Nat.add_right_comm _ _ _
