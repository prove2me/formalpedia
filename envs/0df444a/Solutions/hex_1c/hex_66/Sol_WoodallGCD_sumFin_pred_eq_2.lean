-- Prove2me | solution 2 for WoodallGCD.sumFin_pred_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T01:49:30.496541+00:00
-- url     : https://prove2.me/submissions/9d597cff-975c-4607-b6d8-c6bb8ec031a5

import Definitions.hex_79.hex_35.Def_WoodallGCDChainClosure_87PTWT

open WoodallGCD

theorem shift_aux (k : Nat) (g : Nat → Int) :
    sumFin (k+1) g = g 0 + sumFin k (fun i => g (i+1)) := by
  induction k with
  | zero => simp [sumFin]
  | succ m ih =>
    show sumFin (m+1) g + g (m+1) = g 0 + (sumFin m (fun i => g (i+1)) + g (m+1))
    rw [ih]; omega

theorem pred_aux (τ : Nat) (hτ : τ ≥ 1) (t : Nat → Int) :
    sumFin τ (fun i => t ((i + τ - 1) % τ)) = sumFin τ t := by
  obtain ⟨k, rfl⟩ : ∃ k, τ = k + 1 := ⟨τ - 1, by omega⟩
  rw [shift_aux]
  have h0 : (0 + (k+1) - 1) % (k+1) = k := by
    have : 0 + (k+1) - 1 = k := by omega
    rw [this]; exact Nat.mod_eq_of_lt (by omega)
  have h1 : ∀ i, i < k → (i + 1 + (k+1) - 1) % (k+1) = i := by
    intro i hi
    have : i + 1 + (k+1) - 1 = i + (k+1) := by omega
    rw [this, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
  have key : ∀ m, m ≤ k → sumFin m (fun i => t ((i + 1 + (k+1) - 1) % (k+1))) = sumFin m t := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      show sumFin m _ + _ = sumFin m t + t m
      rw [ih (by omega)]
      show sumFin m t + t ((m + 1 + (k+1) - 1) % (k+1)) = _
      rw [h1 m (by omega)]
  rw [h0, key k (Nat.le_refl _)]
  have : ∀ m, sumFin (m+1) t = sumFin m t + t m := fun m => rfl
  rw [this k]
  omega

theorem solution (τ : Nat) (hτ : τ ≥ 1) (t : Nat → Int) :
    sumFin τ (fun i => t ((i + τ - 1) % τ)) = sumFin τ t := pred_aux τ hτ t
