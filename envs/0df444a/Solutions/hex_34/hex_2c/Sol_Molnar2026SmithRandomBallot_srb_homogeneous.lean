-- Prove2me | solution 1 for Molnar2026SmithRandomBallot.srb_homogeneous
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T04:19:39.416155+00:00
-- url     : https://prove2.me/submissions/f7328a82-da9d-4adb-a69f-8676ededb59c

import Mathlib
import Definitions.hex_3a.hex_3f.Def_Molnar2026SmithRandomBallot_Defs
open Molnar2026SmithRandomBallot

variable {α : Type*} [DecidableEq α]

theorem card_pull {n m k : ℕ} (f : Fin m → Fin n)
    (hf : ∀ i, (Finset.univ.filter fun j => f j = i).card = k) (P : Fin n → Prop) [DecidablePred P] :
    (Finset.univ.filter fun j => P (f j)).card = k * (Finset.univ.filter P).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ.filter P)]
  · rw [Finset.sum_congr rfl (g := fun _ => k)]
    · simp [mul_comm]
    · intro i hi
      rw [← hf i]
      congr 1
      ext j; simp
      intro h; rw [h]; simpa using hi
  · intro j hj; simpa using hj

theorem solution {n m k : ℕ} {A : Finset α} {R : Profile α n} (f : Fin m → Fin n)
    (hk : 0 < k) (hf : ∀ i, (Finset.univ.filter fun j => f j = i).card = k) :
    srb (fun j => R (f j)) A = srb R A := by
  have hsup : ∀ x y, support (fun j => R (f j)) x y = k * support R x y := fun x y =>
    card_pull f hf (fun i => Prefers (R i) x y)
  have hbeats : ∀ x y, Beats (fun j => R (f j)) x y ↔ Beats R x y := by
    intro x y; unfold Beats; rw [hsup, hsup]; exact Nat.mul_lt_mul_left hk
  have hdom : ∀ D, IsDominant (fun j => R (f j)) A D ↔ IsDominant R A D := by
    intro D; unfold IsDominant; simp only [hbeats]
  have hsm : smith (fun j => R (f j)) A = smith R A := by
    unfold smith; simp only [hdom]
  have hm : m = k * n := by
    have := card_pull f hf (fun _ => True)
    simpa using this
  funext x
  unfold srb topCount
  rw [hsm]
  have := card_pull f hf (fun i => top (R i) (smith R A) = some x)
  rw [this, hm]
  push_cast
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
    field_simp
