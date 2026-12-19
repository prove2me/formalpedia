-- Prove2me | solution 1 for PrimeGap186.trial_garner_digit
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T15:38:37.344965+00:00
-- url     : https://prove2.me/submissions/dff86597-21a3-4d2b-8fa3-b3880a721a30

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory Set PrimeGap186
theorem solution (p d t : ℕ) (x : ZMod p) (L : List (ℕ × ℕ × ℕ))
    (h : ∀ e ∈ L, e.2.1 < 2*p ∧ e.1*e.2.2 ≡ 1 [MOD p])
    (hd : (d : ZMod p) = L.foldl (fun y e =>
      (y - (↑(if e.2.1 < p then e.2.1 else e.2.1-p) : ZMod p)) * (e.2.2 : ZMod p)) x) :
    (↑(L.foldr (fun e v => v*e.1+e.2.1) (t*p+d)) : ZMod p) = x := by
  induction L generalizing x with
  | nil =>
    change (↑(t*p+d) : ZMod p) = x
    change (d : ZMod p) = x at hd
    rw [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,mul_zero,zero_add,hd]
  | cons e l ih =>
    obtain ⟨hb,hg⟩ := h e (by simp)
    have hgi := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hg
    rw [Nat.cast_mul,Nat.cast_one] at hgi
    have hr : (↑(if e.2.1 < p then e.2.1 else e.2.1-p) : ZMod p) = (e.2.1 : ZMod p) := by
      split
      · rfl
      · rename_i hn
        rw [Nat.cast_sub (by omega : p ≤ e.2.1),ZMod.natCast_self,sub_zero]
    rw [List.foldl_cons,hr] at hd
    rw [List.foldr_cons,Nat.cast_add,Nat.cast_mul,ih _ (fun a ha => h a (by simp [ha])) hd,
      mul_assoc,mul_comm (e.2.2 : ZMod p),hgi,mul_one,sub_add_cancel]
