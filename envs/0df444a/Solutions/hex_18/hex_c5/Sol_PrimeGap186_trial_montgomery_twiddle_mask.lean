-- Prove2me | solution 1 for PrimeGap186.trial_montgomery_twiddle_mask
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T15:32:28.188154+00:00
-- url     : https://prove2.me/submissions/9d0b5f82-b91c-4d09-abe7-9e8affdd10a2

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory Set PrimeGap186
theorem solution (p x : ℕ) (hp : 0 < p) (y : ZMod p)
    (hx : (x : ZMod p)^(2^18 : ℕ) = 1) (hy : (x : ZMod p)*y = 1) :
    let tw : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) (2^64%p) (fun _ z => z*x%p)
    ∀ i : ℕ, i < 2^18 →
      let j : ℕ := (2^32-i) &&& (2^18-1)
      tw i < p ∧ (Nat.cast (tw i) : ZMod p) = (2^64 : ZMod p)*(x : ZMod p)^i ∧
      j < 2^18 ∧ (Nat.cast (tw j) : ZMod p) = (2^64 : ZMod p)*y^i := by
  intro tw
  have ht (i : ℕ) : tw i < p ∧ (Nat.cast (tw i) : ZMod p) = (2^64 : ZMod p)*(x : ZMod p)^i := by
    induction i with
    | zero =>
      change 2^64%p < p ∧ ((Nat.cast (2^64%p : ℕ)) : ZMod p) = _
      exact ⟨Nat.mod_lt _ hp, by rw [ZMod.natCast_mod,Nat.cast_pow,Nat.cast_ofNat,pow_zero,mul_one]⟩
    | succ i ih =>
      change tw i*x%p < p ∧ ((Nat.cast (tw i*x%p : ℕ)) : ZMod p) = _
      exact ⟨Nat.mod_lt _ hp, by rw [ZMod.natCast_mod,Nat.cast_mul,ih.2,pow_succ (x : ZMod p),mul_assoc]⟩
  intro i hi j
  have hj : j = (2^18-i)%2^18 := by
    unfold j
    rw [Nat.and_two_pow_sub_one_eq_mod,show 2^32-i = (2^18-i)+2^18*16383 by omega,
      Nat.add_mul_mod_self_left]
  refine ⟨(ht i).1,(ht i).2,by rw [hj]; exact Nat.mod_lt _ (by decide), ?_⟩
  rw [(ht j).2,hj]
  congr 1
  by_cases h : i = 0
  · simp [h]
  rw [Nat.mod_eq_of_lt (show 2^18-i < 2^18 by omega)]
  have h1 : (x : ZMod p)^i * y^i = 1 := by rw [←mul_pow,hy,one_pow]
  have h2 : (x : ZMod p)^i * (x : ZMod p)^(2^18-i) = 1 := by
    rw [←pow_add,Nat.add_sub_of_le hi.le,hx]
  calc
    _ = ((x : ZMod p)^i*y^i)*(x : ZMod p)^(2^18-i) := by rw [h1,one_mul]
    _ = _ := by rw [mul_right_comm,h2,one_mul]
