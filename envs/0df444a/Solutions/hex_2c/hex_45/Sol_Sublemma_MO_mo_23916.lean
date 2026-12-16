-- Prove2me | solution 1 for Sublemma.MO.mo_23916
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T19:46:59.139886+00:00
-- url     : https://prove2.me/submissions/de5e727b-5637-4d23-8a16-433141cf8095

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.GCD

set_option autoImplicit false

private theorem tower_key (e : ℕ) (he : e % 622300 = 86500) : 113317 ^ e % 622301 = 151627 := by
  have hp : Nat.Prime 622301 := by norm_num
  have hcop : Nat.Coprime 113317 622301 := by norm_num
  have hF : 113317 ^ 622300 ≡ 1 [MOD 622301] := by
    have := Nat.ModEq.pow_totient hcop
    rw [Nat.totient_prime hp] at this
    exact this
  have hF' : 113317 ^ 622300 % 622301 = 1 := by
    have := hF
    unfold Nat.ModEq at this
    simpa using this
  have hd := (Nat.div_add_mod e 622300).symm
  rw [he] at hd
  rw [hd, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, hF', one_pow]
  decide +kernel

theorem solution : 113317 ^ (202000 ^ 102007) % 622301 = 151627 := by
  apply tower_key
  decide +kernel
