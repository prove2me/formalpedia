-- Prove2me | solution 1 for PrimeEndings.prime_alive
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T06:06:46.431332+00:00
-- url     : https://prove2.me/submissions/730b141d-0a4f-4545-a8cf-ef15c3dd3ebf

import Definitions.hex_5b.hex_45.Def_PrimeEndings_Defs
import Mathlib
set_option autoImplicit false

open PrimeEndings

namespace PrimeEndings

theorem prime_alive_core (P n : ℕ) (hp : n.Prime) (h5 : 5 < n) : Alive P n := by
  refine ⟨h5, ?_, ?_⟩
  · exact (Nat.Prime.coprime_iff_not_dvd hp).2 fun h => by
      rcases (Nat.Prime.dvd_mul hp).mp (show n ∣ 2 * 5 from h) with h' | h' <;>
        · have := Nat.le_of_dvd (by norm_num) h'; omega
  · intro q k hq hq3 _ _ _ hqk hn
    rcases hp.eq_one_or_self_of_dvd q (Dvd.intro k hn) with h | h
    · omega
    · subst h
      have hk : k = 1 := by
        have := hq.pos
        nlinarith [Nat.eq_of_mul_eq_mul_left this (hn.trans (mul_one q).symm)]
      omega

end PrimeEndings

open PrimeEndings in
theorem solution (P n : ℕ) (hp : n.Prime) (h5 : 5 < n) : Alive P n := by
  first
  | exact PrimeEndings.prime_alive_core P n hp h5
