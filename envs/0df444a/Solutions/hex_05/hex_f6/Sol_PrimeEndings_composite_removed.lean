-- Prove2me | solution 1 for PrimeEndings.composite_removed
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T06:06:47.741078+00:00
-- url     : https://prove2.me/submissions/cef9f145-0ef5-4ebd-96df-b1f46b9e1d52

import Definitions.hex_5b.hex_45.Def_PrimeEndings_Defs
import Mathlib
set_option autoImplicit false

open PrimeEndings

namespace PrimeEndings

theorem minFac_ne_two_five {n : ℕ} (hc : Nat.Coprime n 10) :
    n.minFac ≠ 2 ∧ n.minFac ≠ 5 := by
  have hd : n.minFac ∣ n := Nat.minFac_dvd n
  have hcop : Nat.Coprime n.minFac 10 := Nat.Coprime.coprime_dvd_left hd hc
  constructor <;> intro h <;> rw [h] at hcop <;> norm_num at hcop

theorem composite_removed_core (P n : ℕ) (h5 : 5 < n) (hc : Nat.Coprime n 10) (hnp : ¬ n.Prime)
    (hle : n.minFac ≤ P) : ¬ Alive P n := by
  rintro ⟨-, -, h⟩
  have hq : n.minFac.Prime := Nat.minFac_prime (by omega)
  obtain ⟨h2, h5'⟩ := minFac_ne_two_five hc
  obtain ⟨k, hk⟩ : n.minFac ∣ n := Nat.minFac_dvd n
  have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hkq : n.minFac ≤ k := by
    have hmul : n.minFac * n.minFac ≤ n.minFac * k := by rw [← hk]; nlinarith [hsq]
    exact Nat.le_of_mul_le_mul_left hmul hq.pos
  have hkc : Nat.Coprime k 10 :=
    Nat.Coprime.coprime_dvd_left (Dvd.intro_left _ hk.symm) hc
  exact h n.minFac k hq (by have := hq.two_le; omega) h5' hle hkc hkq hk.symm

end PrimeEndings

open PrimeEndings in
theorem solution (P n : ℕ) (h5 : 5 < n) (hc : Nat.Coprime n 10) (hnp : ¬ n.Prime)
    (hle : n.minFac ≤ P) : ¬ Alive P n := by
  first
  | exact PrimeEndings.composite_removed_core P n h5 hc hnp hle
