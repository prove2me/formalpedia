-- Prove2me | solution 1 for Cycbp.inSig_of_gt
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T23:04:03.460395+00:00
-- url     : https://prove2.me/submissions/3911ce00-9b28-4798-834c-63034e1c66aa

import Definitions.hex_6b.hex_26.Def_Cycbp_Sylvester
import Theorems.hex_7a.hex_a4.Thm_Cycbp_inSig_iff_closure

namespace Cycbp

theorem coprime_sub_two {k : ℕ} (hk : 5 ≤ k) (hodd : Odd k) : Nat.Coprime (k - 2) k := by
  have h2 : Nat.gcd (k - 2) k ∣ 2 := by
    have := Nat.dvd_sub (Nat.gcd_dvd_right (k - 2) k) (Nat.gcd_dvd_left (k - 2) k)
    rwa [show k - (k - 2) = 2 by omega] at this
  rcases (Nat.dvd_prime Nat.prime_two).mp h2 with h | h
  · exact h
  · exfalso
    have : 2 ∣ k := h ▸ Nat.gcd_dvd_right (k - 2) k
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr this)

theorem F_eq_frob {k : ℕ} (hk : 5 ≤ k) : (k - 2) * k - (k - 2) - k = F k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 5 := ⟨k - 5, by omega⟩
  unfold F
  have e1 : (j + 5 - 2) * (j + 5) = j * j + 8 * j + 15 := by
    rw [show j + 5 - 2 = j + 3 by omega]; ring
  have e2 : (j + 5) ^ 2 = j * j + 10 * j + 25 := by ring
  rw [e1, e2]
  omega

end Cycbp

open Cycbp

/-- **Sylvester (b).** Every integer `X > F` lies in Σ. -/
theorem solution {k : ℕ} (hk : 5 ≤ k) (hodd : Odd k) {X : ℤ} (hX : (F k : ℤ) < X) :
    InSig k X := by
  have h := (frobeniusNumber_iff.mp
    (frobeniusNumber_pair (coprime_sub_two hk hodd) (by omega) (by omega))).2
  rw [F_eq_frob hk] at h
  obtain ⟨Y, rfl⟩ : ∃ Y : ℕ, X = Y := ⟨X.toNat, by omega⟩
  rw [inSig_iff_closure hk]
  exact h Y (by exact_mod_cast hX)
