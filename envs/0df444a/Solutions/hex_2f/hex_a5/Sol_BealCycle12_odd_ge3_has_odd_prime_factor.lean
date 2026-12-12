-- Prove2me | solution 1 for BealCycle12.odd_ge3_has_odd_prime_factor
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T13:46:41.45623+00:00
-- url     : https://prove2.me/submissions/c19448db-da31-4cac-b540-b00d6039c9f1

import Definitions.hex_53.hex_40.Def_BealCycle12_974SEE

open BealCycle12

theorem solution (n : Nat) (hn : n >= 3) (hodd : n % 2 = 1) :
    ∃ p : Nat, p >= 3 ∧ p % 2 = 1 ∧ p ∣ n ∧ ∀ d : Nat, 2 ≤ d → d < p → ¬(d ∣ n) := by
  let rec findDiv (d : Nat) (hd : d ≥ 2) (hnone : ∀ t, 2 ≤ t → t < d → ¬(t ∣ n))
      (fuel : Nat) (hcov : d + fuel ≥ n) :
      ∃ p : Nat, p >= 3 ∧ p % 2 = 1 ∧ p ∣ n ∧ ∀ t : Nat, 2 ≤ t → t < p → ¬(t ∣ n) := by
    match fuel with
    | 0 =>
      refine ⟨n, hn, hodd, Nat.dvd_refl n, ?_⟩
      intro t ht1 ht2
      exact hnone t ht1 (by omega)
    | fuel' + 1 =>
      if hdiv : d ∣ n then
        have hd_odd : d % 2 = 1 := by
          rcases hdiv with ⟨q, hq⟩
          if hd2 : d % 2 = 0 then
            have hmod : n % 2 = 0 := by
              rw [hq, Nat.mul_mod, hd2]
              simp
            omega
          else
            omega
        have hd_ge3 : d ≥ 3 := by omega
        exact ⟨d, hd_ge3, hd_odd, hdiv, hnone⟩
      else
        exact findDiv (d + 1) (by omega) (fun t ht1 ht2 => by
          if hteq : t = d then
            subst hteq; exact hdiv
          else
            exact hnone t ht1 (by omega)) fuel' (by omega)
  exact findDiv 2 (Nat.le_refl 2) (fun _ ht1 ht2 => by omega) n (by omega)
