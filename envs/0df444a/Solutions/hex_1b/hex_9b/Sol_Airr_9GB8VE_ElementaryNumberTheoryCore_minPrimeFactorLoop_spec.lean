-- Prove2me | solution 1 for Airr_9GB8VE.ElementaryNumberTheoryCore.minPrimeFactorLoop_spec
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:58:34.233287+00:00
-- url     : https://prove2.me/submissions/1195fbcb-64bf-4661-aa90-d8332e4e0449

import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem solution (n d fuel : Nat) (hd : 2 ≤ d) (hn : d ≤ n) (hfuel : n < d + fuel)
    (hno : ∀ k, 2 ≤ k → k < d → ¬(k ∣ n)) :
    let p := minPrimeFactorLoop n d fuel
    IsPrime p ∧ p ∣ n ∧ ∀ k, 2 ≤ k → k < p → ¬(k ∣ n) := by
  induction fuel generalizing d with
  | zero => omega
  | succ fuel ih =>
    simp only [minPrimeFactorLoop]
    by_cases hgt : d * d > n
    · simp only [hgt, ↓reduceIte]
      have hpn : IsPrime n := by
        refine ⟨by omega, fun k hk => ?_⟩
        by_cases hk1 : k = 1
        · exact Or.inl hk1
        · by_cases hkn : k = n
          · exact Or.inr hkn
          · exfalso
            rcases hk with ⟨q, hq⟩
            have hk2 : 2 ≤ k := by
              by_cases h0 : k = 0
              · subst h0; simp at hq; omega
              · omega
            have hq2 : 2 ≤ q := by
              by_cases h0 : q = 0
              · subst h0; simp at hq; omega
              · by_cases h1 : q = 1
                · subst h1; simp at hq; omega
                · omega
            by_cases hkq : k ≤ q
            · have hk_lt : k < d := by
                by_cases hlt : k < d
                · exact hlt
                · have h1 : d * d ≤ k * k := Nat.mul_le_mul (by omega) (by omega)
                  have h2 : k * k ≤ k * q := Nat.mul_le_mul_left k hkq
                  omega
              exact hno k hk2 hk_lt ⟨q, hq⟩
            · have hq_lt : q < d := by
                by_cases hlt : q < d
                · exact hlt
                · have h1 : d * d ≤ q * q := Nat.mul_le_mul (by omega) (by omega)
                  have h2 : q * q ≤ k * q := Nat.mul_le_mul_right q (by omega)
                  omega
              exact hno q hq2 hq_lt ⟨k, by rw [hq, Nat.mul_comm]⟩
      refine ⟨hpn, Nat.dvd_refl n, fun k hk2 hkn hdvd => ?_⟩
      rcases hpn.2 k hdvd with h1 | h2 <;> omega
    · simp only [hgt, ↓reduceIte]
      by_cases hdvd : (n % d == 0) = true
      · simp only [hdvd, ↓reduceIte]
        have hddvd : d ∣ n := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hdvd)
        have hpd : IsPrime d := by
          refine ⟨hd, fun k hk => ?_⟩
          by_cases hk1 : k = 1
          · exact Or.inl hk1
          · by_cases hkd : k = d
            · exact Or.inr hkd
            · exfalso
              have hk_pos : 0 < k := by
                rcases hk with ⟨q, hq⟩
                by_cases h0 : k = 0
                · subst h0; simp at hq; omega
                · omega
              have hk_lt : k < d := by
                have := Nat.le_of_dvd (by omega) hk
                omega
              exact hno k (by omega) hk_lt (Nat.dvd_trans hk hddvd)
        exact ⟨hpd, hddvd, hno⟩
      · simp only [hdvd, Bool.false_eq_true, ↓reduceIte]
        have hnd : ¬(d ∣ n) := fun h => hdvd (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd h))
        have hd1_le : d + 1 ≤ n := by
          by_cases hdn : d = n
          · subst hdn; exact absurd (Nat.dvd_refl d) hnd
          · omega
        exact ih (d + 1) (by omega) hd1_le (by omega) (fun k hk2 hkd => by
          by_cases hkd' : k = d
          · subst hkd'; exact hnd
          · exact hno k hk2 (by omega))
