-- Prove2me | solution 1 for Airr_9GB8VE.ElementaryNumberTheoryCore.mobius_mul_prime_of_not_dvd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:59:07.552822+00:00
-- url     : https://prove2.me/submissions/272047ec-093b-41e2-a6ae-5b09ada85df0

import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE
import Theorems.hex_b4.hex_d4.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_dvd_mul_left_of_dvd
import Theorems.hex_1f.hex_26.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_minPrimeFactor_spec
import Theorems.hex_14.hex_21.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_prime_dvd_mul
import Theorems.hex_4e.hex_f3.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_strongInd

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem solution {p m : Nat} (hp : IsPrime p) (hm : 1 ≤ m) (hnd : ¬(p ∣ m)) :
    mobius (p * m) = -(mobius m) := by
  induction m using strongInd generalizing p with
  | _ m ih =>
    have hpm2 : 2 ≤ p * m := by
      have := hp.1
      have := Nat.mul_le_mul_left p hm
      omega
    cases hpm : p * m with
    | zero => omega
    | succ r =>
      cases r with
      | zero => omega
      | succ s =>
        have hspec := minPrimeFactor_spec (s + 2) (by omega)
        let q := minPrimeFactor (s + 2)
        have hq_unfold : mobius (s + 2) =
            if q ∣ ((s + 2) / q) then 0 else -(mobius ((s + 2) / q)) := by
          conv => lhs; unfold mobius
          simp only [hspec.1.1, hspec.2.1, and_self, ↓reduceDIte]
          rfl
        rw [hq_unfold]
        by_cases hqp : q = p
        · have hdiv : (s + 2) / q = m := by
            rw [hqp, ← hpm]; exact Nat.mul_div_right m (by have := hp.1; omega)
          rw [hdiv, hqp]
          simp only [hnd, ↓reduceIte]
        · have hqm : q ∣ m := by
            have hqpm : q ∣ p * m := hpm ▸ hspec.2.1
            rcases prime_dvd_mul hspec.1 hqpm with hqp' | hqm
            · rcases hp.2 q hqp' with h1 | h2
              · have := hspec.1.1; omega
              · exact absurd h2 hqp
            · exact hqm
          rcases hqm with ⟨m', rfl⟩
          have hm'1 : 1 ≤ m' := by
            by_cases h0 : m' = 0
            · subst h0; simp at hm
            · omega
          have hdiv : (s + 2) / q = p * m' := by
            have : s + 2 = q * (p * m') := by rw [← hpm, Nat.mul_left_comm]
            rw [this]
            exact Nat.mul_div_right (p * m') (by have := hspec.1.1; omega)
          have hnd_p_m' : ¬(p ∣ m') := fun hd => hnd (dvd_mul_left_of_dvd hd q)
          have hnd_q_p : ¬(q ∣ p) := by
            intro hd
            rcases hp.2 q hd with h1 | h2
            · have := hspec.1.1; omega
            · exact hqp h2
          have hq_min_m : minPrimeFactor (q * m') = q := by
            have hs2 := minPrimeFactor_spec (q * m') (by
              have := hspec.1.1; have := Nat.mul_le_mul_left q hm'1; omega)
            let q2 := minPrimeFactor (q * m')
            have hle1 : q2 ≤ q := by
              by_cases h : q2 ≤ q
              · exact h
              · exfalso; exact hs2.2.2 q hspec.1.1 (by omega) (Nat.dvd_mul_right q m')
            have hle2 : q ≤ q2 := by
              by_cases h : q ≤ q2
              · exact h
              · exfalso
                have hq2_pm : q2 ∣ s + 2 := by
                  rw [← hpm]; exact dvd_mul_left_of_dvd hs2.2.1 p
                exact hspec.2.2 q2 hs2.1.1 (by omega) hq2_pm
            omega
          have hmob_m : mobius (q * m') = if q ∣ m' then 0 else -(mobius m') := by
            have hqm2 : 2 ≤ q * m' := by
              have := hspec.1.1; have := Nat.mul_le_mul_left q hm'1; omega
            cases hqm_eq : q * m' with
            | zero => omega
            | succ a =>
              cases a with
              | zero => omega
              | succ b =>
                conv => lhs; unfold mobius
                have hmin : minPrimeFactor (b + 2) = q := hqm_eq ▸ hq_min_m
                have hq2 : 2 ≤ q := hspec.1.1
                have hqdvd : q ∣ (b + 2) := hqm_eq ▸ Nat.dvd_mul_right q m'
                have hdiv2 : (b + 2) / q = m' := by
                  rw [← hqm_eq]; exact Nat.mul_div_right m' (by have := hspec.1.1; omega)
                simp only [hmin, hq2, hqdvd, and_self, ↓reduceDIte, hdiv2]
                rfl
          rw [hdiv, hmob_m]
          by_cases hqm' : q ∣ m'
          · have hqpm' : q ∣ p * m' := dvd_mul_left_of_dvd hqm' p
            simp [hqpm', hqm']
          · have hnqpm' : ¬(q ∣ p * m') := by
              intro hd
              rcases prime_dvd_mul hspec.1 hd with h1 | h2
              · exact hnd_q_p h1
              · exact hqm' h2
            simp only [hnqpm', hqm', ↓reduceIte]
            have hlt : m' < q * m' := by
              have := hspec.1.1
              have := Nat.mul_lt_mul_of_pos_right (show 1 < q by omega) (by omega : 0 < m')
              simpa using this
            rw [ih m' hlt hp hm'1 hnd_p_m']
