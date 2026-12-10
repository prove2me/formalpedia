-- Prove2me | solution 1 for MindUpload.FirstStop.exactUpperStoppingLooks
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-10T01:39:38.835101+00:00
-- url     : https://prove2.me/submissions/1704dfb4-c253-449d-8f25-cfc5f48b10f1

import Mathlib.Data.Int.Basic
import Mathlib.Tactic

theorem solution (L U s : ℤ) (n : ℕ)
    (hL : L < s) (hU : s < U) :
    (∃ f : ℕ → ℤ, f 0 = s ∧ f n = U ∧
      ∀ i : ℕ, i < n → (L < f i ∧ f i < U) ∧
        (f (i+1) = f i + 1 ∨ f (i+1) = f i - 1)) ↔
    U-s ≤ (n : ℤ) ∧ ((n : ℤ)-(U-s)) % 2 = 0 ∧
      (U-L = 2 → n = 1) := by
  constructor
  · rintro ⟨f, hf0, hfn, hfstep⟩
    have hclaim : ∀ i : ℕ, i ≤ n →
        f i - s ≤ (i : ℤ) ∧ -(i : ℤ) ≤ f i - s ∧
          ((i : ℤ) - (f i - s)) % 2 = 0 := by
      intro i
      induction i with
      | zero =>
        intro _
        simp [hf0]
      | succ i ih =>
        intro hi
        have hlt : i < n := by omega
        have ih' := ih (by omega)
        obtain ⟨hb, hstep⟩ := hfstep i hlt
        rcases hstep with h | h <;> omega
    have hfin := hclaim n le_rfl
    rw [hfn] at hfin
    refine ⟨by omega, by omega, ?_⟩
    intro hUL
    have hconst : ∀ i : ℕ, i < n → f i = s := by
      intro i hi
      obtain ⟨hb, -⟩ := hfstep i hi
      omega
    have hn1 : 1 ≤ n := by
      by_contra h
      have hn0 : n = 0 := by omega
      rw [hn0] at hfn
      omega
    by_contra hne
    have h2 : 1 < n := by omega
    have hf1 := hconst 1 h2
    obtain ⟨-, hstep⟩ := hfstep 0 hn1
    rw [hf1, hf0] at hstep
    rcases hstep with h | h <;> omega
  · rintro ⟨hle, hpar, hthird⟩
    have hdpos : 0 < U - s := by omega
    have hdvd : (2 : ℤ) ∣ (n : ℤ) - (U - s) := by omega
    obtain ⟨kz, hkz⟩ := hdvd
    have hkz_nonneg : 0 ≤ kz := by omega
    obtain ⟨k, hk_cast⟩ : ∃ k : ℕ, (k : ℤ) = kz :=
      ⟨kz.toNat, Int.toNat_of_nonneg hkz_nonneg⟩
    have hdNat : (((U - s).toNat : ℕ) : ℤ) = U - s :=
      Int.toNat_of_nonneg (by omega)
    have hn_eq : n = (U - s).toNat + 2 * k := by
      have h1 : (n : ℤ) = ((U - s).toNat + 2 * k : ℕ) := by
        push_cast
        rw [hdNat, hk_cast]
        omega
      exact_mod_cast h1
    by_cases hd : 2 ≤ U - s
    · -- Cas d ≥ 2 : paires (+1,-1) puis montée droite.
      refine ⟨fun i => if i ≤ 2 * k then s + ((i % 2 : ℕ) : ℤ)
        else s + ((i : ℤ) - (2 * (k : ℤ))), ?_, ?_, ?_⟩
      · simp
      · have hgt : ¬ n ≤ 2 * k := by
          rw [hn_eq]
          have : 0 < (U - s).toNat := by omega
          omega
        simp only [hgt, if_false]
        have h2 : (n : ℤ) - 2 * (k : ℤ) = U - s := by
          rw [hn_eq] at *
          push_cast at *
          omega
        omega
      · intro i hi
        dsimp only
        have hparity : i % 2 = 0 ∨ i % 2 = 1 := by omega
        have hparity1 : (i + 1) % 2 = 0 ∨ (i + 1) % 2 = 1 := by omega
        by_cases h1 : i ≤ 2 * k
        · have hfi : (if i ≤ 2 * k then s + ((i % 2 : ℕ) : ℤ)
              else s + ((i : ℤ) - (2 * (k : ℤ)))) = s + ((i % 2 : ℕ) : ℤ) :=
            if_pos h1
          constructor
          · rw [hfi]
            rcases hparity with h | h <;> simp [h] <;> omega
          · by_cases hlt : i < 2 * k
            · have h1' : i + 1 ≤ 2 * k := by omega
              have hf1 : (if i + 1 ≤ 2 * k then s + (((i + 1) % 2 : ℕ) : ℤ)
                  else s + (((i + 1 : ℕ) : ℤ) - (2 * (k : ℤ))))
                  = s + (((i + 1) % 2 : ℕ) : ℤ) := if_pos h1'
              rw [hf1, hfi]
              rcases hparity with h | h <;> rcases hparity1 with h2 | h2 <;>
                simp only [h, h2, Nat.cast_zero, Nat.cast_one] <;> omega
            · have hieq : i = 2 * k := by omega
              have hgt : ¬ i + 1 ≤ 2 * k := by omega
              have hf1 : (if i + 1 ≤ 2 * k then s + (((i + 1) % 2 : ℕ) : ℤ)
                  else s + (((i + 1 : ℕ) : ℤ) - (2 * (k : ℤ))))
                  = s + (((i + 1 : ℕ) : ℤ) - (2 * (k : ℤ))) := if_neg hgt
              rw [hf1, hfi]
              have hmod : i % 2 = 0 := by omega
              simp [hieq]
        · have hfi : (if i ≤ 2 * k then s + ((i % 2 : ℕ) : ℤ)
              else s + ((i : ℤ) - (2 * (k : ℤ))))
              = s + ((i : ℤ) - (2 * (k : ℤ))) := if_neg h1
          have hgt1 : ¬ i + 1 ≤ 2 * k := by omega
          have hf1 : (if i + 1 ≤ 2 * k then s + (((i + 1) % 2 : ℕ) : ℤ)
              else s + (((i + 1 : ℕ) : ℤ) - (2 * (k : ℤ))))
              = s + (((i + 1 : ℕ) : ℤ) - (2 * (k : ℤ))) := if_neg hgt1
          constructor
          · rw [hfi]
            have hcast : (n : ℤ) = ((U - s).toNat + 2 * k : ℕ) := by
              exact_mod_cast hn_eq
            push_cast at hcast
            rw [hdNat] at hcast
            omega
          · rw [hf1, hfi]
            left
            push_cast
            ring
    · -- Cas d = 1.
      have hd1 : U - s = 1 := by omega
      by_cases hwide : U - L = 2
      · have hn1 : n = 1 := hthird hwide
        refine ⟨fun i => s + (i : ℤ), by simp, ?_, ?_⟩
        · rw [hn1]
          simp
          omega
        · intro i hi
          rw [hn1] at hi
          have hi0 : i = 0 := by omega
          subst hi0
          simp only [Nat.cast_zero, add_zero]
          constructor
          · omega
          · left
            simp
      · -- Paires (-1,+1) puis pas final.
        have hgtL : L < s - 1 := by omega
        refine ⟨fun i => if i ≤ 2 * k then s - ((i % 2 : ℕ) : ℤ)
          else s + ((i : ℤ) - (2 * (k : ℤ))), ?_, ?_, ?_⟩
        · simp
        · have hgt : ¬ n ≤ 2 * k := by
            rw [hn_eq]
            have hpos : 0 < (U - s).toNat := by omega
            omega
          simp only [hgt, if_false]
          have h2 : (n : ℤ) - 2 * (k : ℤ) = U - s := by
            rw [hn_eq] at *
            push_cast at *
            omega
          omega
        · intro i hi
          dsimp only
          have hparity : i % 2 = 0 ∨ i % 2 = 1 := by omega
          have hparity1 : (i + 1) % 2 = 0 ∨ (i + 1) % 2 = 1 := by omega
          by_cases h1 : i ≤ 2 * k
          · have hfi : (if i ≤ 2 * k then s - ((i % 2 : ℕ) : ℤ)
                else s + ((i : ℤ) - (2 * (k : ℤ)))) = s - ((i % 2 : ℕ) : ℤ) :=
              if_pos h1
            constructor
            · rw [hfi]
              rcases hparity with h | h <;> simp [h] <;> omega
            · by_cases hlt : i < 2 * k
              · have h1' : i + 1 ≤ 2 * k := by omega
                have hf1 : (if i + 1 ≤ 2 * k then s - (((i + 1) % 2 : ℕ) : ℤ)
                    else s + (((i + 1 : ℕ) : ℤ) - (2 * (k : ℤ))))
                    = s - (((i + 1) % 2 : ℕ) : ℤ) := if_pos h1'
                rw [hf1, hfi]
                rcases hparity with h | h <;> rcases hparity1 with h2 | h2 <;>
                  simp only [h, h2, Nat.cast_zero, Nat.cast_one] <;> omega
              · have hieq : i = 2 * k := by omega
                have hgt : ¬ i + 1 ≤ 2 * k := by omega
                have hf1 : (if i + 1 ≤ 2 * k then s - (((i + 1) % 2 : ℕ) : ℤ)
                    else s + (((i + 1 : ℕ) : ℤ) - (2 * (k : ℤ))))
                    = s + (((i + 1 : ℕ) : ℤ) - (2 * (k : ℤ))) := if_neg hgt
                rw [hf1, hfi]
                have hmod : i % 2 = 0 := by omega
                have hcast : ((i + 1 : ℕ) : ℤ) - 2 * (k : ℤ) = 1 := by
                  rw [hieq]
                  push_cast
                  ring
                simp [hmod]
                omega
          · have hfi : (if i ≤ 2 * k then s - ((i % 2 : ℕ) : ℤ)
                else s + ((i : ℤ) - (2 * (k : ℤ))))
                = s + ((i : ℤ) - (2 * (k : ℤ))) := if_neg h1
            have hgt1 : ¬ i + 1 ≤ 2 * k := by omega
            have hf1 : (if i + 1 ≤ 2 * k then s - (((i + 1) % 2 : ℕ) : ℤ)
                else s + (((i + 1 : ℕ) : ℤ) - (2 * (k : ℤ))))
                = s + (((i + 1 : ℕ) : ℤ) - (2 * (k : ℤ))) := if_neg hgt1
            constructor
            · rw [hfi]
              have hcast : (n : ℤ) = ((U - s).toNat + 2 * k : ℕ) := by
                exact_mod_cast hn_eq
              push_cast at hcast
              rw [hdNat] at hcast
              omega
            · rw [hf1, hfi]
              left
              push_cast
              ring
