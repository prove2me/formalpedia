-- Prove2me | solution 1 for FairTeamContracts.proposition_2_5
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:22:09.362364+00:00
-- url     : https://prove2.me/submissions/df1860c4-88fa-469c-b974-02fc1da3277d

import Definitions.hex_62.hex_49.Def_FairTeamContracts_IsSuccessFn
import Definitions.hex_7a.hex_b6.Def_FairTeamContracts_IsTeamContract
import Definitions.hex_64.hex_9d.Def_FairTeamContracts_IsFeasible
import Definitions.hex_e1.hex_fb.Def_FairTeamContracts_IsPNE
import Definitions.hex_a0.hex_62.Def_SubsamplingSM_Offline_IsSubmodular

set_option autoImplicit false

open FairTeamContracts

theorem solution {n : ℕ} (f : Finset (Fin n) → ℝ) (c : Fin n → ℝ)
    (hf : IsSuccessFn f) (hsub : SubsamplingSM.Offline.IsSubmodular f) (hc : ∀ i, 0 ≤ c i)
    (S : Finset (Fin n)) (α : Fin n → ℝ) (hα : IsTeamContract S α) (hfeas : IsFeasible f c S α)
    (i j : Fin n) (hi : i ∈ S) (hj : j ∈ S) :
    ∃! E : Finset (Fin n), IsPNE f c S (α ∘ Equiv.swap i j) E := by
  classical
  have hsingle (β : Fin n → ℝ) (q : Fin n) (hq : q ∈ S)
      (hβ : ∀ k ∈ S, k ≠ q → α k ≤ β k) :
      ∃! E : Finset (Fin n), IsPNE f c S β E := by
    have hcontrib (k : Fin n) (hk : k ∈ S) (hkq : k ≠ q)
        (B : Finset (Fin n)) (hBS : B ⊆ S) (hkB : k ∉ B) :
        β k * f (insert k B) - c k ≥ β k * f B := by
      have hDR := hsub B (S.erase k) k (Finset.subset_erase.mpr ⟨hBS, hkB⟩)
        (Finset.notMem_erase _ _)
      rw [Finset.insert_erase hk] at hDR
      have hnonneg : 0 ≤ f S - f (S.erase k) :=
        sub_nonneg.mpr (hf.1 _ _ (Finset.erase_subset _ _))
      have hβnonneg : 0 ≤ β k := (hα k hk).1.trans (hβ k hk hkq)
      have hweight := mul_le_mul_of_nonneg_right (hβ k hk hkq) hnonneg
      have hgain := mul_le_mul_of_nonneg_left hDR hβnonneg
      have horiginal := hfeas k hk
      nlinarith
    have hfixed (B : Finset (Fin n)) (hBS : B ⊆ S)
        (k : Fin n) (hk : k ∈ B) (hkq : k ≠ q) :
        β k * f B - c k ≥ β k * f (B.erase k) := by
      have hh := hcontrib k (hBS hk) hkq (B.erase k)
        ((Finset.erase_subset _ _).trans hBS) (Finset.notMem_erase _ _)
      rwa [Finset.insert_erase hk] at hh
    have hchoices (B : Finset (Fin n)) (hB : IsPNE f c S β B) :
        B = S ∨ B = S.erase q := by
      have hcontains : ∀ k ∈ S, k ≠ q → k ∈ B := by
        intro k hk hkq
        by_contra hkB
        have hstrict := hB.2.2 k (Finset.mem_sdiff.mpr ⟨hk, hkB⟩)
        exact (not_lt_of_ge (hcontrib k hk hkq B hB.1 hkB)) hstrict
      by_cases hqB : q ∈ B
      · left
        apply Finset.Subset.antisymm hB.1
        intro k hk
        by_cases hkq : k = q
        · simpa [hkq] using hqB
        · exact hcontains k hk hkq
      · right
        apply Finset.Subset.antisymm (Finset.subset_erase.mpr ⟨hB.1, hqB⟩)
        intro k hk
        obtain ⟨hkq, hkS⟩ := Finset.mem_erase.mp hk
        exact hcontains k hkS hkq
    by_cases hgood : β q * f S - c q ≥ β q * f (S.erase q)
    · refine ⟨S, ?_, ?_⟩
      · refine ⟨Finset.Subset.refl _, ?_, ?_⟩
        · intro k hk
          by_cases hkq : k = q
          · simpa [hkq] using hgood
          · exact hfixed S (Finset.Subset.refl _) k hk hkq
        · intro k hk
          have hh := Finset.mem_sdiff.mp hk
          exact (hh.2 hh.1).elim
      · intro B hB
        rcases hchoices B hB with hBS | hBS
        · exact hBS
        · exfalso
          subst B
          have hstrict := hB.2.2 q (Finset.mem_sdiff.mpr ⟨hq, Finset.notMem_erase _ _⟩)
          rw [Finset.insert_erase hq] at hstrict
          exact (not_lt_of_ge hgood) hstrict
    · refine ⟨S.erase q, ?_, ?_⟩
      · refine ⟨Finset.erase_subset _ _, ?_, ?_⟩
        · intro k hk
          exact hfixed (S.erase q) (Finset.erase_subset _ _) k hk (Finset.mem_erase.mp hk).1
        · intro k hk
          obtain ⟨hkS, hknot⟩ := Finset.mem_sdiff.mp hk
          have hkq : k = q := by
            by_contra hne
            exact hknot (Finset.mem_erase.mpr ⟨hne, hkS⟩)
          subst k
          simpa only [Finset.insert_erase hq] using lt_of_not_ge hgood
      · intro B hB
        rcases hchoices B hB with hBS | hBS
        · subst B
          exact (hgood (hB.2.1 q hq)).elim
        · exact hBS
  by_cases hij : α i ≤ α j
  · apply hsingle (α ∘ Equiv.swap i j) j hj
    intro k hk hkj
    by_cases hki : k = i
    · subst k
      simpa only [Function.comp_apply, Equiv.swap_apply_left] using hij
    · simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hki hkj]
      exact le_rfl
  · apply hsingle (α ∘ Equiv.swap i j) i hi
    intro k hk hki
    by_cases hkj : k = j
    · subst k
      simpa only [Function.comp_apply, Equiv.swap_apply_right] using (le_of_not_ge hij)
    · simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hki hkj]
      exact le_rfl
