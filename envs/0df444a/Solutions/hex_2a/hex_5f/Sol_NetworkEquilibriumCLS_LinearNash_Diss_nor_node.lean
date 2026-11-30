-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.Diss.nor_node
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:17:32.416119+00:00
-- url     : https://prove2.me/submissions/7e7ae8e6-225c-4988-8b82-90a9af32ff92

import Theorems.hex_5d.hex_01.Thm_NetworkEquilibriumCLS_LinearNash_localMaxCut_dominated

open Finset NetworkEquilibriumCLS.LinearNash

theorem solution {n : ℕ} (w : Fin n → Fin n → ℕ) (b : Fin n → Bool)
    (hb : NetworkEquilibriumCLS.LinearNash.LocalMaxCut w b) (g a a' t : Fin n) (W : ℕ)
    (h1 : a ≠ a') (h2 : a ≠ t) (h3 : a' ≠ t)
    (ha : NetworkEquilibriumCLS.LinearNash.symW w g a = W) (ha' : NetworkEquilibriumCLS.LinearNash.symW w g a' = W)
    (ht : NetworkEquilibriumCLS.LinearNash.symW w g t = W)
    (hrest : ∑ r ∈ ({a, a', t} : Finset (Fin n))ᶜ, NetworkEquilibriumCLS.LinearNash.symW w g r < W) :
    (b g = b t ↔ (b a ≠ b t ∧ b a' ≠ b t)) := by
  have hS : ∀ c : Bool, ∑ r ∈ ({a, a', t} : Finset (Fin n)).filter (fun r => b r = c), symW w g r =
      (if b a = c then W else 0) + (if b a' = c then W else 0) + (if b t = c then W else 0) := by
    intro c
    rw [Finset.sum_filter, Finset.sum_insert (by simp [h1, h2]), Finset.sum_insert (by simp [h3]),
      Finset.sum_singleton, ha, ha', ht]
    ring
  have key := localMaxCut_dominated w b hb g ({a, a', t} : Finset (Fin n))
  generalize hR : ∑ r ∈ ({a, a', t} : Finset (Fin n))ᶜ, symW w g r = R at hrest key
  constructor
  · intro hg
    by_contra hcon
    have hnot : b g = !b t := by
      apply key
      rw [hS, hS]
      rcases not_and_or.1 hcon with h | h
      · have e : b a = b t := by simpa using h
        rw [e]
        cases b t <;> cases b a' <;> simp <;> omega
      · have e : b a' = b t := by simpa using h
        rw [e]
        cases b t <;> cases b a <;> simp <;> omega
    rw [hg] at hnot; cases hbt : b t <;> simp [hbt] at hnot
  · rintro ⟨hA, hA'⟩
    have e1 : b a = !b t := by revert hA; cases b a <;> cases b t <;> decide
    have e2 : b a' = !b t := by revert hA'; cases b a' <;> cases b t <;> decide
    have : b g = !!b t := by
      apply key
      rw [hS, hS, e1, e2]
      cases b t <;> simp <;> omega
    simpa using this
