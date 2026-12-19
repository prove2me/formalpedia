-- Prove2me | solution 1 for ChoresWMMS.small_jobs_greedy_packing
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:53:11.862117+00:00
-- url     : https://prove2.me/submissions/f74a02d4-209e-4b77-bf45-433d1fb6f5d0

import Mathlib

open Finset

theorem solution {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [DecidableEq M]
    (C ℓ : N → ℝ) (p : M → ℝ) (ε : ℝ) (S : Finset M)
    (hp0 : ∀ e ∈ S, 0 ≤ p e) (hsmall : ∀ e ∈ S, ∀ k, p e ≤ ε * C k)
    (hℓ : ∀ k, ℓ k ≤ (1 + ε) * C k)
    (htot : ∑ k, ℓ k + ∑ e ∈ S, p e ≤ ∑ k, C k) :
    ∃ A : M → N, ∀ k, ℓ k + ∑ e ∈ S.filter (fun e => A e = k), p e ≤ (1 + ε) * C k := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨k0⟩ := (inferInstance : Nonempty N)
    exact ⟨fun _ => k0, fun k => by simpa using hℓ k⟩
  | insert a S ha ih =>
    have hpa : 0 ≤ p a := hp0 a (mem_insert_self a S)
    obtain ⟨A, hA⟩ := ih (fun e he => hp0 e (mem_insert_of_mem he))
      (fun e he => hsmall e (mem_insert_of_mem he)) (by
        rw [sum_insert ha] at htot; linarith)
    -- current loads
    set L : N → ℝ := fun k => ℓ k + ∑ e ∈ S.filter (fun e => A e = k), p e with hL
    have hsumL : ∑ k, L k = ∑ k, ℓ k + ∑ e ∈ S, p e := by
      simp only [hL, sum_add_distrib]
      congr 1
      rw [sum_comm' (t' := S) (s' := fun e => {A e})]
      · simp
      · intro k e; simp only [mem_filter, mem_univ, true_and, mem_singleton]; constructor
        · rintro ⟨h1, h2⟩; exact ⟨by first | exact h2.symm | exact h1.symm, by first | exact h1 | exact h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨by first | exact h2 | exact h1, by first | exact h1.symm | exact h2.symm⟩
    have hroom : ∃ k0, L k0 ≤ C k0 := by
      by_contra h; push Not at h
      have : ∑ k, C k < ∑ k, L k := sum_lt_sum_of_nonempty univ_nonempty fun k _ => h k
      rw [sum_insert ha] at htot
      linarith
    obtain ⟨k0, hk0⟩ := hroom
    refine ⟨Function.update A a k0, fun k => ?_⟩
    have hfil : ∀ k, (insert a S).filter (fun e => Function.update A a k0 e = k) =
        (if k0 = k then insert a (S.filter fun e => A e = k) else S.filter fun e => A e = k) := by
      intro k
      ext e
      by_cases hea : e = a
      · subst hea; split_ifs with h <;> simp [h, ha]
      · have hS : Function.update A a k0 e = A e := Function.update_of_ne hea _ _
        split_ifs with h <;> simp [hea]
    rw [hfil k]
    split_ifs with h
    · subst h
      rw [sum_insert (by simp [ha])]
      have := hsmall a (mem_insert_self a S) k0
      show ℓ k0 + (p a + ∑ e ∈ S.filter (fun e => A e = k0), p e) ≤ (1 + ε) * C k0
      have hk0' : ℓ k0 + ∑ e ∈ S.filter (fun e => A e = k0), p e ≤ C k0 := hk0
      linarith
    · exact hA k
