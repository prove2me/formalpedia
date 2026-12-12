-- Prove2me | solution 1 for Molnar2026SmithRandomBallot.lemA3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T04:24:15.591229+00:00
-- url     : https://prove2.me/submissions/cd2df9ac-9fdb-4ff2-b51e-96a255644761

import Mathlib
import Definitions.hex_3a.hex_3f.Def_Molnar2026SmithRandomBallot_Defs

open Molnar2026SmithRandomBallot

variable {α : Type*} [DecidableEq α]

theorem solution {n : ℕ} (G : Finset α → Profile α n → α → ℚ) (A : Finset α)
    (hLot : ∀ R : Profile α n, IsProfileOn A R → IsFullSmith R A → IsLottery A (G A R))
    (hLoc : ∀ (R R' : Profile α n) (a b : α), IsProfileOn A R → IsProfileOn A R' →
      IsFullSmith R A → IsFullSmith R' A → SwapOnOneBallot R R' a b →
      ∀ z ∈ A, z ≠ a → z ≠ b → G A R' z = G A R z)
    (R R' P P' : Profile α n) (a b c d : α) (hab : a ≠ b) (ha : a ∈ A) (hb : b ∈ A)
    (hR : IsProfileOn A R) (hR' : IsProfileOn A R') (hP : IsProfileOn A P)
    (hP' : IsProfileOn A P')
    (hFR : IsFullSmith R A) (hFR' : IsFullSmith R' A) (hFP : IsFullSmith P A)
    (hFP' : IsFullSmith P' A)
    (h1 : SwapOnOneBallot R R' a b) (h2 : SwapOnOneBallot R P c d)
    (h3 : SwapOnOneBallot R' P' c d) (h4 : SwapOnOneBallot P P' a b)
    (hcd : ({c, d} : Finset α) ≠ {a, b}) :
    ∀ z, G A R' z - G A R z = G A P' z - G A P z := by
  have e1 := hLoc R R' a b hR hR' hFR hFR' h1
  have e2 := hLoc R P c d hR hP hFR hFP h2
  have e3 := hLoc R' P' c d hR' hP' hFR' hFP' h3
  have e4 := hLoc P P' a b hP hP' hFP hFP' h4
  obtain ⟨l1, l2, l3⟩ := hLot R hR hFR
  obtain ⟨m1, m2, m3⟩ := hLot R' hR' hFR'
  obtain ⟨p1, p2, p3⟩ := hLot P hP hFP
  obtain ⟨q1, q2, q3⟩ := hLot P' hP' hFP'
  -- sums of differences over A
  have sx : ∀ (S T : Profile α n), ∑ x ∈ A, G A S x = 1 → ∑ x ∈ A, G A T x = 1 →
      ∑ x ∈ A, (G A T x - G A S x) = 0 := by
    intro S T hS hT; rw [Finset.sum_sub_distrib, hS, hT]; ring
  have sX := sx R R' l3 m3
  have sY := sx P P' p3 q3
  -- two-point sums
  have two : ∀ f : α → ℚ, (∀ z ∈ A, z ≠ a → z ≠ b → f z = 0) → ∑ x ∈ A, f x = 0 →
      f a + f b = 0 := by
    intro f hf hs
    have : ∑ x ∈ A, f x = f a + f b := by
      rw [← Finset.sum_subset (s₁ := ({a, b} : Finset α)) (s₂ := A)]
      · rw [Finset.sum_pair hab]
      · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      · intro x hx hx'
        simp at hx'
        exact hf x hx hx'.1 hx'.2
    linarith
  have tx := two (fun x => G A R' x - G A R x)
    (fun z hz h1 h2 => by simp [e1 z hz h1 h2]) sX
  have ty := two (fun x => G A P' x - G A P x)
    (fun z hz h1 h2 => by simp [e4 z hz h1 h2]) sY
  intro z
  by_cases hz : z ∈ A
  swap
  · rw [l2 z hz, m2 z hz, p2 z hz, q2 z hz]
  by_cases hza : z = a
  · subst hza
    -- either a ∉ {c,d}, or b ∉ {c,d}
    by_cases hac : z = c ∨ z = d
    · -- then b ∉ {c,d}
      have hbc : b ≠ c ∧ b ≠ d := by
        by_contra hcon
        apply hcd
        have : (b = c ∨ b = d) := by tauto
        rcases hac with h | h <;> rcases this with h' | h' <;> subst_vars <;>
          first | exact absurd rfl hab | exact absurd h' hab | (ext x; simp; try tauto) 
      have hb1 := e2 b hb hbc.1 hbc.2
      have hb2 := e3 b hb hbc.1 hbc.2
      linarith
    · push_neg at hac
      have h5 := e2 z hz hac.1 hac.2
      have h6 := e3 z hz hac.1 hac.2
      linarith
  by_cases hzb : z = b
  · subst hzb
    by_cases hbc : z = c ∨ z = d
    · have hac : a ≠ c ∧ a ≠ d := by
        by_contra hcon
        apply hcd
        have : (a = c ∨ a = d) := by tauto
        rcases hbc with h | h <;> rcases this with h' | h' <;> subst_vars <;>
          first | exact absurd rfl hab | exact absurd h' hab | (ext x; simp; try tauto)
      have hb1 := e2 a ha hac.1 hac.2
      have hb2 := e3 a ha hac.1 hac.2
      linarith
    · push_neg at hbc
      have h5 := e2 z hz hbc.1 hbc.2
      have h6 := e3 z hz hbc.1 hbc.2
      linarith
  · rw [e1 z hz hza hzb, e4 z hz hza hzb]; ring

