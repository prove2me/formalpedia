-- Prove2me | solution 1 for Mandelbrot.exists_iterated_preimage_family
-- status  : ACCEPTED   (prove)
-- author  : @LG
-- created : 2026-12-04T21:19:38.144471+00:00
-- url     : https://prove2.me/submissions/0003e314-a88f-4c5c-838c-86c1e139bcdd

import Mathlib
import Theorems.hex_21.hex_81.Thm_Mandelbrot_exists_analytic_sqrt_of_isSimplyConnected

open Set Filter
open scoped Topology
open Mandelbrot

private lemma quadratic_iterate_succ (c : ℂ) (m : ℕ) :
    (fun z ↦ z ^ 2 + c)^[m + 1] 0 = ((fun z ↦ z ^ 2 + c)^[m] 0) ^ 2 + c := by
  rw [Function.iterate_succ_apply']

theorem solution (V : Set ℂ) (hVo : IsOpen V)
    (hVsc : IsSimplyConnected V) (a : ℂ → ℂ) (ha : AnalyticOnNhd ℂ a V)
    (h : ∀ c ∈ V, ∀ N : ℕ, (fun z ↦ z ^ 2 + c)^[N] 0 ≠ a c) (n : ℕ) :
    ∃ S : Set (ℂ → ℂ),
      (∀ g ∈ S, AnalyticOnNhd ℂ g V) ∧
      (∀ g ∈ S, ∀ c ∈ V, (fun z ↦ z ^ 2 + c)^[n] (g c) = a c) ∧
      (∀ g ∈ S, ∀ c ∈ V, ∀ m : ℕ, g c ≠ (fun z ↦ z ^ 2 + c)^[m] 0) ∧
      (∀ g₁ ∈ S, ∀ g₂ ∈ S, ∀ c ∈ V, g₁ c = g₂ c → g₁ = g₂) ∧
      (∀ c ∈ V, ∀ w : ℂ, (fun z ↦ z ^ 2 + c)^[n] w = a c → ∃ g ∈ S, g c = w) := by
  classical
  induction n with
  | zero =>
    refine ⟨{a}, ?_, ?_, ?_, ?_, ?_⟩
    · intro g hg
      rw [Set.mem_singleton_iff] at hg
      subst hg
      exact ha
    · intro g hg c hc
      rw [Set.mem_singleton_iff] at hg
      subst hg
      simp
    · intro g hg c hc m
      rw [Set.mem_singleton_iff] at hg
      subst hg
      exact (h c hc m).symm
    · intro g₁ hg₁ g₂ hg₂ c hc heq
      rw [Set.mem_singleton_iff] at hg₁ hg₂
      rw [hg₁, hg₂]
    · intro c hc w hw
      rw [Function.iterate_zero_apply] at hw
      exact ⟨a, Set.mem_singleton a, hw.symm⟩
  | succ n ih =>
    obtain ⟨S, hS1, hS2, hS3, hS4, hS5⟩ := ih
    -- every `φ ∈ S` avoids the critical value: `φ c ≠ c`
    have hne : ∀ φ ∈ S, ∀ c ∈ V, φ c ≠ c := by
      intro φ hφ c hc heq
      refine hS3 φ hφ c hc 1 ?_
      rw [heq, quadratic_iterate_succ, Function.iterate_zero_apply]
      simp
    -- chosen analytic square-root branch of `φ z - z` for each `φ ∈ S`
    have hexS : ∀ φ ∈ S, ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G V ∧
        (∀ z ∈ V, G z ^ 2 = φ z - z) ∧ (∀ z ∈ V, G z ≠ 0) := by
      intro φ hφ
      have hid : AnalyticOnNhd ℂ (fun z : ℂ => z) V := fun _ _ => analyticAt_id
      have han : AnalyticOnNhd ℂ (fun z => φ z - z) V := hS1 φ hφ |>.sub hid
      have hnz : ∀ z ∈ V, φ z - z ≠ 0 := fun z hz h0 =>
        hne φ hφ z hz (sub_eq_zero.mp h0)
      obtain ⟨G, hG1, hG2⟩ :=
        exists_analytic_sqrt_of_isSimplyConnected hVo hVsc _ han hnz
      refine ⟨G, hG1, hG2, fun z hz h0 => hnz z hz ?_⟩
      rw [← hG2 z hz, h0]
      simp
    -- totalize the choice so that `G` is defined on all functions
    have hex : ∀ φ : ℂ → ℂ, ∃ G : ℂ → ℂ, φ ∈ S →
        AnalyticOnNhd ℂ G V ∧ (∀ z ∈ V, G z ^ 2 = φ z - z) ∧ (∀ z ∈ V, G z ≠ 0) := by
      intro φ
      by_cases hφ : φ ∈ S
      · obtain ⟨G, h1, h2, h3⟩ := hexS φ hφ
        exact ⟨G, fun _ => ⟨h1, h2, h3⟩⟩
      · exact ⟨fun _ => 0, fun hmem => absurd hmem hφ⟩
    choose G hG using hex
    have hG1 : ∀ φ ∈ S, AnalyticOnNhd ℂ (G φ) V := fun φ hφ => (hG φ hφ).1
    have hG2 : ∀ φ ∈ S, ∀ z ∈ V, G φ z ^ 2 = φ z - z := fun φ hφ => (hG φ hφ).2.1
    have hG3 : ∀ φ ∈ S, ∀ z ∈ V, G φ z ≠ 0 := fun φ hφ => (hG φ hφ).2.2
    refine ⟨{g | ∃ φ ∈ S, g = (fun z => G φ z) ∨ g = (fun z => -G φ z)}, ?_, ?_, ?_, ?_, ?_⟩
    · -- analyticity
      rintro g ⟨φ, hφ, rfl | rfl⟩
      · exact hG1 φ hφ
      · exact (hG1 φ hφ).neg
    · -- iterated-preimage identity
      rintro g ⟨φ, hφ, rfl | rfl⟩ c hc
      · show (fun z ↦ z ^ 2 + c)^[n + 1] (G φ c) = a c
        rw [Function.iterate_succ_apply, hG2 φ hφ c hc]
        have h2 : φ c - c + c = φ c := by ring
        rw [h2]
        exact hS2 φ hφ c hc
      · show (fun z ↦ z ^ 2 + c)^[n + 1] (-G φ c) = a c
        rw [Function.iterate_succ_apply, neg_sq, hG2 φ hφ c hc]
        have h2 : φ c - c + c = φ c := by ring
        rw [h2]
        exact hS2 φ hφ c hc
    · -- avoidance of the critical orbit
      rintro g ⟨φ, hφ, rfl | rfl⟩ c hc m hmeq
      · exact hS3 φ hφ c hc (m + 1) (by
          have hme' : G φ c = (fun z ↦ z ^ 2 + c)^[m] 0 := hmeq
          rw [quadratic_iterate_succ, ← hme', hG2 φ hφ c hc]
          ring)
      · exact hS3 φ hφ c hc (m + 1) (by
          have hme' : -G φ c = (fun z ↦ z ^ 2 + c)^[m] 0 := hmeq
          rw [quadratic_iterate_succ, ← hme', neg_sq, hG2 φ hφ c hc]
          ring)
    · -- separation
      rintro g₁ ⟨φ, hφ, rfl | rfl⟩ g₂ ⟨ψ, hψ, rfl | rfl⟩ c hc heq
      · -- `G φ` and `G ψ`
        have heq' : G φ c = G ψ c := heq
        have e1 : φ c = G φ c ^ 2 + c := by rw [hG2 φ hφ c hc]; ring
        have e2 : ψ c = G ψ c ^ 2 + c := by rw [hG2 ψ hψ c hc]; ring
        have hEq : φ = ψ := hS4 φ hφ ψ hψ c hc (by rw [e1, e2, heq'])
        rw [hEq]
      · -- `G φ` and `-G ψ`
        have heq' : G φ c = -G ψ c := heq
        have e1 : φ c = G φ c ^ 2 + c := by rw [hG2 φ hφ c hc]; ring
        have e2 : ψ c = G ψ c ^ 2 + c := by rw [hG2 ψ hψ c hc]; ring
        have hsq : (G φ c) ^ 2 = (G ψ c) ^ 2 := by rw [heq', neg_sq]
        have hEq : φ = ψ := hS4 φ hφ ψ hψ c hc (by rw [e1, e2, ← hsq])
        rw [hEq] at heq'
        have h0 : G ψ c = 0 := by
          have h7 : G ψ c + G ψ c = 0 := by
            have h8 := congrArg (fun t => t + G ψ c) heq'
            simpa using h8
          have h9 : (2:ℂ) * G ψ c = 0 := by rw [two_mul]; exact h7
          rcases mul_eq_zero.mp h9 with hh | hh
          · norm_num at hh
          · exact hh
        exact absurd h0 (hG3 ψ hψ c hc)
      · -- `-G φ` and `G ψ`
        have heq' : -G φ c = G ψ c := heq
        have e1 : φ c = G φ c ^ 2 + c := by rw [hG2 φ hφ c hc]; ring
        have e2 : ψ c = G ψ c ^ 2 + c := by rw [hG2 ψ hψ c hc]; ring
        have hsq : (G φ c) ^ 2 = (G ψ c) ^ 2 := by rw [← heq', neg_sq]
        have hEq : φ = ψ := hS4 φ hφ ψ hψ c hc (by rw [e1, e2, ← hsq])
        rw [hEq] at heq'
        have heq'' : G ψ c = -G ψ c := heq'.symm
        have h0 : G ψ c = 0 := by
          have h7 : G ψ c + G ψ c = 0 := by
            have h8 := congrArg (fun t => t + G ψ c) heq''
            simpa using h8
          have h9 : (2:ℂ) * G ψ c = 0 := by rw [two_mul]; exact h7
          rcases mul_eq_zero.mp h9 with hh | hh
          · norm_num at hh
          · exact hh
        exact absurd h0 (hG3 ψ hψ c hc)
      · -- `-G φ` and `-G ψ`
        have heq' : G φ c = G ψ c := neg_inj.mp heq
        have e1 : φ c = G φ c ^ 2 + c := by rw [hG2 φ hφ c hc]; ring
        have e2 : ψ c = G ψ c ^ 2 + c := by rw [hG2 ψ hψ c hc]; ring
        have hEq : φ = ψ := hS4 φ hφ ψ hψ c hc (by rw [e1, e2, heq'])
        rw [hEq]
    · -- completeness
      intro c hc w hw
      have hw' : (fun z ↦ z ^ 2 + c)^[n] (w ^ 2 + c) = a c := by
        rw [← Function.iterate_succ_apply (fun z ↦ z ^ 2 + c) n w]
        exact hw
      obtain ⟨φ, hφ, hφc⟩ := hS5 c hc _ hw'
      have hGc : (G φ c) ^ 2 = w ^ 2 := by
        rw [hG2 φ hφ c hc, hφc]
        ring
      have hzero : (w + G φ c) * (w - G φ c) = 0 := by
        have h5 := sq_sub_sq w (G φ c)
        rw [hGc, sub_self] at h5
        exact h5.symm
      rcases mul_eq_zero.mp hzero with h | h
      · refine ⟨fun z => -G φ z, ⟨φ, hφ, Or.inr rfl⟩, ?_⟩
        have hwg : w - (-G φ c) = 0 := by rw [sub_neg_eq_add]; exact h
        exact (sub_eq_zero.mp hwg).symm
      · exact ⟨fun z => G φ z, ⟨φ, hφ, Or.inl rfl⟩, (sub_eq_zero.mp h).symm⟩
