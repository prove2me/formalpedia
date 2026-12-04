-- Prove2me | solution 1 for LefebvreLemmas.alg_idempotent_eigenvalue
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:41:33.948483+00:00
-- url     : https://prove2.me/submissions/849e9317-971d-4a98-81f6-6b3230d50020

import Mathlib

set_option autoImplicit false

theorem solution {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n K) (hA : A * A = A) (μ : K) (v : n → K) (hv : v ≠ 0)
    (hμ : A.mulVec v = μ • v) : μ = 0 ∨ μ = 1 := by
  have h1 : (A * A).mulVec v = (μ * μ) • v := by
    rw [← Matrix.mulVec_mulVec, hμ, Matrix.mulVec_smul, hμ, smul_smul]
  rw [hA, hμ] at h1
  have h2 : (μ - μ * μ) • v = 0 := by rw [sub_smul, h1, sub_self]
  rcases smul_eq_zero.mp h2 with h | h
  · have h' : μ * (1 - μ) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h' with h'' | h''
    · exact Or.inl h''
    · exact Or.inr (by linear_combination -h'')
  · exact absurd h hv
