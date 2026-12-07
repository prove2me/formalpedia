-- Prove2me | solution 1 for collatz_coalescence_of_affine_certificate
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-07T05:04:02.380574+00:00
-- url     : https://prove2.me/submissions/5c333bbc-d240-43fe-b445-34bea94b55bc

import Mathlib.Data.Nat.Factorization.Basic
import Definitions.hex_98.hex_5d.Def_collatzStepMap
import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_b6.hex_ea.Def_syracuseAffineCertificate
import Theorems.hex_35.hex_f7.Thm_syracuse_descent_of_affine_certificate
import Theorems.hex_9e.hex_e8.Thm_collatz_reaches_syracuse_iterate

open Nat

set_option autoImplicit false

theorem solution (K n : ℕ)
    (hcert : syracuseAffineCertificate K (n % 2 ^ K) = true) :
    ∃ k a b : ℕ, 0 < k ∧ k < n ∧ collatzStep^[a] n = collatzStep^[b] k := by
  have hr : n % 2 ^ K % 2 = 1 := by
    have h := hcert
    simp only [syracuseAffineCertificate, Bool.and_eq_true, beq_iff_eq] at h
    exact h.1
  -- the class is odd, so `K ≥ 1` and `n` is odd
  have hK : K ≠ 0 := by
    rintro rfl
    rw [pow_zero, Nat.mod_one] at hr
    exact absurd hr (by decide)
  have hnodd : n % 2 = 1 := by
    rw [Nat.mod_mod_of_dvd n (dvd_pow_self 2 hK)] at hr
    exact hr
  have hnotEven : ¬ Even n := by
    rw [Nat.not_even_iff_odd, Nat.odd_iff]; exact hnodd
  obtain ⟨t, ht⟩ := syracuse_descent_of_affine_certificate K n hcert
  obtain ⟨M, hM⟩ := collatz_reaches_syracuse_iterate n hnotEven t
  refine ⟨syracuseStep^[t] n, M, 0, ?_, ht, by simpa using hM⟩
  -- the descended value is positive
  cases t with
  | zero => simp at ht
  | succ s =>
    rw [Function.iterate_succ_apply']
    unfold syracuseStep
    exact Nat.ordCompl_pos 2 (by omega)
