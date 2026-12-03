-- Prove2me | solution 1 for MindUploadNoise.two_input_integer_identifiability_iff
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-03T04:58:27.675676+00:00
-- url     : https://prove2.me/submissions/13a63c2e-ae43-46d5-8fb4-9342d54f0624

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

theorem solution (ε : ℝ) (_hε : 0 ≤ ε) :
    (∀ (a b c e : ℤ), -2 ≤ a → a ≤ 2 → -2 ≤ b → b ≤ 2 →
      -2 ≤ c → c ≤ 2 → -2 ≤ e → e ≤ 2 →
      ∀ p m : ℝ,
        |p - ((a : ℝ) + b)| ≤ ε → |m - (-(a : ℝ) + b)| ≤ ε →
        |p - ((c : ℝ) + e)| ≤ ε → |m - (-(c : ℝ) + e)| ≤ ε →
        a = c ∧ b = e) ↔ ε < 1 / 2 := by
  constructor
  · intro h
    by_contra! hlarge
    have bad := h 0 0 1 0 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (1/2) (-1/2)
      (by norm_num; linarith) (by norm_num; linarith)
      (by norm_num; linarith) (by norm_num; linarith)
    norm_num at bad
  · intro hsmall a b c e _ _ _ _ _ _ _ _ p m hp hm hp' hm'
    obtain ⟨hp₁,hp₂⟩ := abs_le.mp hp
    obtain ⟨hm₁,hm₂⟩ := abs_le.mp hm
    obtain ⟨hp₃,hp₄⟩ := abs_le.mp hp'
    obtain ⟨hm₃,hm₄⟩ := abs_le.mp hm'
    have roundEq (x y : ℤ) (h₁ : (x : ℝ) < y + 1) (h₂ : (y : ℝ) < x + 1) : x = y := by
      have a₁ : x < y + 1 := by exact_mod_cast h₁
      have a₂ : y < x + 1 := by exact_mod_cast h₂
      omega
    have eq₁ : a+b = c+e := roundEq _ _ (by push_cast; linarith) (by push_cast; linarith)
    have eq₂ : -a+b = -c+e := roundEq _ _ (by push_cast; linarith) (by push_cast; linarith)
    omega
