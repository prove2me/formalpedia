-- Prove2me | Definitions.hex_c6.hex_d6.Def_Prove2MeFloorDoubling
-- name    : Prove2MeFloorDoubling
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-01T21:27:31.636359+00:00
-- url     : https://prove2.me/theorems/c6d6155f-fcc2-510a-8c27-d77ae77c8f67
-- title:
--   Hegyvári’s strong completeness conjecture for two floor-doubling rays — definitions
-- statement:
--   A dyadic number is an integer divided by a nonnegative integer power of two. The two rays form a set of the positive floor values. Strong completeness means that after deleting any finite set, every sufficiently large natural number is a sum of distinct surviving values.
-- source:
--   Steve Fan, Strongly Complete sets and a conjecture of Erdős, arXiv:2607.14071v6, introduction and Remark 4.2, https://arxiv.org/html/2607.14071v6#S1

import Mathlib

namespace Prove2MeFloorDoubling

def Dyadic (x : ℝ) : Prop := ∃ (a : ℤ) (b : ℕ), x = (a : ℝ) / (2 : ℝ)^b

def rays (α β : ℝ) : Set ℕ :=
  {m | 0 < m ∧ ∃ n : ℕ, m = ⌊(2 : ℝ)^n * α⌋₊ ∨ m = ⌊(2 : ℝ)^n * β⌋₊}

def StronglyComplete (A : Set ℕ) : Prop :=
  ∀ F : Finset ℕ, ∃ N : ℕ, ∀ m ≥ N,
    ∃ S : Finset ℕ, (∀ x ∈ S, x ∈ A ∧ x ∉ F) ∧ (∑ x ∈ S, x) = m

end Prove2MeFloorDoubling


