-- Prove2me | Definitions.hex_10.hex_e1.Def_Prove2MeCoffeySmith
-- name    : Prove2MeCoffeySmith
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:16:03.43721+00:00
-- url     : https://prove2.me/theorems/10e1c176-5b7c-5668-a47b-02ba3968b2e5
-- title:
--   The Coffey–Smith positive-density coefficient conjecture fails — definitions
-- statement:
--   The germ uses the zeta function at 1/(1−z) and the analytic logarithm whose value at zero is zero after removing the pole. Real Taylor coefficients are derivatives at zero divided by factorials. Positive fraction means a positive uniform lower counting proportion for all sufficiently large initial intervals.
-- source:
--   Warren D. Smith, February 2005 revision, p. 5, named Coffey–Smith conjecture, https://rangevoting.org/WarrenSmithPages/homepage/riemann2.pdf#page=5

import Mathlib

namespace Prove2MeCoffeySmith

noncomputable def germ (z : ℂ) : ℂ :=
  if z=0 then 0 else Complex.log ((z/(1-z))*riemannZeta (1/(1-z)))

noncomputable def coeff (n : ℕ) : ℝ := (iteratedDeriv n germ 0/(n.factorial : ℂ)).re

def Upper (ε : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n →
    |coeff n| ≤ C*(n : ℝ)^((-1 : ℝ)/2+ε)

def positiveLarge (ε : ℝ) : Set ℕ :=
  {n | 1 ≤ n ∧ (n : ℝ)^((-1 : ℝ)/2-ε) < coeff n}

def negativeLarge (ε : ℝ) : Set ℕ :=
  {n | 1 ≤ n ∧ coeff n < -(n : ℝ)^((-1 : ℝ)/2-ε)}

def PositiveFraction (S : Set ℕ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n →
    δ*n ≤ (Set.ncard (S ∩ Set.Icc 1 n) : ℝ)

end Prove2MeCoffeySmith


