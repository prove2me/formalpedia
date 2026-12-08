-- Prove2me | Definitions.hex_95.hex_8f.Def_Prove2MeDArcaisDistinctZeros
-- name    : Prove2MeDArcaisDistinctZeros
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:21:03.241483+00:00
-- url     : https://prove2.me/theorems/958f18f5-4d17-50d0-9614-0a51333b8086
-- title:
--   Infinitely many distinct right-half-plane zeros of D’Arcais polynomials — definitions
-- statement:
--   The D’Arcais coefficients use the ordinary divisor sum and the complex argument. The density is the lower limit of the proportion of indices in the initial interval from zero to N−1.
-- source:
--   Charlton, Heim, Neuhauser, Stumpenhusen and Tröger, A Positive Proportion of the Reduced D’Arcais Polynomials is not Hurwitz, §4, https://arxiv.org/html/2608.18842v2#S4

import Mathlib

namespace Prove2MeDArcaisDistinctZeros

open scoped BigOperators

noncomputable def value (x : ℂ) (n : ℕ) : ℂ := by
  classical
  exact Nat.strongRecOn n (fun m prev =>
    if h : m=0 then 1 else x/(m : ℂ)*∑ k : Fin m,
      prev (m-1-k.val) (by omega) *
        (∑ d ∈ (k.val+1).divisors, (d : ℂ)))

noncomputable def lowerDensity (S : Set ℕ) : ℝ := by
  classical
  exact Filter.liminf (fun N : ℕ =>
    (((Finset.range N).filter (· ∈ S)).card : ℝ)/(N : ℝ)) Filter.atTop

end Prove2MeDArcaisDistinctZeros


