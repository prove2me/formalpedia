-- Prove2me | Definitions.hex_9b.hex_b9.Def_Prove2MeQStirlingNormality
-- name    : Prove2MeQStirlingNormality
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T04:53:47.45112+00:00
-- url     : https://prove2.me/theorems/9bb993e4-506d-551b-a78c-361b8a2cf911
-- title:
--   Sagan–Swanson asymptotic normality of type A and B q-Stirling coefficients — definitions
-- statement:
--   The four polynomials are elementary or complete homogeneous symmetric expressions of degree n−k in the source’s q-integers. Normalize coefficients by P(1). Mean and variance are computed from this finite law, and the CDF counts mass at standardized values at most its argument.
-- source:
--   Bruce Sagan and Joshua Swanson, q-Stirling numbers in type B, Conjecture 7.8, pp. 31–32, https://users.math.msu.edu/users/bsagan/Papers/Old/qStB-pub.pdf

import Mathlib

namespace Prove2MeQStirlingNormality

noncomputable def qInteger (a : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range a, Polynomial.X ^ j

noncomputable def elementary (L m : ℕ) (v : Fin L → Polynomial ℝ) : Polynomial ℝ :=
  ∑ S ∈ Finset.powersetCard m (Finset.univ : Finset (Fin L)), ∏ i ∈ S, v i

noncomputable def homogeneous (L m : ℕ) (v : Fin L → Polynomial ℝ) : Polynomial ℝ :=
  ∑ a ∈ (Finset.univ : Finset (Fin L → Fin (m+1))).filter (fun a =>
    (∑ i, (a i).val) = m), ∏ i, (v i) ^ (a i).val

noncomputable def stirling (family : Fin 4) (n k : ℕ) : Polynomial ℝ :=
  match family with
  | 0 => elementary (n-1) (n-k) (fun i => qInteger (i.val+1))
  | 1 => elementary n (n-k) (fun i => qInteger (2*i.val+1))
  | 2 => homogeneous k (n-k) (fun i => qInteger (i.val+1))
  | 3 => homogeneous (k+1) (n-k) (fun i => qInteger (2*i.val+1))

noncomputable def mass (P : Polynomial ℝ) (j : ℕ) : ℝ :=
  P.coeff j / P.eval 1

noncomputable def mean (P : Polynomial ℝ) : ℝ :=
  ∑ j ∈ P.support, (j : ℝ) * mass P j

noncomputable def variance (P : Polynomial ℝ) : ℝ :=
  ∑ j ∈ P.support, ((j : ℝ) - mean P)^2 * mass P j

noncomputable def standardizedCDF (P : Polynomial ℝ) (x : ℝ) : ℝ := by
  classical
  exact ∑ j ∈ P.support.filter (fun j : ℕ => ((j : ℝ)-mean P)/Real.sqrt (variance P) ≤ x),
    mass P j

end Prove2MeQStirlingNormality


