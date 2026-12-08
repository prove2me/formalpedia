-- Prove2me | Definitions.hex_30.hex_d1.Def_Prove2MeVishnyakovaWeightedRootDisk
-- name    : Prove2MeVishnyakovaWeightedRootDisk
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T03:24:56.646723+00:00
-- url     : https://prove2.me/theorems/30d1e5cd-6c8c-536e-af79-8e6c7b1e5dc2
-- title:
--   Vishnyakova’s sharp weighted interpolation root disk — definitions
-- statement:
--   The normalized transformed polynomial is the product of factors w+aᵢ. Each coefficient is divided by the positive rising factorial and multiplied by the corresponding falling-factorial polynomial. Monic normalization preserves zeros.
-- source:
--   Vishnyakova, Polynomially Deformed Normalized Pochhammer Sequences Having Generating Functions With Only Real Non-positive Zeros, weighted open problem, and arXiv:2607.06207v1 Open Problem 6.2, https://arxiv.org/abs/2608.03723v1

import Mathlib

namespace Prove2MeVishnyakovaWeightedRootDisk

noncomputable def transformed {n : ℕ} (a : Fin n → ℝ) : Polynomial ℝ :=
  ∏ i, (Polynomial.X + Polynomial.C (a i))

noncomputable def rising (b : ℝ) (k : ℕ) : ℝ :=
  ∏ i ∈ Finset.range k, (b + i)

noncomputable def falling (k : ℕ) : Polynomial ℂ :=
  ∏ i ∈ Finset.range k, (Polynomial.X - Polynomial.C (i : ℂ))

noncomputable def interpolation {n : ℕ} (b : ℝ) (a : Fin n → ℝ) : Polynomial ℂ :=
  ∑ k ∈ Finset.range (n + 1),
    Polynomial.C (((transformed a).coeff k / rising b k : ℝ) : ℂ) * falling k

end Prove2MeVishnyakovaWeightedRootDisk


