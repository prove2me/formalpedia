-- Prove2me | Definitions.hex_7a.hex_fb.Def_Prove2MeGammaQuotientSign
-- name    : Prove2MeGammaQuotientSign
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T06:15:25.212077+00:00
-- url     : https://prove2.me/theorems/7afb4ed3-e2f6-57f7-aa40-ceaa58783b46
-- title:
--   Karp–Vishnyakova–Zhang’s all-order gamma-quotient determinant signs — definitions
-- statement:
--   The matrix uses positive denominator arguments. Each falling factorial begins at δ and ends at δ−j+1, with value one at j=0. All three sign categories are compared exactly.
-- source:
--   Karp, Vishnyakova and Zhang, Unimodality preservation by ratios of functional series and integral transforms, §3, item 11, https://arxiv.org/html/2408.01755v2

import Mathlib

namespace Prove2MeGammaQuotientSign

noncomputable def kernelMatrix {r : ℕ} (d : ℝ) (x y : Fin r → ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  fun i j => Real.Gamma (x i+y j+d) / Real.Gamma (x i+y j)

noncomputable def signature (r : ℕ) (d : ℝ) : ℝ :=
  (-1 : ℝ)^(r*(r-1)/2) * ∏ j ∈ Finset.range r, ∏ k ∈ Finset.range j, (d-k)

def MatchesSign (a b : ℝ) : Prop :=
  (a=0 ↔ b=0) ∧ (0<a ↔ 0<b) ∧ (a<0 ↔ b<0)

end Prove2MeGammaQuotientSign


