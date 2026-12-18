-- Prove2me | Definitions.hex_16.hex_07.Def_PersuadeLearn_Example3
-- name    : PersuadeLearn_Example3
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T20:51:07.41127+00:00
-- url     : https://prove2.me/theorems/1607f21d-48e3-5aad-ab87-1383ad8eda65
-- title:
--   The instance of Example 3
-- statement:
--   $\mu_1=\frac17\delta_{1/3}+\frac27\delta_{1/2}+\frac47\delta_{3/4}$, $w_1=1$, $w_2=\frac34$, and a probability kernel with $\sigma(\frac12)=\frac12\delta_1+\frac12\delta_0$, $\sigma(\frac13)=\delta_{1/3}$, $\sigma(\frac34)=\delta_{3/4}$ (free elsewhere); the alternative policy $\nu=\frac17\delta_{1/3}+\frac47\delta_{3/4}$, $\mu_2=\frac17\delta_0+\frac17\delta_1$, $\nu_2=\frac1{14}\delta_0+\frac17\delta_1$.
-- source:
--   Arieli, Babichenko, Shaiderman and Shi, Persuading while Learning, arXiv:2407.13964v1, Example 3, pp. 17–18 (PDF 17–18)

import Mathlib
import Definitions.hex_77.hex_af.Def_PersuadeLearn_Kernels

open MeasureTheory ProbabilityTheory

namespace PersuadeLearn

/-- The belief `1/3`. -/
noncomputable def ex3P13 : Belief := ⟨1 / 3, by norm_num, by norm_num⟩
/-- The belief `1/2`. -/
noncomputable def ex3P12 : Belief := ⟨1 / 2, by norm_num, by norm_num⟩
/-- The belief `3/4`. -/
noncomputable def ex3P34 : Belief := ⟨3 / 4, by norm_num, by norm_num⟩

/-- The initial law `μ_1 = (1/7) δ_{1/3} + (2/7) δ_{1/2} + (4/7) δ_{3/4}` of Example 3
(arXiv:2407.13964v1, Example 3, p. 17 (PDF 17)). -/
noncomputable def ex3Prior : Measure Belief :=
  (1 / 7 : ENNReal) • Measure.dirac ex3P13 + (2 / 7 : ENNReal) • Measure.dirac ex3P12 +
    (4 / 7 : ENNReal) • Measure.dirac ex3P34

/-- The weights of Example 3: `w_1 = 1`, `w_2 = 3/4` (the model has `T = 2`, so the other values
are never used). -/
noncomputable def ex3Weights (t : ℕ) : ℝ := if t ≤ 1 then 1 else 3 / 4

/-- The kernel of Example 3 (arXiv:2407.13964v1, p. 17 (PDF 17)): a probability kernel with
`σ(1/2) = ½ δ_1 + ½ δ_0`, `σ(1/3) = δ_{1/3}`, `σ(3/4) = δ_{3/4}`. Its values elsewhere are free
(only these three points carry mass). -/
def IsEx3Kernel (σ : Kernel Belief Belief) : Prop :=
  IsProbKernel σ ∧
    σ ex3P12 = (1 / 2 : ENNReal) • Measure.dirac 1 + (1 / 2 : ENNReal) • Measure.dirac 0 ∧
    σ ex3P13 = Measure.dirac ex3P13 ∧ σ ex3P34 = Measure.dirac ex3P34

/-- The non-interval first-period measure `ν = (1/7) δ_{1/3} + (4/7) δ_{3/4}` of Example 3
(p. 18 (PDF 18)). -/
noncomputable def ex3AltNu1 : Measure Belief :=
  (1 / 7 : ENNReal) • Measure.dirac ex3P13 + (4 / 7 : ENNReal) • Measure.dirac ex3P34

/-- The second-period remaining mass `μ_2 = σ ∘ (μ_1 − ν) = (1/7) δ_0 + (1/7) δ_1` of Example 3
(p. 18 (PDF 18)). -/
noncomputable def ex3AltMu2 : Measure Belief :=
  (1 / 7 : ENNReal) • Measure.dirac 0 + (1 / 7 : ENNReal) • Measure.dirac 1

/-- The second-period (greedy) measure `ν_2 = (1/14) δ_0 + (1/7) δ_1` of Example 3
(p. 18 (PDF 18)). -/
noncomputable def ex3AltNu2 : Measure Belief :=
  (1 / 14 : ENNReal) • Measure.dirac 0 + (1 / 7 : ENNReal) • Measure.dirac 1

/-- The alternative policy of Example 3 in the mass-elimination form: remaining masses
`(μ_1, μ_2)` and eliminated masses `(ν, ν_2)`. -/
noncomputable def ex3AltMu (t : ℕ) : Measure Belief := if t ≤ 1 then ex3Prior else ex3AltMu2

/-- See `ex3AltMu`. -/
noncomputable def ex3AltNu (t : ℕ) : Measure Belief := if t ≤ 1 then ex3AltNu1 else ex3AltNu2

end PersuadeLearn


