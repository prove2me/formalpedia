-- Prove2me | Definitions.hex_9c.hex_e7.Def_DeliberationMatching_Submodular
-- name    : DeliberationMatching_Submodular
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-18T17:29:25.84654+00:00
-- url     : https://prove2.me/theorems/9ce7fd1d-a2e9-5808-a060-6070f6d0fa33
-- title:
--   Submodular and supermodular functions of two real variables (Definition 5.4)
-- statement:
--   $f:\mathbb R^2\to\mathbb R$ is **submodular** if $f(x_1,y_1)+f(x_2,y_2)\le f(x_1,y_2)+f(x_2,y_1)$ for all $x_1\le x_2$, $y_1\le y_2$, and **supermodular** if the inequality holds with $\ge$.
-- source:
--   Munagala, Ye, Zhang, Deliberation via Matching, arXiv:2511.00986v2, Definition 5.4, p. 15 (PDF 17)

import Mathlib

set_option autoImplicit false

namespace DeliberationMatching

/-- `f : ℝ² → ℝ` is **submodular**: `f(x₁, y₁) + f(x₂, y₂) ≤ f(x₁, y₂) + f(x₂, y₁)` for all
`x₁ ≤ x₂`, `y₁ ≤ y₂`.

arXiv:2511.00986v2, Definition 5.4, p. 15 (PDF 17). -/
def IsSubmodular (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ x₁ x₂ y₁ y₂ : ℝ, x₁ ≤ x₂ → y₁ ≤ y₂ → f x₁ y₁ + f x₂ y₂ ≤ f x₁ y₂ + f x₂ y₁

/-- `f : ℝ² → ℝ` is **supermodular**: the inequality of `IsSubmodular` holds with `≥`.

arXiv:2511.00986v2, Definition 5.4, p. 15 (PDF 17). -/
def IsSupermodular (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ x₁ x₂ y₁ y₂ : ℝ, x₁ ≤ x₂ → y₁ ≤ y₂ → f x₁ y₂ + f x₂ y₁ ≤ f x₁ y₁ + f x₂ y₂

end DeliberationMatching


