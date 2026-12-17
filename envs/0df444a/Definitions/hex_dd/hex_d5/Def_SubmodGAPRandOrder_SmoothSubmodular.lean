-- Prove2me | Definitions.hex_dd.hex_d5.Def_SubmodGAPRandOrder_SmoothSubmodular
-- name    : SubmodGAPRandOrder_SmoothSubmodular
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:40:31.127648+00:00
-- url     : https://prove2.me/theorems/ddd5c5cc-461f-597d-bbeb-bc2a66a062cb
-- title:
--   Smooth monotone submodular functions on the unit cube and the marginal F(x | y)
-- statement:
--   Let $E$ be a finite set. A function $F:[0,1]^E\to\mathbb R$ is **smooth monotone submodular** (Calinescu et al., Definition 2.1) if
--   (i) $F$ has continuous second-order partial derivatives on the closed cube $[0,1]^E$,
--   (ii) $\partial F/\partial x_e(x)\ge 0$ for every $e\in E$ and $x\in[0,1]^E$, and
--   (iii) $\partial^2 F/\partial x_e\partial x_{e'}(x)\le 0$ for all $e,e'\in E$ (including $e=e'$) and $x\in[0,1]^E$.
--   The **marginal** of $F$ is $F(x\mid y)=F(x\vee y)-F(y)$, where $\vee$ is the componentwise maximum.
--
--   **Formalization Note** $F$ is a function on all of $\mathbb R^E$ but only its behaviour on the closed cube matters: (i) is `ContDiffOn ℝ 2 F (Icc 0 1)` and the partial derivatives are derivatives within the cube (one-sided at its boundary) applied to unit vectors.
-- source:
--   Klimm and Knaack, Submodular Welfare Maximization with Budget Constraints in the Random-Order Model, arXiv:2606.22520v1, Section 2.1, p. 5

import Mathlib

namespace SubmodGAPRandOrder

/-!
# Smooth monotone submodular functions on the unit cube

Klimm and Knaack, *Submodular Welfare Maximization with Budget Constraints in the Random-Order
Model*, arXiv:2606.22520v1, Section 2.1, p. 5 (the definition of Calinescu et al. [7,
Definition 2.1] and the marginal `F(x | y) = F(x ∨ y) − F(y)`).

**Formalization Note.**
* The ground set `E` is a finite type; a point of `ℝ^E` is a function `E → ℝ`, and the cube
  `[0,1]^E` is `Set.Icc 0 1` in the pointwise order.
* `F` is given on all of `ℝ^E`, but every condition only looks at the closed cube: (i) "`F` has
  continuous second-order partial derivatives on `[0,1]^E`" is `ContDiffOn ℝ 2 F (Set.Icc 0 1)`
  (derivatives within the closed cube, i.e. one-sided at its boundary; no open neighbourhood is
  required); (ii) the partial derivative `∂F/∂x_e(x)` is the within-cube derivative
  `fderivWithin ℝ F (Set.Icc 0 1) x` applied to the unit vector `1_e = Pi.single e 1`; (iii) the
  second partial `∂²F/∂x_e∂x_e'(x)` is the second within-cube derivative
  `iteratedFDerivWithin ℝ 2 F (Set.Icc 0 1) x` applied to `(1_e, 1_e')`. Condition (iii) is
  required for all pairs, including `e = e'`.
* The componentwise maximum `x ∨ y` is the pointwise supremum `x ⊔ y`.
-/

/-- A smooth monotone submodular function `F : [0,1]^E → ℝ` (Calinescu et al. [7, Definition
2.1], as recalled in Klimm and Knaack, arXiv:2606.22520v1, Section 2.1, p. 5):
(i) `F ∈ C²([0,1]^E)`, (ii) `∂F/∂x_e(x) ≥ 0` and (iii) `∂²F/∂x_e∂x_e'(x) ≤ 0` for all
`e, e' ∈ E` and every `x ∈ [0,1]^E`. -/
def IsSmoothMonotoneSubmodular {E : Type} [Fintype E] [DecidableEq E] (F : (E → ℝ) → ℝ) :
    Prop :=
  ContDiffOn ℝ 2 F (Set.Icc 0 1) ∧
  (∀ x ∈ Set.Icc (0 : E → ℝ) 1, ∀ e : E,
      0 ≤ fderivWithin ℝ F (Set.Icc 0 1) x (Pi.single e 1)) ∧
  (∀ x ∈ Set.Icc (0 : E → ℝ) 1, ∀ e e' : E,
      iteratedFDerivWithin ℝ 2 F (Set.Icc 0 1) x ![Pi.single e 1, Pi.single e' 1] ≤ 0)

/-- The marginal increase `F(x | y) = F(x ∨ y) − F(y)` of a function on `[0,1]^E`
(arXiv:2606.22520v1, Section 2.1, p. 5); `x ∨ y` is the componentwise maximum. -/
def contMarginal {E : Type} (F : (E → ℝ) → ℝ) (x y : E → ℝ) : ℝ :=
  F (x ⊔ y) - F y

end SubmodGAPRandOrder


