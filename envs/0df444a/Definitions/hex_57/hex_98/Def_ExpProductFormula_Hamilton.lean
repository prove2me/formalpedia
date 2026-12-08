-- Prove2me | Definitions.hex_57.hex_98.Def_ExpProductFormula_Hamilton
-- name    : ExpProductFormula_Hamilton
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:30:12.156625+00:00
-- url     : https://prove2.me/theorems/57985812-f0b1-52e3-b2e3-3be65f333639
-- title:
--   Phase space, the kinetic and potential steps e^{τK}, e^{τV} and their exponential products (Eqs. (24)–(25), (33)–(34))
-- statement:
--   Definitions of Eqs. (13)–(17), (24)–(25), (33)–(34) (pp. 2–5): the phase space $\mathbb R^d\times\mathbb R^d$ of $(p,q)$ with Lebesgue measure; for $H(p,q)=K(p)+V(q)$, the kinetic step $e^{\tau K}(p,q)=(p,q+\tau\nabla K(p))$ and the potential step $e^{\tau V}(p,q)=(p-\tau\nabla V(q),q)$; and the exponential product of a list of such steps with arbitrary real step sizes (as for operators, the rightmost factor acts first).
-- source:
--   Hatano and Suzuki, Finding Exponential Product Formulas of Higher Orders, arXiv:math-ph/0506007v1, Eqs. (24)–(25), (33)–(34), pp. 4–5

import Mathlib

set_option autoImplicit false

/-!
# Kinetic and potential steps of the symplectic integrator

Hatano and Suzuki, arXiv:math-ph/0506007v1, Eqs. (13)–(17), (24)–(25) and (33)–(34), pp. 2–5.

The phase space is `ℝ^d × ℝ^d` (momenta `p`, coordinates `q`), written as
`EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)` with Lebesgue measure (`volume`). For the
Hamiltonian `H(p, q) = K(p) + V(q)` of Eq. (13), `d/dp K(p)` is `gradient K p` and `d/dq V(q)` is
`gradient V q`.
-/

noncomputable section

namespace ExpProductFormula

/-- The phase space `ℝ^d × ℝ^d` (first component `p`, second `q`). -/
abbrev Phase (d : ℕ) := EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

/-- The kinetic step `e^{KΔt}(p, q) = (p, q + Δt dK/dp)` of Eq. (33) (p. 5). -/
def drift (K : EuclideanSpace ℝ (Fin d) → ℝ) (τ : ℝ) (z : Phase d) : Phase d :=
  (z.1, z.2 + τ • gradient K z.1)

/-- The potential step `e^{VΔt}(p, q) = (p − Δt dV/dq, q)` of Eq. (34) (p. 5). -/
def kick (V : EuclideanSpace ℝ (Fin d) → ℝ) (τ : ℝ) (z : Phase d) : Phase d :=
  (z.1 - τ • gradient V z.2, z.2)

/-- An exponential product of kinetic and potential steps, as in Eqs. (3) and (25): the list
`[(b₁, τ₁), (b₂, τ₂), …]` stands for the operator product `e^{τ₁X₁} e^{τ₂X₂} ⋯` with
`Xⱼ = K` if `bⱼ = true` and `Xⱼ = V` otherwise; as for operators, the rightmost factor acts
first, so the map is `step₁ ∘ step₂ ∘ ⋯`. -/
def splitFlow (K V : EuclideanSpace ℝ (Fin d) → ℝ) : List (Bool × ℝ) → Phase d → Phase d
  | [] => id
  | (b, τ) :: l => (if b then drift K τ else kick V τ) ∘ splitFlow K V l

end ExpProductFormula


