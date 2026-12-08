-- Prove2me | Definitions.hex_e8.hex_60.Def_InfoCausalityGW_Behavior
-- name    : InfoCausalityGW_Behavior
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:37:35.830143+00:00
-- url     : https://prove2.me/theorems/e8609fe7-2569-56d3-b665-6784e6d1b591
-- title:
--   Behaviours, non-signalling (9), local set L, restrictions and the quantum commuting set Q_c
-- statement:
--   A Bell scenario has finite input types $I_A,I_B$ and output types $O_A,O_B$; a behaviour is a table $P(a,b\mid x,y)\in\mathbb R$.
--   1. **Non-signalling** (Eq. (9)): $P\ge0$, $\sum_{a,b}P(a,b|x,y)=1$, $\sum_aP(a,b|x,y)$ independent of $x$ and $\sum_bP(a,b|x,y)$ independent of $y$. $NS=\{P:\ P\text{ non-signalling}\}$.
--   2. Marginals $p_A(a|x)$, $p_B(b|y)$, written as averages over the other party's input of $\sum_bP(a,b|x,y)$, resp. $\sum_aP(a,b|x,y)$ (equal to them for non-signalling $P$).
--   3. $P^{\mathrm{swap}}(b,a|y,x)=P(a,b|x,y)$; deterministic boxes $D_{\alpha,\beta}(a,b|x,y)=[a=\alpha(x)][b=\beta(y)]$; the **local set** $L=\operatorname{conv}\{D_{\alpha,\beta}\}$ (equivalently Eqs. (A3)–(A4) with a finite hidden variable).
--   4. Restrictions of $P$ to a subset $X'$ of Alice's inputs, resp. $Y'$ of Bob's.
--   5. **Quantum commuting set** $Q_c$ (p. 2): $P\in Q_c$ iff there are a complex Hilbert space $H$, a unit vector $\psi$ and POVMs $\{A_{a|x}\}_a$, $\{B_{b|y}\}_b$ (positive operators summing to $1$) with $[A_{a|x},B_{b|y}]=0$ and $P(a,b|x,y)=\langle\psi,A_{a|x}B_{b|y}\psi\rangle$.
--
--   **Formalization Note** The paper writes $\operatorname{tr}(\rho A_{a|x}B_{b|y})$; a density operator is purified to a vector state on $H\otimes\ell^2$ with the operators tensored by $1$, so vector states give the same set. No finite dimension, projectivity or separability is assumed.
-- source:
--   arXiv:2610.06604v1, Sec. II, p. 2; Eq. (9), p. 4; Eqs. (A3)-(A4), p. 14

import Mathlib

/-!
# Behaviours, non-signalling, the local set and the quantum commuting set

Pompili and Weilenmann, arXiv:2610.06604v1, Sec. II (p. 2), Eq. (9) (p. 4), Eqs. (A3)–(A4)
(p. 14), Prop. A1 (p. 13).

A Bell scenario has finite input types `IA, IB` and output types `OA, OB` (the paper's
`(m, m, d, d)` scenario is `IA = IB = Fin m`, `OA = OB = Fin d`). A behaviour is the table
`P a b x y = p(a, b | x, y)`.
-/

namespace InfoCausalityGW

open scoped BigOperators InnerProductSpace

noncomputable section

open Classical

/-- A (bipartite) behaviour `P a b x y = p(a, b | x, y)`. -/
abbrev Behavior (IA IB OA OB : Type) : Type := OA → OB → IA → IB → ℝ

variable {IA IB OA OB : Type} [Fintype IA] [Fintype IB] [Fintype OA] [Fintype OB]

/-- A normalized non-signalling behaviour (Eq. (9)): `p(a, b | x, y) ≥ 0`,
`∑_{a,b} p(a, b | x, y) = 1`, `∑_a p(a, b | x, y)` independent of `x` and `∑_b p(a, b | x, y)`
independent of `y`. The set `NS` of the paper is `{P | IsNonSignaling P}`. -/
def IsNonSignaling (P : Behavior IA IB OA OB) : Prop :=
  (∀ a b x y, 0 ≤ P a b x y) ∧ (∀ x y, ∑ a, ∑ b, P a b x y = 1) ∧
  (∀ b x x' y, ∑ a, P a b x y = ∑ a, P a b x' y) ∧
  (∀ a x y y', ∑ b, P a b x y = ∑ b, P a b x y')

/-- Alice's marginal `pA(a | x)`, written as the average over Bob's inputs of `∑_b p(a,b|x,y)`;
for a non-signalling behaviour it equals `∑_b p(a, b | x, y)` for every `y`. -/
def margA (P : Behavior IA IB OA OB) (a : OA) (x : IA) : ℝ :=
  (Fintype.card IB : ℝ)⁻¹ * ∑ y, ∑ b, P a b x y

/-- Bob's marginal `pB(b | y)`, the average over Alice's inputs of `∑_a p(a, b | x, y)`; for a
non-signalling behaviour it equals `∑_a p(a, b | x, y)` for every `x`. -/
def margB (P : Behavior IA IB OA OB) (b : OB) (y : IB) : ℝ :=
  (Fintype.card IA : ℝ)⁻¹ * ∑ x, ∑ a, P a b x y

/-- The behaviour with the roles of Alice and Bob exchanged. -/
def Behavior.swap (P : Behavior IA IB OA OB) : Behavior IB IA OB OA :=
  fun b a y x => P a b x y

/-- The deterministic local behaviour `D_{α,β}(a, b | x, y) = [a = α x] [b = β y]`. -/
def detBehavior (α : IA → OA) (β : IB → OB) :
    Behavior IA IB OA OB :=
  fun a b x y => (if a = α x then 1 else 0) * (if b = β y then 1 else 0)

/-- The local set `L`: the convex hull of the deterministic local behaviours (equivalently the
behaviours `∑_λ p(λ) p(a|x,λ) p(b|y,λ)` with a finite hidden variable, Eqs. (A3)–(A4)). -/
def LocalSet : Set (Behavior IA IB OA OB) :=
  convexHull ℝ (Set.range fun αβ : (IA → OA) × (IB → OB) => detBehavior αβ.1 αβ.2)

/-- Restriction of a behaviour to a subset `X'` of Alice's inputs (all of Bob's inputs kept). -/
def restrictA (P : Behavior IA IB OA OB) (X' : Finset IA) : Behavior X' IB OA OB :=
  fun a b x y => P a b x.1 y

/-- Restriction of a behaviour to a subset `Y'` of Bob's inputs (all of Alice's inputs kept). -/
def restrictB (P : Behavior IA IB OA OB) (Y' : Finset IB) : Behavior IA Y' OA OB :=
  fun a b x y => P a b x y.1

/-- The **quantum commuting set** `Q_c` (p. 2): `P ∈ Q_c` iff there are a complex Hilbert space
`H`, a unit vector `ψ ∈ H` and POVMs `{A_{a|x}}_a`, `{B_{b|y}}_b` on `H` (positive operators
summing to `1`) with `[A_{a|x}, B_{b|y}] = 0` for all `a, b, x, y` and
`p(a, b | x, y) = ⟨ψ, A_{a|x} B_{b|y} ψ⟩`. A density operator `ρ` on `H` is purified to a vector
state on `H ⊗ ℓ²` with the operators tensored by `1`, so vector states give the same set. -/
def QuantumCommuting : Set (Behavior IA IB OA OB) :=
  {P | ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (ψ : H) (A : IA → OA → (H →L[ℂ] H)) (B : IB → OB → (H →L[ℂ] H)),
      ‖ψ‖ = 1 ∧
      (∀ x a, (A x a).IsPositive) ∧ (∀ x, ∑ a, A x a = 1) ∧
      (∀ y b, (B y b).IsPositive) ∧ (∀ y, ∑ b, B y b = 1) ∧
      (∀ x a y b, A x a * B y b = B y b * A x a) ∧
      ∀ a b x y, P a b x y = RCLike.re (⟪ψ, A x a (B y b ψ)⟫_ℂ)}

end

end InfoCausalityGW


