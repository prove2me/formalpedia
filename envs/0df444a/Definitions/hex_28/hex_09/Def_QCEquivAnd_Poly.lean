-- Prove2me | Definitions.hex_28.hex_09.Def_QCEquivAnd_Poly
-- name    : QCEquivAnd_Poly
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:10:11.705129+00:00
-- url     : https://prove2.me/theorems/28095e5c-5060-5d4e-a00d-28fe4db6e3e2
-- title:
--   Boolean cube, multilinear representation $P(h)$, degree and De Morgan sparsity
-- statement:
--   Variables are indexed by a finite set $\iota$ (for $f:\{0,1\}^n\to\{0,1\}$ this is $[n]$; for $f\circ\mathrm{And}_2$ it is the $2n$ variables $x_1,\dots,x_n,y_1,\dots,y_n$). Points of the cube are $x\in\{0,1\}^\iota$.
--
--   1. A **real multilinear polynomial** is $Q(x)=\sum_{S\subseteq\iota}a_S\prod_{i\in S}x_i$; it is stored as its coefficient vector $(a_S)_S$ in the monomial basis of the $\{0,1\}$-valued variables.
--   2. Every $h:\{0,1\}^\iota\to\mathbb R$ has a unique multilinear representation $P(h)$ with $P(h)(x)=h(x)$ on the cube; its coefficients are given by Möbius inversion
--   $$a_S=\sum_{T\subseteq S}(-1)^{|S|-|T|}\,h(1_T),$$
--   where $1_T$ is the indicator vector of $T$.
--   3. The **degree** is $\deg(Q)=\max\{|S|:a_S\neq0\}$ and the **(De Morgan) sparsity** $\mathrm{spar}(Q)$ is the number of nonzero $a_S$. For a function $h$, $\deg(h)=\deg(P(h))$, and for a Boolean $f$, $\mathrm{spar}(f)=\mathrm{spar}(P(f))$.
--
--   The sparsity of $f$ is the number of monomials of its $\{0,1\}$-polynomial (not its $\pm1$ Fourier sparsity); it equals the rank of the communication matrix of $f\circ\mathrm{And}_2$, which is why it governs deterministic communication.
--
--   **Formalization Note** The cube is `ι → Bool` with `true` = 1. The maximum of the empty set in the degree is $0$, so the zero polynomial has degree $0$; this is the convention the paper uses in Example 3.5, where the all-zero restriction of $\mathrm{Or}_n$ is the zero polynomial and is said to have degree $|\rho^{-1}(*)|=0$.
-- source:
--   S. K. Bhattacharya, F. Byramji, A. Chattopadhyay, Y. Dahiya, S. Lovett, Quantum–Classical Equivalence for And-Functions, arXiv:2606.03249v1, Section 2, p. 7 (standing convention) and p. 8 (Definition 2.1, definitions of deg and spar)

import Mathlib

/-!
# Boolean cube, multilinear representation, degree and De Morgan sparsity

S. K. Bhattacharya, F. Byramji, A. Chattopadhyay, Y. Dahiya, S. Lovett,
*Quantum–Classical Equivalence for And-Functions*, arXiv:2606.03249v1,
Section 2, p. 7 (standing convention), Definition 2.1 and the definitions of `deg`, `spar`, p. 8.

Conventions.
* The cube `{0,1}^ι` is `ι → Bool` (`true` is the bit `1`); variables are indexed by a finite
  type `ι` (`Fin n` for `x₁,…,x_n`, `Fin n ⊕ Fin n` for `x₁,…,x_n,y₁,…,y_n`).
* A real multilinear polynomial `Q = Σ_{S ⊆ ι} a_S Π_{i∈S} x_i` is its coefficient vector
  `S ↦ a_S` (monomial basis in the `{0,1}` variables, *not* the `±1` Fourier basis).
* `toPoly h` is the unique multilinear representation `P(h)` of `h : {0,1}^ι → ℝ`, given by
  Möbius inversion `a_S = Σ_{T ⊆ S} (-1)^{|S|-|T|} h(1_T)`.
* The degree is `max{|S| : a_S ≠ 0}` with the maximum of the empty set read as `0`, so the zero
  polynomial has degree `0`. This is the convention of Example 3.5 (p. 10), where the restriction
  fixing every variable to `0` gives `Or_n|ρ = 0` and the paper states `deg(Or_n|ρ) = |ρ⁻¹(∗)| = 0`.
-/

noncomputable section

open Finset

namespace QCEquivAnd

/-- The Boolean hypercube `{0,1}^ι` (`true` = `1`). -/
abbrev Cube (ι : Type*) := ι → Bool

/-- The real number `0` or `1` represented by a bit. -/
def bit (b : Bool) : ℝ := if b then 1 else 0

/-- A real multilinear polynomial in the variables `x_i`, `i ∈ ι`, given by its coefficients
`a_S` in the monomial basis `Π_{i∈S} x_i` (Definition 2.1, p. 8). -/
abbrev MLPoly (ι : Type*) := Finset ι → ℝ

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Evaluation `Q(x) = Σ_S a_S Π_{i∈S} x_i` of a multilinear polynomial at `x ∈ {0,1}^ι`. -/
def MLPoly.eval (Q : MLPoly ι) (x : Cube ι) : ℝ :=
  ∑ S : Finset ι, Q S * ∏ i ∈ S, bit (x i)

/-- The indicator vector `1_T ∈ {0,1}^ι` of `T ⊆ ι`. -/
def indicator (T : Finset ι) : Cube ι := fun i => decide (i ∈ T)

/-- The unique multilinear representation `P(h)` of `h : {0,1}^ι → ℝ` (Definition 2.1, p. 8):
`a_S = Σ_{T ⊆ S} (-1)^{|S|-|T|} h(1_T)` (Möbius inversion of `h(1_T) = Σ_{S ⊆ T} a_S`). -/
def toPoly (h : Cube ι → ℝ) : MLPoly ι := fun S =>
  ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) * h (indicator T)

open Classical in
/-- The monomials `S` with nonzero coefficient `a_S`. -/
def MLPoly.support (Q : MLPoly ι) : Finset (Finset ι) := univ.filter fun S => Q S ≠ 0

/-- The degree `deg(Q) = max{|S| : a_S ≠ 0}` (p. 8); the zero polynomial has degree `0`
(the convention used in Example 3.5, p. 10). -/
def MLPoly.deg (Q : MLPoly ι) : ℕ := Q.support.sup fun S => S.card

/-- The (De Morgan) sparsity `spar(Q)`: the number of nonzero coefficients `a_S` (p. 8). -/
def MLPoly.spar (Q : MLPoly ι) : ℕ := Q.support.card

/-- A Boolean function viewed as a real function on the cube. -/
def boolFn (f : Cube ι → Bool) : Cube ι → ℝ := fun x => bit (f x)

/-- `deg(h) := deg(P(h))` for `h : {0,1}^ι → ℝ` (p. 8). -/
def fnDeg (h : Cube ι → ℝ) : ℕ := (toPoly h).deg

/-- `spar(f) := spar(P(f))` for a Boolean function `f : {0,1}^ι → {0,1}` (p. 8). -/
def spar (f : Cube ι → Bool) : ℕ := (toPoly (boolFn f)).spar

end QCEquivAnd


