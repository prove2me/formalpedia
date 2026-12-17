-- Prove2me | Definitions.hex_26.hex_a8.Def_FrictionAuction_ConvexFlow
-- name    : FrictionAuction_ConvexFlow
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:24:28.841617+00:00
-- url     : https://prove2.me/theorems/26a8dd69-dec9-535e-bfde-2fc904672fdc
-- title:
--   Convex flow potentials (20)–(22) and their lexicographic extension
-- statement:
--   Let $D=(V,A)$ be a directed graph ($a=(u,v)$), $P\subseteq\mathbb R^V$ a **polyhedron** (finitely many linear inequalities), $c\in\mathbb R^A$.
--
--   1. $(\partial f)_v=f(\delta^+v)-f(\delta^-v)$ and $(\delta\pi)_a=\pi_u-\pi_v$ (p. 25).
--   2. $\pi\in\mathbb R^V$ is an **optimal potential** of $\max\{\min_{y\in P}\langle\pi,y\rangle:\delta\pi=c\}$ (20) if it is feasible, the inner minimum is attained, and its value is at least every lower bound of $\langle\pi',\cdot\rangle$ on $P$ for every feasible $\pi'$.
--   3. (21): costs $c^0+\varepsilon c^1$ with $\varepsilon$ infinitesimal; potentials $\pi^0+\varepsilon\pi^1$ are pairs in $(\mathbb R\times_\ell\mathbb R)^V$, $\langle\pi,y\rangle=\langle\pi^0,y\rangle+\varepsilon\langle\pi^1,y\rangle$, same optimality notion.
--   4. (22): costs $c^1$ over $P^0=\arg\min_{y\in P}\langle\pi^0,y\rangle$.
-- source:
--   Oki and Sato, Ascending Auctions for Combinatorial Markets with Frictions: A Unified Framework via Discrete Convex Analysis, arXiv:2604.10563v3, Sections 7.1–7.2, problems (19)–(22), p. 25

import Mathlib

namespace FrictionAuction

/-!
# Convex flow problems (19)–(22) and their lexicographic extension

Oki and Sato, arXiv:2604.10563v3, Section 7.1 (problems (19), (20), p. 25) and Section 7.2
(problems (21), (22), pp. 25–26).

**Formalization Note.**
* A directed graph `D = (V, A)` is given by finite types `V`, `A` and maps `src tgt : A → V`
  (arc `a = (src a, tgt a)`; parallel arcs and loops are allowed).
  `(∂f)_v = f(δ⁺v) − f(δ⁻v)` (out-arcs minus in-arcs) and `(δπ)_a = π_u − π_v` for `a = (u, v)`.
* A polyhedron `P ⊆ ℝ^V` is the solution set of finitely many linear inequalities.
* The potential problem (20) for costs `c` over `P`: maximize `min_{y ∈ P} ⟨π, y⟩` over
  potentials with `δπ = c`. `IsOptPotential src tgt P c π`: `π` is feasible, its inner minimum is
  attained (at some `y ∈ P`), and its value is at least every lower bound of `⟨π', ·⟩` on `P` for
  every feasible `π'` (so an infeasible or unbounded competitor counts as `−∞`). No `sSup` or `sInf`
  of reals is used.
* (21) has costs `c⁰ + εc¹` with `ε` an infinitesimal (lexicographic, as for `γ` in Section 4):
  a potential is `π : V → ℝ ×ₗ ℝ`, `π_v = π⁰_v + ε π¹_v` stored as `toLex (π⁰_v, π¹_v)`,
  feasibility is `δπ = toLex (c⁰, c¹)` arcwise, and `⟨π, y⟩ = ⟨π⁰, y⟩ + ε ⟨π¹, y⟩` for
  `y ∈ ℝ^V`. `IsOptPotentialLex` is the same optimality notion in `ℝ ×ₗ ℝ`.
* (21) with `ε = 0` is the real problem with costs `c⁰`; (22) is the real problem with costs `c¹`
  over `P⁰ = argmin_{y ∈ P} ⟨π⁰, y⟩` (`argminSet P π⁰`).
-/

open Finset

variable {V A : Type} [Fintype V] [Fintype A] [DecidableEq V]

/-- The boundary `(∂f)_v = f(δ⁺v) − f(δ⁻v)` of a flow `f ∈ ℝ^A` (p. 25). -/
def boundary (src tgt : A → V) (f : A → ℝ) : V → ℝ :=
  fun v => ∑ a ∈ Finset.univ.filter (fun a => src a = v), f a -
    ∑ a ∈ Finset.univ.filter (fun a => tgt a = v), f a

/-- The coboundary `(δπ)_a = π_u − π_v` for `a = (u, v)` (p. 25). -/
def coboundary {β : Type} [Sub β] (src tgt : A → V) (π : V → β) : A → β :=
  fun a => π (src a) - π (tgt a)

/-- `P ⊆ ℝ^V` is a polyhedron: the solution set of finitely many linear inequalities. -/
def IsPolyhedron (P : Set (V → ℝ)) : Prop :=
  ∃ (k : ℕ) (C : Fin k → V → ℝ) (b : Fin k → ℝ), P = {y | ∀ r, ∑ v, C r v * y v ≤ b r}

/-- `⟨π, y⟩ = ∑_v π_v y_v`. -/
def pairing (π y : V → ℝ) : ℝ := ∑ v, π v * y v

/-- `⟨π⁰ + επ¹, y⟩ = ⟨π⁰, y⟩ + ε⟨π¹, y⟩` as a lexicographic pair. -/
def lexPairing (π : V → ℝ ×ₗ ℝ) (y : V → ℝ) : ℝ ×ₗ ℝ :=
  toLex (∑ v, (ofLex (π v)).1 * y v, ∑ v, (ofLex (π v)).2 * y v)

/-- `argmin_{y ∈ P} ⟨π, y⟩` (p. 25). -/
def argminSet (P : Set (V → ℝ)) (π : V → ℝ) : Set (V → ℝ) :=
  {y | y ∈ P ∧ ∀ y' ∈ P, pairing π y ≤ pairing π y'}

/-- `π` is an optimal potential of `max_π min_{y ∈ P} ⟨π, y⟩` s.t. `δπ = c` ((20), p. 25). -/
def IsOptPotential (src tgt : A → V) (P : Set (V → ℝ)) (c : A → ℝ) (π : V → ℝ) : Prop :=
  coboundary src tgt π = c ∧
    ∃ y ∈ P, (∀ y' ∈ P, pairing π y ≤ pairing π y') ∧
      ∀ π' : V → ℝ, coboundary src tgt π' = c →
        ∀ l : ℝ, (∀ y' ∈ P, l ≤ pairing π' y') → l ≤ pairing π y

/-- `π` is an optimal potential of the lexicographic problem (21) with costs `c⁰ + εc¹`,
`ε` infinitesimal (p. 25). -/
def IsOptPotentialLex (src tgt : A → V) (P : Set (V → ℝ)) (c0 c1 : A → ℝ)
    (π : V → ℝ ×ₗ ℝ) : Prop :=
  coboundary src tgt π = (fun a => toLex (c0 a, c1 a)) ∧
    ∃ y ∈ P, (∀ y' ∈ P, lexPairing π y ≤ lexPairing π y') ∧
      ∀ π' : V → ℝ ×ₗ ℝ, coboundary src tgt π' = (fun a => toLex (c0 a, c1 a)) →
        ∀ l : ℝ ×ₗ ℝ, (∀ y' ∈ P, l ≤ lexPairing π' y') → l ≤ lexPairing π y

end FrictionAuction


