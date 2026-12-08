-- Prove2me | Definitions.hex_71.hex_b4.Def_Sabau2026_Defs
-- name    : Sabau2026_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-08T07:19:16.404687+00:00
-- url     : https://prove2.me/theorems/71b4b9e0-61b2-5579-b544-1f565579bad2
-- title:
--   Linear-threshold network, solutions, GES, Hurwitz, totally Hurwitz, P-matrix, Assumption 1, the data (2)
-- statement:
--   The network $\dot x=-x+[Wx+d]_+$, $x(0)\ge0$ ($\tau=1$, $m=\infty$), with forward solutions on $[0,\infty)$; global and local exponential stability $\|x(t)-x^*\|\le c\,e^{-\lambda t}\|x(0)-x^*\|$; orbital asymptotic stability of a set; Hurwitz (every complex eigenvalue has negative real part), totally Hurwitz (every principal submatrix on a nonempty index set is Hurwitz), P-matrix (every principal minor positive), Assumption 1 of Nozari and Cortés ($\det W\ne0$ and $\det(I-\mathrm{diag}(\sigma)W)\ne0$ for all $\sigma\in\{0,1\}^n$); and the weights $W$, input $d$ and equilibrium $x^*$ of (2) and Proposition 1(c).
-- source:
--   S. Sabau, A counterexample to a conjecture on the global exponential stability of linear-threshold networks, arXiv:2612.10134v1 (2026), Section 1, (1), (2), Proposition 1; Nozari and Cortés, arXiv:1809.01674v3, Definition II.1 and Assumption 1

import Mathlib

/-!
# Definitions for Sabău (2026), *A counterexample to a conjecture on the global exponential
# stability of linear-threshold networks*

Source: Şerban Sabău, arXiv:2612.10134v1 (2026); the conjecture is Nozari and Cortés,
arXiv:1809.01674v3, Conjecture IV.10.

The linear-threshold network with time constant `τ = 1` and no upper saturation (`m = ∞`) is
`ẋ = -x + [W x + d]₊`, `x(0) ≥ 0`, where `[v]₊ = max v 0` componentwise. A forward solution is a
function `x : ℝ → ℝⁿ` with `x 0 ≥ 0` (componentwise) that has the derivative `field W d (x t)` at
every `t ≥ 0` (one-sided at `t = 0`). Vectors carry Mathlib's sup norm on `Fin n → ℝ`; `euclid` is
the Euclidean distance. A square real matrix is Hurwitz if every complex eigenvalue has negative real
part; it is totally Hurwitz if every principal submatrix (rows and columns indexed by a nonempty
`J ⊆ {1,…,n}`) is Hurwitz, and a P-matrix if every principal minor is positive.
-/

namespace Sabau2026

open Matrix Filter Topology

variable {n : ℕ}

/-- Componentwise threshold `[v]₊ = max v 0`. -/
def relu (v : Fin n → ℝ) : Fin n → ℝ := fun i => max (v i) 0

/-- The vector field `x ↦ -x + [W x + d]₊` of the network (`τ = 1`, `m = ∞`). -/
def field (W : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  -x + relu (W *ᵥ x + d)

/-- `x` is an equilibrium: `x = [W x + d]₊`. -/
def IsEquilibrium (W : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) (x : Fin n → ℝ) : Prop :=
  field W d x = 0

/-- A forward solution of `ẋ = -x + [W x + d]₊` on `[0, ∞)` with `x(0) ≥ 0`. -/
def IsSolution (W : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) (x : ℝ → Fin n → ℝ) : Prop :=
  0 ≤ x 0 ∧ ∀ t, 0 ≤ t → HasDerivWithinAt x (field W d (x t)) (Set.Ici 0) t

/-- Global exponential stability relative to `xs`: there are `c, λ > 0` with
`‖x(t) - xs‖ ≤ c e^{-λ t} ‖x(0) - xs‖` for every forward solution and every `t ≥ 0`. -/
def IsGES (W : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) (xs : Fin n → ℝ) : Prop :=
  ∃ c lam : ℝ, 0 < c ∧ 0 < lam ∧ ∀ x : ℝ → Fin n → ℝ, IsSolution W d x → ∀ t, 0 ≤ t →
    ‖x t - xs‖ ≤ c * Real.exp (-lam * t) * ‖x 0 - xs‖

/-- Local exponential stability of `xs`: the GES estimate for solutions starting within `δ`. -/
def IsLocallyExpStable (W : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) (xs : Fin n → ℝ) : Prop :=
  ∃ δ c lam : ℝ, 0 < δ ∧ 0 < c ∧ 0 < lam ∧ ∀ x : ℝ → Fin n → ℝ, IsSolution W d x →
    ‖x 0 - xs‖ < δ → ∀ t, 0 ≤ t → ‖x t - xs‖ ≤ c * Real.exp (-lam * t) * ‖x 0 - xs‖

/-- Orbital asymptotic stability of a set `O` (a periodic orbit): Lyapunov stability of `O` and
attraction of all forward solutions that start close enough to `O`, measured by `Metric.infDist`. -/
def IsOrbitallyAsymptoticallyStable (W : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ)
    (O : Set (Fin n → ℝ)) : Prop :=
  (∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → Fin n → ℝ, IsSolution W d x → Metric.infDist (x 0) O < δ →
      ∀ t, 0 ≤ t → Metric.infDist (x t) O < ε) ∧
  (∃ δ > 0, ∀ x : ℝ → Fin n → ℝ, IsSolution W d x → Metric.infDist (x 0) O < δ →
      Tendsto (fun t => Metric.infDist (x t) O) atTop (𝓝 0))

/-- Euclidean distance on `ℝⁿ`. -/
noncomputable def euclid (x y : Fin n → ℝ) : ℝ := Real.sqrt (∑ i, (x i - y i) ^ 2)

/-- A real square matrix is Hurwitz: every complex eigenvalue has negative real part. -/
def IsHurwitz {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) : Prop :=
  ∀ μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), μ.re < 0

/-- The principal submatrix of `A` on the index set `J`. -/
def principal (A : Matrix (Fin n) (Fin n) ℝ) (J : Finset (Fin n)) : Matrix J J ℝ :=
  A.submatrix (fun i => (i : Fin n)) (fun i => (i : Fin n))

/-- Totally Hurwitz: every principal submatrix is Hurwitz. -/
def TotallyHurwitz (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ J : Finset (Fin n), J.Nonempty → IsHurwitz (principal A J)

/-- P-matrix: every principal minor is positive. -/
def IsPMatrix (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ J : Finset (Fin n), J.Nonempty → 0 < (principal A J).det

/-- `diag(σ)` for an activation pattern `σ ∈ {0,1}ⁿ`. -/
def diagOf (σ : Fin n → Bool) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i => if σ i then 1 else 0

/-- Assumption 1 of Nozari and Cortés for `m = ∞`: `det W ≠ 0` and `det (I - diag(σ) W) ≠ 0`
for all `σ ∈ {0,1}ⁿ`. -/
def Assumption1 (W : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  W.det ≠ 0 ∧ ∀ σ : Fin n → Bool, (1 - diagOf σ * W).det ≠ 0

/-- The weight matrix `W` of (2). -/
noncomputable def W0 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-57/10, -19/10, 57/20; 19/5, 19/20, 57/20; 0, -19/5, 19/20]

/-- The constant input `d` of (2). -/
noncomputable def d0 : Fin 3 → ℝ := ![-9/10, -14/5, 77/20]

/-- The equilibrium `x*` of Proposition 1(c). -/
noncomputable def xstar : Fin 3 → ℝ := ![4333/912742, 456409/456371, 453483/456371]

end Sabau2026


