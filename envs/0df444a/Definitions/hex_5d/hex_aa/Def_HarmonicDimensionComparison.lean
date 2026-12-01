-- Prove2me | Definitions.hex_5d.hex_aa.Def_HarmonicDimensionComparison
-- name    : HarmonicDimensionComparison
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-30T22:53:37.21546+00:00
-- url     : https://prove2.me/theorems/5daa1b5d-4a46-5b54-bf96-c3ce1ba547c3
-- title:
--   Smooth metrics on R^n, harmonic functions of polynomial growth, and the Euclidean dimension count (OpenAI's harmonic-growth challenge)
-- statement:
--   The definitions of OpenAI's comparator challenge `lean/ComparatorChallenges/HarmonicGrowth.lean` (openai/math, result family 361), copied unchanged except that `import Mathlib` is narrowed to the three Mathlib modules they need (every declaration prints identically under `pp.all` in both versions). Everything lives on $\mathbb{R}^n$ in its single global coordinate chart (`Space n` is `Fin n → ℝ`; `Mat n` the real $n \times n$ matrices).
--
--   The paper sets out its objects on p. 1: “For a complete connected smooth Riemannian manifold $(M^n, g)$ without boundary, let $\mathcal{H}_d(M, g)$ be the real vector space of harmonic functions satisfying $|u(x)| \le C_u(1 + d_g(o, x))^d$ $(x \in M)$ for some finite constant $C_u$, where $d \ge 0$ and $o \in M$ is a base point.” “Changing $o$ does not change the space. Write $h_d(M, g) = \dim_{\mathbb{R}} \mathcal{H}_d(M, g)$. On Euclidean space, an entire harmonic function with integer growth at most $k$ is a harmonic polynomial of degree at most $k$. Consequently $h_k(\mathbb{R}^n, g_{\mathrm{E}}) = \binom{n+k-1}{k} + \binom{n+k-2}{k-1}$ $(k \ge 1)$.” “The integer-degree comparison problem asks whether $\mathrm{Ric}_g \ge 0$ forces $h_k(M, g) \le h_k(\mathbb{R}^n, g_{\mathrm{E}})$ for every integer $k \ge 1$.” And in Theorem 1.1, p. 1: “The metric is Euclidean near the origin, and its asymptotic volume ratio satisfies $0 < \lim_{R \to \infty} \frac{\mathrm{vol}_g B_g(0, R)}{\omega_n R^n} < 1$, where $\omega_n$ is the volume of the Euclidean unit ball.”
--
--   **Metrics.** A `SmoothMetric n` is a matrix-valued map $x \mapsto g(x)$ on $\mathbb{R}^n$ with $C^\infty$ entries such that every $g(x)$ is positive definite (hence symmetric).
--
--   **Curvature and Laplacian.** `coordDeriv i f x` is the derivative of $f$ at $x$ in the $i$-th coordinate direction. `christoffel g x k i j` is $\Gamma^k_{ij} = \tfrac12 \sum_l g^{kl}(\partial_i g_{jl} + \partial_j g_{il} - \partial_l g_{ij})$. `ricci g x i j` is $\sum_k (\partial_k \Gamma^k_{ij} - \partial_j \Gamma^k_{ik}) + \sum_{k,l} (\Gamma^k_{ij}\Gamma^l_{kl} - \Gamma^l_{ik}\Gamma^k_{jl})$, with the sign convention under which, in the words of the Lean source, the round sphere has positive Ricci curvature. `RicciNonnegative g` says $\sum_{i,j} \mathrm{Ric}_{ij}(x) v_i v_j \ge 0$ for all $x$ and $v$. `laplaceBeltrami g u x` is $\sum_{i,j} g^{ij}(\partial_i \partial_j u - \sum_k \Gamma^k_{ij} \partial_k u)$.
--
--   **Distance and completeness.** `pathLength g γ` is $\int_0^1 \sqrt{g_{\gamma(t)}(\gamma'(t), \gamma'(t))}\, dt$. `distance g x y` is the infimum of the lengths of the $C^1$ paths $\gamma : \mathbb{R} \to \mathbb{R}^n$ with $\gamma(0) = x$ and $\gamma(1) = y$. `Complete g` says that every sequence that is Cauchy for this distance converges for it to a point of $\mathbb{R}^n$.
--
--   **Behaviour of the metric.** `EuclideanNearOrigin g` says that $g(x)$ is the identity matrix on some coordinate ball $\sum_i x_i^2 < \varepsilon^2$. `ballVolume g R` is $\int \sqrt{\det g(x)}\, dx$ over $\{x : d_g(0, x) < R\}$, with values in $[0, \infty]$, and `omega n` is the Lebesgue measure of the open Euclidean unit ball. `PositiveSubunitAVR g` says that there is $a$ with $0 < a < 1$ such that `ballVolume g R` $/(\omega_n R^n)$ tends to $a$ as $R \to \infty$.
--
--   **Harmonic functions of polynomial growth.** `HarmonicGrowth g k u` says that $u$ is $C^\infty$, that $\Delta_g u = 0$ everywhere, and that there is $C \ge 0$ with $|u(x)| \le C(1 + d_g(0, x))^k$ for every $x$. The base point is the origin and the degree $k$ is a natural number; the paper's $\mathcal{H}_d$ allows real $d \ge 0$.
--
--   **The Euclidean count.** `euclideanDimension n k` is the number $\binom{n+k-1}{k} + \binom{n+k-2}{k-1}$ (natural-number subtraction), the right side of the paper's formula (1.1) for $h_k(\mathbb{R}^n, g_{\mathrm{E}})$, $k \ge 1$. It is defined by this formula: no statement here identifies it with the dimension of a space of harmonic functions for the flat metric.
--
--   **The claim.** `MainClaim` is the proposition, defined and not proved here, that there are $n$, $k$ and a smooth metric $g$ on $\mathbb{R}^n$ with $n$ even, $n \ge 8$ and $k \ge 2$, such that $g$ is complete, has nonnegative Ricci curvature, is Euclidean near the origin and has asymptotic volume ratio strictly between $0$ and $1$, and such that there are `euclideanDimension n k` $+ 1$ linearly independent functions $u_i$ with `HarmonicGrowth g k (u i)`.
-- source:
--   OpenAI, A counterexample to integer-degree harmonic dimension comparison, OpenAI Math Release preprint, September 25, 2026, https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-counterexample-to-integer-degree-harmonic-dimension-comparison-September-25-2026/paper.pdf, p. 1, §1 (the metric, harmonic functions of polynomial growth, and the Euclidean dimension count); Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/HarmonicGrowth.lean (result family 361), Apache License 2.0

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

namespace OAI

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff

namespace HarmonicCounterexample

abbrev Space (n : ℕ) := Fin n → ℝ
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- A genuine smooth positive definite covariant metric tensor on R^n. -/
structure SmoothMetric (n : ℕ) where
  coeff : Space n → Mat n
  smooth : ∀ i j, ContDiff ℝ ∞ (fun x => coeff x i j)
  positive : ∀ x, (coeff x).PosDef

/-- The coordinate directional derivative. -/
def coordDeriv {n : ℕ} (i : Fin n) (f : Space n → ℝ) (x : Space n) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

/-- Levi-Civita connection in the single global Cartesian chart. -/
def christoffel {n : ℕ} (g : SmoothMetric n) (x : Space n)
    (k i j : Fin n) : ℝ :=
  (1 / 2 : ℝ) * ∑ l, (g.coeff x)⁻¹ k l *
    (coordDeriv i (fun y => g.coeff y j l) x +
     coordDeriv j (fun y => g.coeff y i l) x -
     coordDeriv l (fun y => g.coeff y i j) x)

/-- Ricci tensor, with the convention in which the round sphere has positive Ricci. -/
def ricci {n : ℕ} (g : SmoothMetric n) (x : Space n) (i j : Fin n) : ℝ :=
  (∑ k, (coordDeriv k (fun y => christoffel g y k i j) x -
    coordDeriv j (fun y => christoffel g y k i k) x)) +
  ∑ k, ∑ l, (christoffel g x k i j * christoffel g x l k l -
    christoffel g x l i k * christoffel g x k j l)

def RicciNonnegative {n : ℕ} (g : SmoothMetric n) : Prop :=
  ∀ (x v : Space n), 0 ≤ ∑ i, ∑ j, ricci g x i j * v i * v j

/-- Trace of the covariant Hessian, i.e. the Laplace-Beltrami operator. -/
def laplaceBeltrami {n : ℕ} (g : SmoothMetric n) (u : Space n → ℝ)
    (x : Space n) : ℝ :=
  ∑ i, ∑ j, (g.coeff x)⁻¹ i j *
    (coordDeriv i (coordDeriv j u) x - ∑ k, christoffel g x k i j * coordDeriv k u x)

/-- Riemannian length of a path on the unit parameter interval. -/
def pathLength {n : ℕ} (g : SmoothMetric n) (γ : ℝ → Space n) : ℝ :=
  ∫ t in (0 : ℝ)..1, Real.sqrt
    (∑ i, ∑ j, g.coeff (γ t) i j * deriv γ t i * deriv γ t j)

/-- Infimum of smooth path lengths, the intrinsic Riemannian distance. -/
def distance {n : ℕ} (g : SmoothMetric n) (x y : Space n) : ℝ :=
  sInf {L : ℝ | ∃ γ : ℝ → Space n,
    ContDiff ℝ 1 γ ∧ γ 0 = x ∧ γ 1 = y ∧ L = pathLength g γ}

/-- Sequential metric completeness, for the intrinsic distance, not the background one. -/
def Complete {n : ℕ} (g : SmoothMetric n) : Prop :=
  ∀ z : ℕ → Space n,
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ p ≥ N, ∀ q ≥ N, distance g (z p) (z q) < ε) →
    ∃ x : Space n, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ p ≥ N, distance g (z p) x < ε

def EuclideanNearOrigin {n : ℕ} (g : SmoothMetric n) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ x : Space n, (∑ i, x i ^ 2) < ε ^ 2 → g.coeff x = 1

/-- Riemannian measure of the intrinsic open ball, retaining infinite values. -/
def ballVolume {n : ℕ} (g : SmoothMetric n) (R : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in {x : Space n | distance g 0 x < R},
    ENNReal.ofReal (Real.sqrt (g.coeff x).det) ∂volume

/-- The ordinary Euclidean unit ball volume, in Cartesian Lebesgue measure. -/
def omega (n : ℕ) : ℝ≥0∞ :=
  volume {x : Space n | (∑ i, x i ^ 2) < 1}

/-- The volume-ratio limit is finite, positive, and strictly below one. -/
def PositiveSubunitAVR {n : ℕ} (g : SmoothMetric n) : Prop :=
  ∃ a : ℝ, 0 < a ∧ a < 1 ∧
    Tendsto (fun R : ℝ => ballVolume g R / (omega n * ENNReal.ofReal (R ^ n)))
      atTop (𝓝 (ENNReal.ofReal a))

/-- Membership in the actual space H_k, with the bound required at every point. -/
def HarmonicGrowth {n : ℕ} (g : SmoothMetric n) (k : ℕ) (u : Space n → ℝ) : Prop :=
  ContDiff ℝ ∞ u ∧ (∀ x, laplaceBeltrami g u x = 0) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |u x| ≤ C * (1 + distance g 0 x) ^ k


def euclideanDimension (n k : ℕ) : ℕ :=
  (n + k - 1).choose k + (n + k - 2).choose (k - 1)

/-- The manuscript's unconditional main existence claim. -/
def MainClaim : Prop :=
  ∃ (n k : ℕ) (g : SmoothMetric n), Even n ∧ 8 ≤ n ∧ 2 ≤ k ∧
    Complete g ∧ RicciNonnegative g ∧ EuclideanNearOrigin g ∧ PositiveSubunitAVR g ∧
    ∃ u : Fin (euclideanDimension n k + 1) → (Space n → ℝ),
      LinearIndependent ℝ u ∧ ∀ i, HarmonicGrowth g k (u i)

end HarmonicCounterexample

end

end OAI


