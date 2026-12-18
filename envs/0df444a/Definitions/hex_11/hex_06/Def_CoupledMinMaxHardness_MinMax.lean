-- Prove2me | Definitions.hex_11.hex_06.Def_CoupledMinMaxHardness_MinMax
-- name    : CoupledMinMaxHardness_MinMax
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:08:23.592672+00:00
-- url     : https://prove2.me/theorems/1106f071-4c04-58a3-99c1-4e289c4476df
-- title:
--   Problem 1 and Section 2 — bilinear constraints, relaxed slices, smooth payoffs, (ϵ,δ,ν)-solutions of LocalMinMax
-- statement:
--   The constrained min-max setting of Section 2 (pp. 8-12).
--
--   * A constraint piece is $h(x,y)=x^\top By+b_1^\top x+b_2^\top y+c$ (Equation (4), p. 9); it is **linear** when $B=0$. A constraint function is $g=\max_{j\in[m]}h_j$ for a nonempty list of pieces; the standing assumption (p. 8) is $g:[0,1]^d\times[0,1]^d\to[-1,1]$ ($\mathrm{ConstraintOK}$).
--   * $K_1^\nu(y)=\{x'\in[0,1]^d:g_1(x',y)\le\nu\}$, $K_2^\nu(x)=\{y'\in[0,1]^d:g_2(x,y')\le\nu\}$; $K_i=K_i^0$. Jointly convex constraints: $g_1=g_2=g$ with linear pieces, $K=\{(x,y)\in[0,1]^{2d}:g(x,y)\le0\}$. Independent constraints promise $K_1(y)\neq\emptyset$, $K_2(x)\neq\emptyset$ for all $x,y\in[0,1]^d$.
--   * A payoff is $f$ with gradient blocks $(\nabla_xf,\nabla_yf)$. The **promise** $\mathrm{Promise}(G,L)$: $f$ is $G$-Lipschitz on $[0,1]^{2d}$, $\nabla f$ is $L$-Lipschitz there ($L$-smooth), and $(\nabla_xf,\nabla_yf)$ is the derivative of $f$ within $[0,1]^{2d}$ at every point of the cube.
--   * An **$(\epsilon,\delta,\nu)$-solution to LocalMinMax** (Problem 1, p. 10) is $(x^\star,y^\star)\in[0,1]^d\times[0,1]^d$ with $g_i(x^\star,y^\star)\le\nu$, $f(x^\star,y^\star)\le f(x,y^\star)+\epsilon$ for all $x\in K_1^\nu(y^\star)$ with $\|x-x^\star\|\le\delta$, and $f(x^\star,y^\star)\ge f(x^\star,y)-\epsilon$ for all $y\in K_2^\nu(x^\star)$ with $\|y-y^\star\|\le\delta$.
--   * The **local regime** (Problem 2) is $\delta<\sqrt{2\epsilon/L}$. The pseudo-gradient pairing is $(\nabla_xf,-\nabla_yf)^\top(x'-x,y'-y)$.
--   * Objective classes: $f$ **quadratic in $x$ and linear in $y$** ($f=x^\top Qx+x^\top By+h^\top x+k^\top y+c$ on the cube: a polynomial of total degree at most $2$ without terms quadratic in $y$, as in Theorem 1.1, p. 3); $f$ **bilinear** ($f=x^\top By+a^\top x+b^\top y+k$ on the cube); the gradient bound $\sup_{x,y\in[0,1]^d}\|\nabla f(x,y)\|_\infty\le G_\infty$.
-- source:
--   arXiv:2411.03248v3, Section 2 and Problem 1, pp. 8-10

import Mathlib
import Definitions.hex_1b.hex_c3.Def_CoupledMinMaxHardness_Geometry

set_option autoImplicit false

open scoped Matrix

namespace CoupledMinMaxHardness

/-! The constrained min-max setting of Bernasconi, Castiglioni, Celli and Farina,
arXiv:2411.03248v3, Section 2, pp. 8-12: a payoff `f : [0,1]^d × [0,1]^d → ℝ` with its gradient,
bilinearly coupled constraints `g₁, g₂` (Equation (4)), their relaxed slices `K₁^ν(y)`, `K₂^ν(x)`,
and the approximate local min-max solutions of Problem 1 (LocalMinMax). -/

/-- One bilinear-affine constraint piece `h(x, y) = xᵀ B y + b₁ᵀ x + b₂ᵀ y + c` (Equation (4),
p. 9). -/
structure BPiece (d : ℕ) where
  B : Matrix (Fin d) (Fin d) ℝ
  b1 : Fin d → ℝ
  b2 : Fin d → ℝ
  c : ℝ

/-- The value `h(x, y) = xᵀ B y + b₁ᵀ x + b₂ᵀ y + c`. -/
def BPiece.eval {d : ℕ} (h : BPiece d) (x y : Fin d → ℝ) : ℝ :=
  dot x (h.B *ᵥ y) + dot h.b1 x + dot h.b2 y + h.c

/-- A constraint piece is **linear** (affine in `(x, y)`, "without the bilinear component", p. 9)
when `B = 0`. -/
def BPiece.IsLinear {d : ℕ} (h : BPiece d) : Prop :=
  h.B = 0

/-- The constraint function `g(x, y) = max_{j∈[m]} h_j(x, y)` of a list of pieces `h_1, …, h_m`
(Equation (4), p. 9). The list is required to be nonempty wherever a constraint function is
used (`ConstraintOK`); the value `0` for the empty list is a placeholder. -/
def gval {d : ℕ} : List (BPiece d) → (Fin d → ℝ) → (Fin d → ℝ) → ℝ
  | [], _, _ => 0
  | h :: hs, x, y => hs.foldl (fun acc h' => max acc (h'.eval x y)) (h.eval x y)

/-- The standing assumptions on a constraint function (Section 2, p. 8: "functional constraints
g₁, g₂ : [0,1]^d × [0,1]^d → [−1, 1]"; Equation (4): `m ≥ 1` pieces): the list of pieces is
nonempty and `g` takes values in `[−1, 1]` on the cube. -/
def ConstraintOK {d : ℕ} (g : List (BPiece d)) : Prop :=
  g ≠ [] ∧ ∀ x ∈ cube d, ∀ y ∈ cube d, gval g x y ∈ Set.Icc (-1 : ℝ) 1

/-- The relaxed feasible slice of the minimizing player, `K₁^ν(y) = {x′ ∈ [0,1]^d : g₁(x′, y) ≤ ν}`
(p. 9). `K₁(y)` is `K1 g₁ 0 y`. -/
def K1 {d : ℕ} (g1 : List (BPiece d)) (ν : ℝ) (y : Fin d → ℝ) : Set (Fin d → ℝ) :=
  {x | x ∈ cube d ∧ gval g1 x y ≤ ν}

/-- The relaxed feasible slice of the maximizing player, `K₂^ν(x) = {y′ ∈ [0,1]^d : g₂(x, y′) ≤ ν}`
(p. 9). -/
def K2 {d : ℕ} (g2 : List (BPiece d)) (ν : ℝ) (x : Fin d → ℝ) : Set (Fin d → ℝ) :=
  {y | y ∈ cube d ∧ gval g2 x y ≤ ν}

/-- The joint feasible set `K = {(x, y) ∈ [0,1]^{2d} : g(x, y) ≤ 0}` of jointly convex constraints
(p. 9). -/
def JointSet {d : ℕ} (g : List (BPiece d)) : Set ((Fin d → ℝ) × (Fin d → ℝ)) :=
  {p | p.1 ∈ cube d ∧ p.2 ∈ cube d ∧ gval g p.1 p.2 ≤ 0}

/-- **Jointly convex constraints** (p. 9): `g₁ = g₂ = g` with `g` linear in `(x, y)`, i.e. a maximum
of affine pieces. -/
def IsJointlyConvex {d : ℕ} (g1 g2 : List (BPiece d)) : Prop :=
  g1 = g2 ∧ ∀ h ∈ g1, h.IsLinear

/-- The promise of the independent-constraint classes (Problems 5 and 7, p. 12): `K₁(y) ≠ ∅` for all
`y ∈ [0,1]^d` and `K₂(x) ≠ ∅` for all `x ∈ [0,1]^d` (unrelaxed slices). -/
def IndepNonempty {d : ℕ} (g1 g2 : List (BPiece d)) : Prop :=
  (∀ y ∈ cube d, (K1 g1 0 y).Nonempty) ∧ (∀ x ∈ cube d, (K2 g2 0 x).Nonempty)

/-- A payoff function `f(x, y)` together with the two blocks `∇ₓf`, `∇_y f` of its gradient, as
supplied by the two circuits of Problems 1 and 3. -/
structure MMFun (d : ℕ) where
  f : (Fin d → ℝ) → (Fin d → ℝ) → ℝ
  gx : (Fin d → ℝ) → (Fin d → ℝ) → Fin d → ℝ
  gy : (Fin d → ℝ) → (Fin d → ℝ) → Fin d → ℝ

/-- `f` is `G`-Lipschitz on `[0,1]^{2d}` (p. 8): `|f(x,y) − f(x′,y′)| ≤ G ∥(x,y) − (x′,y′)∥`. -/
def MMFun.LipschitzOn {d : ℕ} (M : MMFun d) (G : ℝ) : Prop :=
  ∀ x ∈ cube d, ∀ y ∈ cube d, ∀ x' ∈ cube d, ∀ y' ∈ cube d,
    |M.f x y - M.f x' y'| ≤ G * nrm2 (x - x') (y - y')

/-- `f` is `L`-smooth on `[0,1]^{2d}` (p. 8): `∥∇f(x,y) − ∇f(x′,y′)∥ ≤ L ∥(x,y) − (x′,y′)∥`. -/
def MMFun.SmoothOn {d : ℕ} (M : MMFun d) (L : ℝ) : Prop :=
  ∀ x ∈ cube d, ∀ y ∈ cube d, ∀ x' ∈ cube d, ∀ y' ∈ cube d,
    nrm2 (M.gx x y - M.gx x' y') (M.gy x y - M.gy x' y') ≤ L * nrm2 (x - x') (y - y')

/-- The linear form `(u, v) ↦ (u₀, v₀)ᵀ(u, v)` on `ℝ^d × ℝ^d`. -/
noncomputable def gradCLM {d : ℕ} (u0 v0 : Fin d → ℝ) :
    ((Fin d → ℝ) × (Fin d → ℝ)) →L[ℝ] ℝ :=
  (∑ i, u0 i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).comp
      (ContinuousLinearMap.fst ℝ _ _) +
    (∑ i, v0 i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).comp
      (ContinuousLinearMap.snd ℝ _ _)

/-- The gradient circuit computes the gradient of `f` on the cube: at every point of `[0,1]^{2d}`,
`(∇ₓf, ∇_y f)` is the derivative of `f` within `[0,1]^{2d}`. -/
def MMFun.GradientOn {d : ℕ} (M : MMFun d) : Prop :=
  ∀ p ∈ cube d ×ˢ cube d,
    HasFDerivWithinAt (fun q : (Fin d → ℝ) × (Fin d → ℝ) => M.f q.1 q.2)
      (gradCLM (M.gx p.1 p.2) (M.gy p.1 p.2)) (cube d ×ˢ cube d) p

/-- The promise of Problems 1 and 3 (p. 11, "Promises"): the circuits output function and gradient
values consistent with the constants, i.e. `f` is `G`-Lipschitz and `L`-smooth and the second
circuit is its gradient. -/
def MMFun.Promise {d : ℕ} (M : MMFun d) (G L : ℝ) : Prop :=
  M.LipschitzOn G ∧ M.SmoothOn L ∧ M.GradientOn

/-- The pseudo-gradient pairing `(∇ₓf(x,y), −∇_y f(x,y))ᵀ(x′ − x, y′ − y)` (pp. 15, 27). -/
def MMFun.pseudoPair {d : ℕ} (M : MMFun d) (x y x' y' : Fin d → ℝ) : ℝ :=
  dot (M.gx x y) (x' - x) + -dot (M.gy x y) (y' - y)

/-- An **`(ϵ, δ, ν)`-solution to LocalMinMax** (Problem 1, p. 10): `(x⋆, y⋆) ∈ [0,1]^d × [0,1]^d`
with `gᵢ(x⋆, y⋆) ≤ ν` for `i ∈ {1, 2}`,
`f(x⋆, y⋆) ≤ f(x, y⋆) + ϵ` for all `x ∈ [0,1]^d` with `∥x − x⋆∥ ≤ δ` and `g₁(x, y⋆) ≤ ν`, and
`f(x⋆, y⋆) ≥ f(x⋆, y) − ϵ` for all `y ∈ [0,1]^d` with `∥y − y⋆∥ ≤ δ` and `g₂(x⋆, y) ≤ ν`. -/
def IsLocalSol {d : ℕ} (M : MMFun d) (g1 g2 : List (BPiece d)) (ε δ ν : ℝ)
    (x y : Fin d → ℝ) : Prop :=
  x ∈ cube d ∧ y ∈ cube d ∧ gval g1 x y ≤ ν ∧ gval g2 x y ≤ ν ∧
  (∀ x' ∈ K1 g1 ν y, nrm (x' - x) ≤ δ → M.f x y ≤ M.f x' y + ε) ∧
  (∀ y' ∈ K2 g2 ν x, nrm (y' - y) ≤ δ → M.f x y ≥ M.f x y' - ε)

/-- The **local regime** of Problem 2 (LR-LocalMinMax, p. 10): `δ < √(2ϵ/L)`. -/
def LocalRegime (ε δ L : ℝ) : Prop :=
  δ < Real.sqrt (2 * ε / L)

/-- `f` is **quadratic in `x` and linear in `y`** on the cube (Theorem 3.1, p. 14; Theorem 1.1,
p. 3: "the function f is a degree-2 polynomial quadratic in x and linear in y"; p. 46: "a
second-degree polynomial in x and y"): on `[0,1]^{2d}`,
`f(x, y) = xᵀQx + xᵀBy + hᵀx + kᵀy + c`, a polynomial of total degree at most two without
terms quadratic in `y`. (Such an `f` is nonconvex-concave.) -/
def MMFun.QuadLin {d : ℕ} (M : MMFun d) : Prop :=
  ∃ (Q B : Matrix (Fin d) (Fin d) ℝ) (h k : Fin d → ℝ) (c : ℝ),
    ∀ x ∈ cube d, ∀ y ∈ cube d,
      M.f x y = dot x (Q *ᵥ x) + dot x (B *ᵥ y) + dot h x + dot k y + c

/-- `f` is **bilinear** (convex-concave bilinear objective of Theorem 3.2, p. 14):
`f(x, y) = xᵀ B y + aᵀ x + bᵀ y + k` on `[0,1]^{2d}`. -/
def MMFun.Bilinear {d : ℕ} (M : MMFun d) : Prop :=
  ∃ (B : Matrix (Fin d) (Fin d) ℝ) (a b : Fin d → ℝ) (k : ℝ),
    ∀ x ∈ cube d, ∀ y ∈ cube d, M.f x y = dot x (B *ᵥ y) + dot a x + dot b y + k

/-- The gradient bound `sup_{x,y∈[0,1]^d} ∥∇f(x, y)∥∞ ≤ G∞` (Theorem 3.1, p. 14): every coordinate
of `(∇ₓf, ∇_y f)` is at most `G∞` in absolute value on the cube. -/
def MMFun.GradInfBound {d : ℕ} (M : MMFun d) (Ginf : ℝ) : Prop :=
  ∀ x ∈ cube d, ∀ y ∈ cube d, infNorm (M.gx x y) ≤ Ginf ∧ infNorm (M.gy x y) ≤ Ginf

end CoupledMinMaxHardness


