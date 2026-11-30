-- Prove2me | Definitions.hex_2e.hex_11.Def_NetworkEquilibriumCLS_LinearNash_LinearKKT2D
-- name    : NetworkEquilibriumCLS_LinearNash_LinearKKT2D
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T08:24:12.876763+00:00
-- url     : https://prove2.me/theorems/2e11637c-f657-4920-8195-897bbb759928
-- title:
--   Truncated linear circuits and 2D-linear-KKT (FGHS25, Def. 2)
-- statement:
--   Linear arithmetic circuits with truncated linear gates and the **2D-linear-KKT** search problem of Fearnley, Goldberg, Hollender and Savani.
--
--   A *truncated linear gate* with rational parameters $a,b,c$ reads two earlier variables $x_\ell, x_r$ and outputs
--   $$x_k := T(a x_\ell + b x_r + c),\qquad T(t)=\max\{0,\min\{1,t\}\}.$$
--   A circuit $C$ has two input variables $x_1,x_2$ followed by its gates; its output is the last variable, giving a piecewise-linear function $f:\mathbb R^2\to\mathbb R$. For a perturbation vector $\pi$ (one entry per gate), the perturbed circuit $C^\pi$ replaces gate $k$ by $x_k := T(a x_\ell + b x_r + c + \pi_k)$; let $f^\pi$ be its function.
--
--   For $\delta>0$ the **$\delta$-generalized circuit gradient** at $y\in\mathbb R^2$ is
--   $$\tilde\partial_\delta C(y) := \operatorname{conv}\{\nabla f^\pi(y) : \pi\in[-\delta,\delta]^m,\ f^\pi \text{ differentiable at } y\}.$$
--
--   **2D-linear-KKT.** Given $\varepsilon,\delta>0$ and such a circuit $C$, find a rational $y\in[0,1]^2$ for which some $u\in\tilde\partial_\delta C(y)$ satisfies, for $i=1,2$: if $y_i>0$ then $u_i\le\varepsilon$, and if $y_i<1$ then $u_i\ge-\varepsilon$.
--
--   This is the intermediate problem through which FGHS25 transfers CLS-hardness to quadratic programs (Section 3 reduces it to quadratic-KKT; Sections 4 and 5 show it is CLS-hard).
--
--   **Formalization Note** Instances are encoded as the gate list (each gate as $\ell, r, a, b, c$) followed by $\varepsilon$ and $\delta$ in the platform's self-delimiting binary codes; validity requires at least one gate and that gate $k$ (0-based) reads only variables with index $<k+2$. Perturbations are functions $\mathbb N\to\mathbb R$ bounded by $\delta$ everywhere (entries beyond the gate count are irrelevant). Differentiability is Fréchet differentiability on $\mathbb R^2$, and the gradient components are $Df^\pi(y)(e_j)$. Answers are rational vectors encoded with `encVector`.
-- source:
--   Fearnley, Goldberg, Hollender, Savani, The Complexity of Computing KKT Solutions of Quadratic Programs, J. ACM 72(5) 2025 (arXiv:2311.13738), Section 2.1, Definition 2 (pp. 13-14 of the arXiv version)

import Mathlib
import Definitions.hex_98.hex_93.Def_NetworkEquilibriumCLS_LinearNash_Complexity

noncomputable section

namespace NetworkEquilibriumCLS.LinearNash.FGHS25

/-- A truncated linear gate `x := T(a * x_l + b * x_r + c)` reading two earlier variables. -/
structure TLGate where
  l : ℕ
  r : ℕ
  a : ℚ
  b : ℚ
  c : ℚ

def tlGateCode (g : TLGate) : List Bool :=
  encNat g.l ++ encNat g.r ++ encRat g.a ++ encRat g.b ++ encRat g.c

/-- Evaluate the gates in order, appending each value; the gate with index `k` (0-based)
receives the additive perturbation `π k` inside the truncation. -/
def tlStep (π : ℕ → ℝ) : List ℝ → List TLGate → List ℝ
  | vals, [] => vals
  | vals, g :: gs =>
      tlStep π (vals ++ [clip (g.a * vals.getD g.l 0 + g.b * vals.getD g.r 0 + g.c +
        π (vals.length - 2))]) gs

/-- The function `f^π : ℝ² → ℝ` computed by the perturbed circuit: the last variable. -/
def tlOutput (gates : List TLGate) (π : ℕ → ℝ) (y : Fin 2 → ℝ) : ℝ :=
  (tlStep π [y 0, y 1] gates).getD (gates.length + 1) 0

/-- Variables `0, 1` are the inputs; gate `k` computes variable `k + 2` from earlier variables. -/
def TLValid (gates : List TLGate) : Prop :=
  gates ≠ [] ∧ ∀ k (h : k < gates.length), gates[k].l < k + 2 ∧ gates[k].r < k + 2

/-- The δ-generalized circuit gradient: the convex hull of the gradients of all
δ-perturbed circuits that are differentiable at `y`. -/
def circuitGrad (gates : List TLGate) (δ : ℝ) (y : Fin 2 → ℝ) : Set (Fin 2 → ℝ) :=
  convexHull ℝ {u | ∃ π : ℕ → ℝ, (∀ k, |π k| ≤ δ) ∧
    DifferentiableAt ℝ (tlOutput gates π) y ∧
    u = fun j => fderiv ℝ (tlOutput gates π) y (Pi.single j 1)}

def encTL (gates : List TLGate) (ε δ : ℚ) : List Bool :=
  encList tlGateCode gates ++ encRat ε ++ encRat δ

/-- 2D-linear-KKT (FGHS25, Definition 2). -/
def linear2dSearch : SearchProblem where
  valid x := ∃ (gates : List TLGate) (ε δ : ℚ), TLValid gates ∧ 0 < ε ∧ 0 < δ ∧
    encTL gates ε δ = x
  answer x y := ∃ (gates : List TLGate) (ε δ : ℚ), TLValid gates ∧ 0 < ε ∧ 0 < δ ∧
    encTL gates ε δ = x ∧ ∃ z : Fin 2 → ℚ, encVector z = y ∧
      ∃ u ∈ circuitGrad gates δ (fun i => (z i : ℝ)), BoxSigns u (fun i => (z i : ℝ)) ε

end NetworkEquilibriumCLS.LinearNash.FGHS25


