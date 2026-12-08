-- Prove2me | Definitions.hex_28.hex_9a.Def_LRClustering_Main_Setting
-- name    : LRClustering_Main_Setting
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T02:55:42.360059+00:00
-- url     : https://prove2.me/theorems/289aea02-6406-5fef-a724-ca00524702d0
-- title:
--   Quantum systems on a finite metric space: $\mathcal A_X$, interactions, $H$, $\tau_t$, $D(X)$, $d(x,Y)$, $\|\Phi\|_\lambda$, $C_B(x,t)$
-- statement:
--   Let $(V,d)$ be a finite metric space of vertices. Vertex $x$ carries the Hilbert space $\mathcal H_x=\mathbb C^{n(x)}$, and $\mathcal H_V=\bigotimes_{x\in V}\mathcal H_x$ has the product basis indexed by configurations $\sigma=(\sigma_x)_{x\in V}$, $\sigma_x\in\{0,\dots,n(x)-1\}$. The algebra $\mathcal A_V=\mathcal B(\mathcal H_V)$ consists of the complex matrices indexed by configurations, with the operator norm $\|\cdot\|$.
--
--   1. **Local algebras.** For $X\subseteq V$, an operator $M$ belongs to $\mathcal A_X$ if $M=m\otimes 1_{V\setminus X}$ for an operator $m$ on $\mathcal H_X=\bigotimes_{x\in X}\mathcal H_x$. In the product basis, $M_{\sigma\tau}=m_{\sigma|_X,\tau|_X}$ if $\sigma$ and $\tau$ agree outside $X$, and $M_{\sigma\tau}=0$ otherwise. We write $\mathcal A_x=\mathcal A_{\{x\}}$.
--   2. **Interaction, Hamiltonian, dynamics.** An interaction is a map $\Phi$ from the subsets of $V$ to $\mathcal A_V$ with $\Phi(X)\in\mathcal A_X$ and $\Phi(X)=\Phi(X)^*$ for every $X$. The Hamiltonian is $H=\sum_{X\subseteq V}\Phi(X)$, and the dynamics is $\tau_t(A)=e^{itH}Ae^{-itH}$ for $t\in\mathbb R$. The commutator is $[A,B]=AB-BA$.
--   3. **Diameter and distance.** $D(X)=\max\{d(x,y):x,y\in X\}$ for nonempty $X$, and $d(x,Y)=\min_{y\in Y}d(x,y)$ for nonempty $Y$.
--   4. **Interaction norm (Eq. (1)).** For $\lambda>0$ and a uniform bound $N$ on the site dimensions,
--   $$\|\Phi\|_\lambda=\sup_{x\in V}\sum_{X\ni x}|X|\,\|\Phi(X)\|\,N^{2|X|}\,e^{\lambda D(X)}.$$
--   5. **Commutator bound function (Eqs. (2)-(3)).** For $B\in\mathcal A_V$, $x\in V$ and $t\in\mathbb R$,
--   $$C_B(x,t)=\sup_{A\in\mathcal A_x,\ A\neq0}\frac{\|[\tau_t(A),B]\|}{\|A\|}.$$
--
--   **Formalization Note** The site spaces are $\mathbb C^{n(x)}$ with a site-dependent dimension. The published `LatticeHamSim_CommLR_Setting` is not reused, because it fixes one local dimension at every site. The paper prints $\mathcal H_X=\bigotimes_{x\in V}\mathcal H_x$; this is read as $\bigotimes_{x\in X}$, since $\mathcal A_X$ must depend on $X$. The norm is Mathlib's $L^2$ operator norm on matrices (`Matrix.Norms.L2Operator`), which is the C*-norm of $\mathcal B(\mathcal H_V)$. The exponential is `NormedSpace.exp`. `diam ∅ = 0` and `setDist x ∅ = 0` are conventions. The sums $\sum_{X\ni x}$ never contain $\emptyset$, and every statement using $d(x,Y)$ assumes $Y$ nonempty. $\|\Phi\|_\lambda$ is a real supremum over the finite type $V$, which is a maximum. $C_B(x,t)$ is a real `sSup`. For a Hermitian $H$, $\tau_t$ is isometric, so the set is bounded above by $2\|B\|$, and it contains the value at $A=1$ whenever $\mathcal H_V\neq0$.
-- source:
--   Nachtergaele, Sims, Lieb-Robinson Bounds and the Exponential Clustering Theorem, arXiv:math-ph/0506030v3, Sec. 2, p. 2 (setting, Eq. (1)); Eqs. (2)-(3), p. 3

import Mathlib

/-!
# Finite quantum spin systems on a finite metric space

Nachtergaele and Sims, *Lieb-Robinson Bounds and the Exponential Clustering Theorem*,
arXiv:math-ph/0506030v3, Sec. 2 (p. 2), Eq. (1) (p. 2), Eqs. (2)-(3) (p. 3).

The vertex set `V` is a finite metric space. The site `x` carries the Hilbert space
`H_x = ℂ^{n x}`, so `H_V = ⊗_{x ∈ V} H_x` has the product basis indexed by configurations
`σ : (x : V) → Fin (n x)`, and `A_V = B(H_V)` is the algebra of complex matrices indexed by
configurations, with the operator (C*-) norm `‖·‖` (`Matrix.Norms.L2Operator`).
An operator is in `A_X` when it is `m ⊗ 1_{V ∖ X}` for an operator `m` on `H_X = ⊗_{x ∈ X} H_x`.
-/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LRClustering.Main

open Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Configurations of the product basis of `H_V = ⊗_{x ∈ V} ℂ^{n x}`: one basis index per site. -/
abbrev Cfg (n : V → ℕ) : Type _ := (x : V) → Fin (n x)

/-- `A_V = B(H_V)`: complex matrices indexed by configurations (operators on `H_V`). -/
abbrev Obs (n : V → ℕ) : Type _ := Matrix (Cfg n) (Cfg n) ℂ

/-- `M ∈ A_X` (Sec. 2, p. 2): `M = m ⊗ 1_{V ∖ X}` for an operator `m` on
`H_X = ⊗_{x ∈ X} H_x`. In the product basis, the entry `M σ τ` vanishes unless `σ` and `τ` agree
outside `X`, and then equals the entry of `m` at the restrictions of `σ` and `τ` to `X`. -/
def SupportedOn {n : V → ℕ} (X : Finset V) (M : Obs n) : Prop :=
  ∃ m : Matrix ((x : X) → Fin (n x)) ((x : X) → Fin (n x)) ℂ,
    ∀ σ τ : Cfg n,
      M σ τ = if (∀ y, y ∉ X → σ y = τ y) then m (fun x => σ x) (fun x => τ x) else 0

/-- An interaction (Sec. 2, p. 2): a map `Φ` from the subsets of `V` to `A_V` with
`Φ(X) ∈ A_X` and `Φ(X) = Φ(X)*` for every `X ⊆ V`. -/
def IsInteraction {n : V → ℕ} (Φ : Finset V → Obs n) : Prop :=
  ∀ X : Finset V, SupportedOn X (Φ X) ∧ (Φ X).IsHermitian

/-- The Hamiltonian `H = ∑_{X ⊆ V} Φ(X)` (Sec. 2, p. 2). -/
def hamiltonian {n : V → ℕ} (Φ : Finset V → Obs n) : Obs n :=
  ∑ X : Finset V, Φ X

/-- The dynamics `τ_t(A) = e^{itH} A e^{−itH}` (Sec. 2, p. 2), with the matrix exponential. -/
def dyn {n : V → ℕ} (Φ : Finset V → Obs n) (t : ℝ) (A : Obs n) : Obs n :=
  NormedSpace.exp ((Complex.I * (t : ℂ)) • hamiltonian Φ) * A *
    NormedSpace.exp ((-(Complex.I * (t : ℂ))) • hamiltonian Φ)

/-- The commutator `[A, B] = AB − BA`. -/
def comm {n : V → ℕ} (A B : Obs n) : Obs n := A * B - B * A

variable [MetricSpace V]

/-- The diameter `D(X) = max {d(x, y) | x, y ∈ X}` (Sec. 2, p. 2) of a nonempty `X`; `D(∅) = 0`
(the value is never used: `Φ(∅)` does not occur in the sums `∑_{X ∋ x}`). -/
def diam (X : Finset V) : ℝ :=
  if h : X.Nonempty then (X ×ˢ X).sup' (h.product h) (fun p => dist p.1 p.2) else 0

/-- The distance `d(x, Y) = min_{y ∈ Y} d(x, y)` from a vertex to a nonempty set of vertices
(standard; used in Eqs. (6), (7), (10)-(12)). Every statement using it assumes `Y` nonempty; the
value `0` at `Y = ∅` is a convention that never enters. -/
def setDist (x : V) (Y : Finset V) : ℝ :=
  if h : Y.Nonempty then Y.inf' h (fun y => dist x y) else 0

/-- The interaction norm of Eq. (1) (p. 2), for `λ > 0` and the uniform bound `N` on the
single-site dimensions:
`‖Φ‖_λ = sup_{x ∈ V} ∑_{X ∋ x} |X| ‖Φ(X)‖ N^{2|X|} e^{λ D(X)}`.
For finite `V` the supremum is a maximum over the finite (nonempty, as soon as a vertex exists)
range. -/
def lamNorm {n : V → ℕ} (N : ℕ) (lam : ℝ) (Φ : Finset V → Obs n) : ℝ :=
  ⨆ x : V, ∑ X ∈ Finset.univ.filter (fun X : Finset V => x ∈ X),
    (X.card : ℝ) * ‖Φ X‖ * (N : ℝ) ^ (2 * X.card) * Real.exp (lam * diam X)

/-- `C_B(x, t)` of Eqs. (2)-(3) (p. 3): the supremum over nonzero `A ∈ A_x` of
`‖[τ_t(A), B]‖ / ‖A‖`. The set is bounded above by `2‖B‖` for a Hermitian Hamiltonian, and it is
nonempty (it contains the value at `A = 1`) as soon as `H_V ≠ 0`. -/
def CB {n : V → ℕ} (Φ : Finset V → Obs n) (B : Obs n) (x : V) (t : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ A : Obs n, SupportedOn {x} A ∧ A ≠ 0 ∧
    r = ‖comm (dyn Φ t A) B‖ / ‖A‖}

end LRClustering.Main


