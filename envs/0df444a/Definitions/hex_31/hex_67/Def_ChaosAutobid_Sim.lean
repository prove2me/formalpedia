-- Prove2me | Definitions.hex_31.hex_67.Def_ChaosAutobid_Sim
-- name    : ChaosAutobid_Sim
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T20:54:21.710273+00:00
-- url     : https://prove2.me/theorems/316702f1-5ca7-5d63-a824-58c1d7e05be8
-- title:
--   The class (4), Assumption 3.1 (normalized box [1.1, 1.9]^d, robust boundedness) and ε-simulation by a projection (Definition 3.6)
-- statement:
--   The **class (4)** consists of the systems $dx_i/dt = \langle A_{i,:}, x\rangle + h_i(x_i)$, $i = 1,\dots,d$, with $A$ a real $d\times d$ matrix and each $h_i$ depending only on $x_i$; $F$ denotes the vector field.
--
--   **Assumption 3.1** (normalized to the box $[1.1,1.9]^d$, as the paper does "without any loss of generality"), for a constant $L \ge 0$ and a set $X_0$ of initial states: each $h_i$ is continuous on $[1.1,1.9]$ and differentiable almost everywhere there with $|h_i'| \le L$ almost everywhere, and there is $\varepsilon_0 > 0$ such that for every vector field $\hat F$ with $\|F(x) - \hat F(x)\| \le \varepsilon_0$ on $[1.1,1.9]^d$, every solution of $dx/dt = \hat F(x)$ on $[0,\infty)$ started in $X_0$ stays in $[1.1,1.9]^d$.
--
--   **Approximate simulation (Definition 3.6) by a projection.** Given an autobidding system, an injection $\iota : [d] \to [n]$ (a subset of the autobidders) and a solution $m$ of (3), the projected state is $x(t) = (m_{\iota(i)}(t))_i$ with velocity $(u_{\iota(i)}(m(t)))_i$; the projection **$\varepsilon$-simulates** the system with vector field $F$ along $m$ if $\|F(x(t)) - (u_{\iota(i)}(m(t)))_i\| \le \varepsilon$ for all $t \ge 0$.
--
--   **Formalization Note** Norms are sup norms on $\mathbb R^d$. The paper does not name the bounded orbits; $X_0$ is that set of initial states. $\hat F$ ranges over all vector fields, as printed.
-- source:
--   Anagnostides, Gemp, Piliouras and Spendlove, Chaos in Autobidding Auctions, arXiv:2602.09118v1, eq. (4) and Assumption 3.1 p. 9 (PDF 11); Definition 3.6 p. 12 (PDF 14); projection p. 13 (PDF 15)

import Mathlib
import Definitions.hex_1a.hex_3e.Def_ChaosAutobid_Dynamics

namespace ChaosAutobid

open scoped NNReal

/-- The normalized box `[1.1, 1.9]^d` (Assumption 3.1, p. 9, PDF 11). -/
def box (d : ℕ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ (fun _ => Set.Icc (1.1 : ℝ) 1.9)

/-- The vector field of the class (4) (p. 9, PDF 11): `F(x)_i = ⟨A_{i,:}, x⟩ + h_i(x_i)` for a real
`d × d` matrix `A` and functions `h_i` each depending only on its own coordinate. -/
def field4 {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (h : Fin d → ℝ → ℝ) (x : Fin d → ℝ) :
    Fin d → ℝ :=
  fun i => (∑ j, A i j * x j) + h i (x i)

/-- Assumption 3.1 (p. 9, PDF 11) in the paper's normalized coordinates, for the system (4) with
data `A, h`, derivative bound `L` and set `X₀` of initial states:

* each `h_i` is continuous on `[1.1, 1.9]` and differentiable almost everywhere there, with
  `|h_i'| ≤ L` almost everywhere (as printed);
* (robust boundedness) there is `ε₀ > 0` such that for every vector field `F̂` with
  `‖F(x) − F̂(x)‖ ≤ ε₀` for all `x ∈ [1.1, 1.9]^d`, every solution of `dx/dt = F̂(x)` on `[0, ∞)`
  started in `X₀` stays in `[1.1, 1.9]^d` for all `t ≥ 0` (`F̂ = F` gives bounded orbits of (4)).

**Formalization Note** The paper states boundedness in `[−B, B]^d` and normalizes "without any loss
of generality" to `[1.1, 1.9]^d` by rescaling and shifting; this is that normalized form. The paper
does not name the orbits it bounds; `X₀` is the set of initial states whose orbits are bounded. The
norm is the sup norm of `Fin d → ℝ`. `F̂` ranges over all vector fields, as printed. -/
def Assumption31 {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (h : Fin d → ℝ → ℝ) (L : ℝ≥0)
    (X₀ : Set (Fin d → ℝ)) : Prop :=
  (∀ i, ContinuousOn (h i) (Set.Icc (1.1 : ℝ) 1.9) ∧
    ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Icc (1.1 : ℝ) 1.9)),
      DifferentiableAt ℝ (h i) x ∧ |deriv (h i) x| ≤ (L : ℝ)) ∧
  ∃ ε₀ > (0 : ℝ), ∀ Fhat : (Fin d → ℝ) → (Fin d → ℝ),
    (∀ x ∈ box d, ‖field4 A h x - Fhat x‖ ≤ ε₀) →
    ∀ x : ℝ → Fin d → ℝ, x 0 ∈ X₀ → IsForwardSolution Fhat x → ∀ t, 0 ≤ t → x t ∈ box d

/-- Approximate simulation (Definition 3.6, p. 12, PDF 14) by a projection of the autobidding
dynamics (3), along one solution `m` of (3): with the projection `ι : [d] ↪ [n]` onto a subset of
the autobidders, the projected state is `x(t) = (m_{ι(i)}(t))_i` and its velocity under (3) is
`(u_{ι(i)}(m(t)))_i`; the projection `ε`-simulates the system with vector field `F` along `m` if
`‖F(x(t)) − (u_{ι(i)}(m(t)))_i‖ ≤ ε` for every `t ≥ 0`.

**Formalization Note** "Projection of the dynamics" is the restriction to a subset of the
coordinates (p. 13, PDF 15). The norm is the sup norm of `Fin d → ℝ`. -/
def EpsSimulates {d n : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ)) (S : System n) (ι : Fin d ↪ Fin n)
    (ε : ℝ) (m : ℝ → Fin n → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ‖F (fun i => m t (ι i)) - (fun i => S.utility (m t) (ι i))‖ ≤ ε

end ChaosAutobid


