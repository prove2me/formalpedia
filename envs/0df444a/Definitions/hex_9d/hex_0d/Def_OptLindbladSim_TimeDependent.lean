-- Prove2me | Definitions.hex_9d.hex_0d.Def_OptLindbladSim_TimeDependent
-- name    : OptLindbladSim_TimeDependent
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T10:41:20.166401+00:00
-- url     : https://prove2.me/theorems/9d0deb56-20a6-5c43-82ba-615788c8afe7
-- title:
--   Time-dependent Lindbladians: L_s (95), the propagator E(T,0) defined by its ODE, and the standing assumption (96)
-- statement:
--   For $H(s)$, $L_k(s)$, $s\in\mathbb R$: `genAt` is $\mathcal L_s$ of (95) as a matrix on matrix units. `IsPropagator H L T E` says $E(0)=\mathrm{Id}$, $E$ is continuous on $[0,T]$ and $\partial_tE(t)=\mathcal L_tE(t)$ on $[0,T]$ (one-sided at the endpoints); `propagator H L T` is the value at $T$ of a solution chosen by choice, i.e. $\mathcal E(T,0)=\mathcal T\exp\int_0^T\mathcal L_s\,ds$, and `propApply` applies it to an operator. `IsTDData H L α_H α_B L_L T` is (96): for $s,r\in[0,T]$, $H(s)$ Hermitian, $\|H(s)\|\le\alpha_H$, $\|B(s)\|\le\alpha_B$, $\|\mathcal L_s-\mathcal L_r\|_\diamond\le L_L|s-r|$.
--
--   **Formalization Note** Under (96), $s\mapsto\mathcal L_s$ is Lipschitz on $[0,T]$, so the linear ODE has exactly one solution and the chosen value is $\mathcal E(T,0)$; existence is a fact, never a hypothesis.
-- source:
--   Chen, Gao, Wang, Zhou, Query-Optimal and Gate-Efficient Lindbladian Simulation, arXiv:2609.18757v2, Section 8, (95)-(96), p. 32

import Definitions.hex_a8.hex_21.Def_OptLindbladSim_Model

/-!
Chen, Gao, Wang, Zhou, arXiv:2609.18757v2, Section 8, (95)-(96), p. 32: the time-dependent
Lindbladian `L_s`, the propagator `E(T, 0) = T exp(∫_0^T L_s ds)` and the standing assumption (96).

**Formalization Note** `E(t, 0)` is defined by its ODE `∂_t E(t, 0) = L_t E(t, 0)`, `E(0, 0) = Id`
on `[0, T]` (later times act to the left; one-sided derivatives at the endpoints), with the
superoperator written as a matrix on matrix units (the convention of the published `generator`
and `evolution`). Under (96), `s ↦ L_s` is Lipschitz on `[0, T]`, so this linear ODE has exactly
one solution and the value selected by choice is `E(T, 0)`; existence and uniqueness are facts,
never hypotheses. The diamond norm is the published one (any linear map, unhalved).
-/

set_option autoImplicit false
noncomputable section
open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace OptLindbladSim

open LindbladQueryOptimal.Simulation

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ}

/-- The generator `L_s` of (95), as a matrix on matrix units. -/
def genAt (H : ℝ → Op ι) (L : ℝ → Fin m → Op ι) (s : ℝ) : Op (ι × ι) :=
  generator (H s) (L s)

/-- `E(·, 0)` solves `∂_t E(t, 0) = L_t E(t, 0)`, `E(0, 0) = Id` on `[0, T]`. -/
def IsPropagator (H : ℝ → Op ι) (L : ℝ → Fin m → Op ι) (T : ℝ) (E : ℝ → Op (ι × ι)) : Prop :=
  E 0 = 1 ∧ ContinuousOn E (Set.Icc 0 T) ∧
    ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt E (genAt H L s * E s) (Set.Icc 0 T) s

/-- The propagator `E(T, 0) = T exp(∫_0^T L_s ds)` (p. 32), as a matrix on matrix units. -/
def propagator (H : ℝ → Op ι) (L : ℝ → Fin m → Op ι) (T : ℝ) : Op (ι × ι) :=
  Classical.epsilon (IsPropagator H L T) T

/-- `E(T, 0)` applied to an operator. -/
def propApply (H : ℝ → Op ι) (L : ℝ → Fin m → Op ι) (T : ℝ) (X : Op ι) : Op ι :=
  superApply (propagator H L T) X

/-- The standing assumption (96) on `[0, T]` (with `H(s)` Hermitian, p. 32):
`‖H(s)‖ ≤ α_H`, `‖B(s)‖ ≤ α_B`, `‖L_s − L_r‖_⋄ ≤ L_L |s − r|`. -/
def IsTDData (H : ℝ → Op ι) (L : ℝ → Fin m → Op ι) (αH αB LL T : ℝ) : Prop :=
  (∀ s ∈ Set.Icc 0 T, (H s).IsHermitian ∧ spectral (H s) ≤ αH ∧ spectral (stackB (L s)) ≤ αB) ∧
  ∀ r ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T,
    RandomDimReduction.Channel.diamond
        (fun X => lindApply (H s) (L s) X - lindApply (H r) (L r) X) ≤
      ENNReal.ofReal (LL * |s - r|)

end OptLindbladSim


