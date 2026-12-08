-- Prove2me | Definitions.hex_bc.hex_a6.Def_InteractionPictureSim_Dyson
-- name    : InteractionPictureSim_Dyson
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:12:09.826493+00:00
-- url     : https://prove2.me/theorems/bca6dc69-3eea-56c2-881b-f792884f0ff9
-- title:
--   Time-ordered exponential (propagator on $[0,t]$), Dyson terms $D_k$, $\max_s\|H(s)\|$ and $\langle\|\dot H\|\rangle$
-- statement:
--   Operators are $N\times N$ complex matrices (`Mat N`); every norm on them is the **spectral norm** (the operator norm induced by the Euclidean norm on $\mathbb C^N$, Mathlib's `Matrix.Norms.L2Operator`). Let $H:\mathbb R\to\mathbb C^{N\times N}$ and $t\in\mathbb R$.
--
--   * **Time-ordered exponential.** $U$ is the propagator $U(s)=\mathcal T e^{-i\int_0^s H(r)\,dr}$ on $[0,t]$ (`IsPropagatorOn H t U`) if $U(0)=I$ and $U'(s)=-iH(s)U(s)$ for every $s\in[0,t]$, the derivative taken within $[0,t]$ (Eqs. (5)–(7): the evolution operator of $i\partial_s\psi=H(s)\psi$). For $H$ continuous on $[0,t]$ such a $U$ exists and is unique on $[0,t]$.
--   * **Dyson terms.** $D_0(\tau)=I$ and $D_{k+1}(\tau)=\int_0^\tau H(s)D_k(s)\,ds$, so $D_k(t)=\int_{0\le t_1\le\cdots\le t_k\le t}H(t_k)\cdots H(t_1)\,dt_1\cdots dt_k=\frac1{k!}\int_{[0,t]^k}\mathcal T[H(t_k)\cdots H(t_1)]\,d^kt$ (Eq. (7); later times to the left).
--   * $\max_s\|H(s)\|$ = `maxNorm H t` $=\sup\{\|H(s)\|: s\in[0,t]\}$.
--   * $\langle\|\dot H\|\rangle$ = `avgRate H t` $=\frac1t\int_0^t\|\tfrac{dH}{ds}(s)\|\,ds$, the derivative taken within $[0,t]$.
--
--   **Formalization Note** `maxNorm` is a real `sSup`; it is the maximum whenever $t\ge0$ and $H$ is continuous on $[0,t]$, which every theorem assumes. `avgRate` is a Bochner integral; the theorems that use it assume $\|\dot H\|$ interval-integrable on $[0,t]$, so the integral is the true one.
-- source:
--   Low, Wiebe, Hamiltonian Simulation in the Interaction Picture, arXiv:1805.00675v2, p. 3 (Eqs. (5)–(7), spectral norm), p. 6 (Lemma 5: ⟨‖Ḣ‖⟩), p. 17 ((A1))

import Mathlib

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace InteractionPictureSim

/-!
# Time-ordered exponential, Dyson terms, `max_s ‖H(s)‖` and `⟨‖Ḣ‖⟩`

Low and Wiebe, *Hamiltonian Simulation in the Interaction Picture*, arXiv:1805.00675v2:
p. 3, Eqs. (5)–(7) (the time-ordered evolution operator and the Dyson terms `D_k`; errors in the
spectral norm), p. 6 (Lemma 5: `⟨‖Ḣ‖⟩` and `max_s ‖H(s)‖`), p. 17 ((A1)).

Operators are `N × N` complex matrices `Mat N`. Every norm on them in this mission is the
**spectral norm** (the operator norm induced by the Euclidean norm on `ℂ^N`), Mathlib's
`Matrix.Norms.L2Operator` instances, which every module of the mission opens. Time ordering puts
later times to the left.
-/

/-- `N × N` complex matrices (with the spectral norm, `open scoped Matrix.Norms.L2Operator`). -/
abbrev Mat (N : ℕ) := Matrix (Fin N) (Fin N) ℂ

variable {N : ℕ}

/-- `U` is the time-ordered exponential `U(s) = T e^{−i∫_0^s H(r) dr}` on `[0, t]` (Eqs. (5)–(7)):
the propagator of `i ∂_s ψ(s) = H(s) ψ(s)`, i.e. `U 0 = 1` and `U'(s) = −i H(s) U(s)` for every
`s ∈ [0, t]` (derivative within `[0, t]`, one-sided at the endpoints). For `H` continuous on
`[0, t]` such a `U` exists and is unique on `[0, t]`. -/
def IsPropagatorOn (H : ℝ → Mat N) (t : ℝ) (U : ℝ → Mat N) : Prop :=
  U 0 = 1 ∧
    ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivWithinAt U (-(Complex.I • (H s * U s))) (Set.Icc 0 t) s

/-- The Dyson term `D_k(τ) = ∫_{0 ≤ t_1 ≤ ⋯ ≤ t_k ≤ τ} H(t_k) ⋯ H(t_1) dt_1 ⋯ dt_k`
(Eq. (7): `(1/k!) ∫_0^τ ⋯ ∫_0^τ T[H(t_k) ⋯ H(t_1)] d^k t`), as iterated ordered integrals:
`D_0(τ) = 1` and `D_{k+1}(τ) = ∫_0^τ H(s) D_k(s) ds` (the latest time on the left). The paper's
`D_k` is `dysonTerm H k t`. -/
def dysonTerm (H : ℝ → Mat N) : ℕ → ℝ → Mat N
  | 0, _ => 1
  | k + 1, τ => ∫ s in (0 : ℝ)..τ, H s * dysonTerm H k s

/-- `max_{s ∈ [0, t]} ‖H(s)‖` (spectral norm), written as the supremum of `‖H(s)‖` over
`s ∈ [0, t]`. For `t ≥ 0` and `H` continuous on `[0, t]` (e.g. differentiable there) the set is
nonempty and bounded and the supremum is attained, so it is the maximum. -/
def maxNorm (H : ℝ → Mat N) (t : ℝ) : ℝ :=
  sSup ((fun s => ‖H s‖) '' Set.Icc (0 : ℝ) t)

/-- `⟨‖Ḣ‖⟩ = (1/t) ∫_0^t ‖dH(s)/ds‖ ds` (Lemma 5, p. 6; Lemma 12, p. 18), with `dH/ds` the
derivative within `[0, t]` (one-sided at the endpoints) and the spectral norm. The theorems
that use it assume `‖Ḣ‖` interval-integrable on `[0, t]`. -/
def avgRate (H : ℝ → Mat N) (t : ℝ) : ℝ :=
  (1 / t) * ∫ s in (0 : ℝ)..t, ‖derivWithin H (Set.Icc 0 t) s‖

end InteractionPictureSim


