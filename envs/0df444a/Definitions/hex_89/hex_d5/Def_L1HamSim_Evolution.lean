-- Prove2me | Definitions.hex_89.hex_d5.Def_L1HamSim_Evolution
-- name    : L1HamSim_Evolution
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:42:14.58856+00:00
-- url     : https://prove2.me/theorems/89d51ed4-aa86-543e-a597-62ad71b4a356
-- title:
--   Time-ordered evolution $E(b,a)=\exp_{\mathcal T}\bigl(-i\int_a^b H\bigr)$ via the integral equation (5), and its channel
-- statement:
--   Let $H:\mathbb R\to\mathrm{Mat}\,n$ and $a\le b$.
--
--   - `IsEvolSol H a b E`: $E$ is continuous on $[a,b]$ and satisfies the integral equation (5) started at $a$: $E(\tau)=I-i\int_a^\tau H(\sigma)E(\sigma)\,d\sigma$ for all $\tau\in[a,b]$.
--   - `evol H b a` $=E(b,a)=\exp_{\mathcal T}\bigl(-i\int_a^b d\tau\,H(\tau)\bigr)$ is the value at $b$ of a solution of `IsEvolSol H a b`.
--   - `evolChannel H b a` is the channel $\mathcal E(b,a)(\rho)=E(b,a)\rho E(b,a)^\dagger$ (Eq. (8)).
--
--   The paper writes $E(t,0)$ as the solution of the Schrödinger equation (3) and notes that it equivalently satisfies the integral equation (5). The integral form is used because it also covers Hamiltonians with finitely many discontinuities (Section 3) and Lebesgue-integrable Hamiltonians (Section 6), where no derivative exists at every point.
--
--   **Formalization Note.** For $a\le b$ and $H$ Bochner-integrable on $[a,b]$ the solution of (5) exists (Picard iteration, i.e. the Dyson series) and is unique among continuous functions (Grönwall's inequality with an integrable kernel), so `evol H b a` is the paper's $E(b,a)$. Every theorem of the mission that uses `evol H b a` assumes $a\le b$ and the integrability of $H$ on $[a,b]$ (or its continuity there). If no solution exists, the definition returns $0$; that case never occurs under these hypotheses.
-- source:
--   D. W. Berry, A. M. Childs, Y. Su, X. Wang, N. Wiebe, Time-dependent Hamiltonian simulation with L1-norm scaling, arXiv:1906.07115v2, Section 2.1, Eqs. (1), (3)-(8), pp. 5-6

import Mathlib
import Definitions.hex_56.hex_8c.Def_L1HamSim_Operators

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator

noncomputable section

/-!
# The time-ordered evolution `E(b, a) = expT(−i ∫_a^b dτ H(τ))`

Berry, Childs, Su, Wang, Wiebe, arXiv:1906.07115v2, Section 2.1, pp. 5-6, Eqs. (1), (3)-(8).

Mathlib has no time-ordered exponential. The paper characterizes `E(t, 0)` by the Schrödinger
equation (3) and, equivalently, by the integral equation (5),
`E(t, 0) = I − i ∫_0^t dτ H(τ) E(τ, 0)`. The integral form also covers Hamiltonians with finitely
many discontinuities (Section 3) and Lebesgue-integrable Hamiltonians (Section 6, p. 32), where a
derivative everywhere does not exist. So:

* `IsEvolSol H a b E`: `E` is continuous on `[a, b]` and `E(τ) = I − i ∫_a^τ dσ H(σ) E(σ)` for every
  `τ ∈ [a, b]` (Eq. (5) started at time `a`).
* `evol H b a = E(b, a)`: the value at `b` of a solution of `IsEvolSol H a b`. For `a ≤ b` and `H`
  Bochner-integrable on `[a, b]` the solution exists and is unique (Picard iteration / Dyson
  series; uniqueness by Grönwall's inequality), so `evol H b a` is the paper's `E(b, a)`. Every
  theorem of the mission that uses `evol H b a` assumes `a ≤ b` and the integrability of `H` on
  `[a, b]`. (If no solution exists, the value is `0`; this case never occurs under those
  hypotheses.)
* `evolChannel H b a ρ = E(b, a) ρ E(b, a)†` (Eq. (8)).
-/

namespace L1HamSim

open MeasureTheory

/-- `E` solves the integral equation (5) of `H` on `[a, b]`: it is continuous on `[a, b]` and
`E τ = I − i ∫_a^τ H(σ) E(σ) dσ` for all `τ ∈ [a, b]` (arXiv:1906.07115v2, Eq. (5), p. 5). -/
def IsEvolSol {n : ℕ} (H : ℝ → Mat n) (a b : ℝ) (E : ℝ → Mat n) : Prop :=
  ContinuousOn E (Set.Icc a b) ∧
    ∀ τ ∈ Set.Icc a b, E τ = 1 - Complex.I • ∫ σ in a..τ, H σ * E σ

open Classical in
/-- The time-ordered evolution `E(b, a) = expT(−i ∫_a^b dτ H(τ))` (Eqs. (1), (3)-(5), p. 5): the
value at time `b` of the solution of the integral equation (5) started at time `a`. For `a ≤ b`
and `H` integrable on `[a, b]` the solution exists and is unique. -/
def evol {n : ℕ} (H : ℝ → Mat n) (b a : ℝ) : Mat n :=
  if h : ∃ E : ℝ → Mat n, IsEvolSol H a b E then Classical.choose h b else 0

/-- The quantum channel `ℰ(b, a)(ρ) = E(b, a) ρ E(b, a)†` of the evolution (Eq. (8), p. 6). -/
def evolChannel {n : ℕ} (H : ℝ → Mat n) (b a : ℝ) (ρ : Mat n) : Mat n :=
  adMap (evol H b a) ρ

end L1HamSim


