-- Prove2me | Definitions.hex_71.hex_61.Def_HamSimOptLB_Basic
-- name    : HamSimOptLB_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:39:53.086707+00:00
-- url     : https://prove2.me/theorems/71613299-028f-540b-9629-511c42bc69bc
-- title:
--   Qubit registers, density matrices, local operators, the tail mass $\lambda_K$ and the cost $\min_{0\le K\le L}(Kt+t^2\lambda_K^2/\epsilon)$
-- statement:
--   A register of qubits labelled by a finite set $X$ has computational basis $\{0,1\}^X$; operators on it are complex matrices indexed by basis strings.
--
--   * A **density matrix** is a positive semidefinite matrix of trace $1$; the unitary channel of $U$ is $\mathcal U(\rho)=U\rho U^\dagger$.
--   * For a set $S$ of qubits and an operator $u$ on them, $u\otimes I_{X\setminus S}$ is $u$ extended by the identity; an operator is **$k$-local** if it has this form with $|S|\le k$.
--   * Coefficients are indexed from $0$ in Lean: the paper's $a_j$ ($j=1,\dots,L$) is the $(j-1)$-th entry. The **tail mass** (Eq. (9)) is $\lambda_K=\sum_{j>K}a_j$ for $0\le K\le L$ ($\lambda_0=\sum_j a_j$, $\lambda_L=0$).
--   * The **split cost** is $\min_{0\le K\le L}\big(Kt+t^2\lambda_K^2/\epsilon\big)$, a minimum over the finite nonempty set $\{0,1,\dots,L\}$ (Eqs. (8), (11), (15), (B6)); at $t=1$ it is $\min_K(K+\lambda_K^2/\epsilon)$ of (B5).
--   * $K^*\in\operatorname{argmin}_{0\le K\le L}(K+\lambda_K^2/\epsilon)$ means $K^*\le L$ and $K^*+\lambda_{K^*}^2/\epsilon\le K+\lambda_K^2/\epsilon$ for every $0\le K\le L$.
--   * The coefficient vector of Eq. (1): $a_1\ge a_2\ge\dots\ge a_L>0$ and $\sum_j a_j=1$. The coefficient range of Definitions B.1–B.4: $\pi/2\ge a_1\ge\dots\ge a_L>0$ (not normalised).
-- source:
--   A. Zlokapa, R. R. Allen, A. W. Harrow, Optimal Lower Bounds for Hamiltonian Simulation, arXiv:2607.19852v1, Eqs. (1), (9), (11), p. 1-3; Definitions B.1-B.2, p. 8; Lemma 5, p. 10

import Mathlib

/-!
# Qubit registers, density matrices, local operators, the tail mass and the split cost

Zlokapa, Allen, Harrow, *Optimal Lower Bounds for Hamiltonian Simulation*, arXiv:2607.19852v1:
the coefficient vector of Eqs. (1)-(2) (p. 1), the tail mass `λ_K` of Eq. (9) and the cost
`min_{0≤K≤L}(Kt + t²λ_K²/ϵ)` of Eqs. (8), (11) (pp. 2-3), the coefficient range
`π/2 ≥ a_1 ≥ ⋯ ≥ a_L > 0` of Definitions B.1-B.4 (pp. 8-9) and the minimisers
`K* ∈ argmin_{0≤K≤L}(K + λ_K²/ϵ)` of Lemmas 5-9 (pp. 10-19).

* A register of qubits labelled by a finite type `X` has computational basis `X → Fin 2`;
  operators on it are complex matrices indexed by basis states.
* A density matrix is positive semidefinite with trace one; `conjBy U ρ = UρU†` is the unitary
  channel `U(ρ)` of the ideal evolution.
* `embedOp S u = u ⊗ I` is an operator on the qubits of `S` extended by the identity, and an operator
  is `k`-local if it has this form with `|S| ≤ k`.
* Coefficients are indexed from `0`: the paper's `a_j` (`j = 1, …, L`) is `a ⟨j - 1, _⟩`, so
  `λ_K = ∑_{j > K} a_j = ∑_{i : Fin L, K ≤ i} a i` (`λ_0 = ∑ a`, `λ_L = 0`).
-/

namespace HamSimOptLB

open Matrix
open scoped ComplexOrder

/-- Computational-basis states of a register of qubits labelled by `X`. -/
abbrev Qubits (X : Type) := X → Fin 2

/-- Operators on the register `X`: complex matrices indexed by computational-basis states. -/
abbrev Op (X : Type) := Matrix (Qubits X) (Qubits X) ℂ

variable {X : Type} [Fintype X] [DecidableEq X]

/-- A density matrix: positive semidefinite with trace one. -/
def IsDensity (ρ : Op X) : Prop := ρ.PosSemidef ∧ ρ.trace = 1

/-- The unitary channel `U(ρ) = U ρ U†`. -/
def conjBy (U ρ : Op X) : Op X := U * ρ * Uᴴ

/-- The operator `u ⊗ I_{X∖S}`: the operator `u` on the qubits of `S`, extended by the identity on
the other qubits. Entry `(x, y)` is `u(x|_S, y|_S)` when `x` and `y` agree outside `S`, else `0`. -/
def embedOp (S : Finset X) (u : Matrix (S → Fin 2) (S → Fin 2) ℂ) : Op X :=
  Matrix.of fun x y =>
    if ∀ q, q ∉ S → x q = y q then u (fun q : S => x q) (fun q : S => y q) else 0

/-- An operator is `k`-local if it acts nontrivially on at most `k` qubits: it is `u ⊗ I` for an
operator `u` on a set `S` of at most `k` qubits. -/
def IsLocal (k : ℕ) (M : Op X) : Prop :=
  ∃ S : Finset X, S.card ≤ k ∧ ∃ u : Matrix (S → Fin 2) (S → Fin 2) ℂ, M = embedOp S u

/-- The tail mass `λ_K = ∑_{j > K} a_j` of Eq. (9) (1-based `j`), i.e. the sum of `a i` over the
0-based indices `i ≥ K`. -/
def tailMass {L : ℕ} (a : Fin L → ℝ) (K : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin L => K ≤ i.val), a i

/-- The cost `min_{0≤K≤L} (K t + t² λ_K² / ϵ)` of Eqs. (8), (11), (15) and (B6): a minimum over the
finite nonempty set `{0, 1, …, L}`. At `t = 1` it is the unit-time cost `min_K (K + λ_K²/ϵ)`
of (B5). -/
noncomputable def splitCost {L : ℕ} (a : Fin L → ℝ) (t ϵ : ℝ) : ℝ :=
  (Finset.range (L + 1)).inf' ⟨0, by simp⟩
    (fun K => (K : ℝ) * t + t ^ 2 * tailMass a K ^ 2 / ϵ)

/-- `K ∈ argmin_{0≤K'≤L} (K' + λ_{K'}²/ϵ)` (Lemmas 5-9): `K ≤ L` and `K` attains the minimum. -/
def IsSplitArgmin {L : ℕ} (a : Fin L → ℝ) (ϵ : ℝ) (K : ℕ) : Prop :=
  K ≤ L ∧ ∀ K' : ℕ, K' ≤ L →
    (K : ℝ) + tailMass a K ^ 2 / ϵ ≤ (K' : ℝ) + tailMass a K' ^ 2 / ϵ

/-- The coefficient vector of Eq. (1): `a_1 ≥ a_2 ≥ ⋯ ≥ a_L > 0` and `∑_j a_j = 1`. -/
def IsCoeffVec {L : ℕ} (a : Fin L → ℝ) : Prop :=
  Antitone a ∧ (∀ i, 0 < a i) ∧ ∑ i, a i = 1

/-- The coefficient range of Definitions B.1-B.4: `π/2 ≥ a_1 ≥ a_2 ≥ ⋯ ≥ a_L > 0` (not
normalised). -/
def IsHardCoeff {L : ℕ} (a : Fin L → ℝ) : Prop :=
  Antitone a ∧ (∀ i, 0 < a i) ∧ ∀ i, a i ≤ Real.pi / 2

end HamSimOptLB


