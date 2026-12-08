-- Prove2me | Definitions.hex_22.hex_4b.Def_HamSimOptLB_GateInstances
-- name    : HamSimOptLB_GateInstances
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:41:42.726181+00:00
-- url     : https://prove2.me/theorems/224be1e0-4cd8-5431-b9b3-8619af274791
-- title:
--   Hard instances for the gate lower bound: $H_{2q}(\vec a)=\sum_ja_j|11\rangle\langle11|_j$ and its time-dependent copies (Definitions B.1, B.3)
-- statement:
--   **Definition B.1.** On $2L$ qubits grouped into pairs $(A_1,B_1),\dots,(A_L,B_L)$ (Lean labels $(j,0)$ and $(j,1)$), $|11\rangle\langle11|_j$ is the projector onto $|1\rangle_{A_j}|1\rangle_{B_j}$ and
--   $$H_{2q}(\vec a)=\sum_{j=1}^La_j|11\rangle\langle11|_j.\tag{B1}$$
--   $U_{2q}(\vec a)=e^{-iH_{2q}(\vec a)}$ is its unit-time evolution.
--
--   **Definition B.3.** For a positive integer $t$, on $2Lt$ qubits in $t$ blocks of $L$ pairs $(A^{(b)}_j,B^{(b)}_j)$, $H^{(b)}_{2q}(\vec a)=\sum_ja_j|11\rangle\langle11|^{(b)}_j$ is the copy on block $b$, and $H_{2q}(\vec a,\tau)=H^{(\lceil\tau\rceil)}_{2q}(\vec a)$ for $\tau\in(0,t]$ (B3). Its ideal evolution over $(0,t]$ is the ordered product $e^{-iH^{(t)}_{2q}}\cdots e^{-iH^{(1)}_{2q}}$ (Eq. (B8)).
-- source:
--   A. Zlokapa, R. R. Allen, A. W. Harrow, Optimal Lower Bounds for Hamiltonian Simulation, arXiv:2607.19852v1, Definition B.1, p. 8; Definition B.3, p. 9

import Mathlib
import Definitions.hex_42.hex_14.Def_HamSimOptLB_TimeEvolution

/-!
# Hard instances for the gate lower bound (Definitions B.1 and B.3)

Zlokapa, Allen, Harrow, *Optimal Lower Bounds for Hamiltonian Simulation*, arXiv:2607.19852v1,
Definition B.1 (p. 8) and Definition B.3 (p. 9).

* Pairs of qubits `(A_j, B_j)` are the qubits `(j, 0)` and `(j, 1)` of the label type `J × Fin 2`.
* `proj11 j = |11⟩⟨11|_j ⊗ I` and `H2q a = ∑_j a_j |11⟩⟨11|_j` (Eq. (B1)) on the `2L` qubits
  `Fin L × Fin 2`; `U2q a = e^{−i H2q a}` is its unit-time evolution.
* Definition B.3 (positive integer `t`): `2Lt` qubits labelled `(Fin t × Fin L) × Fin 2` in `t`
  blocks; on `τ ∈ (b−1, b]` the Hamiltonian is the copy `H2qBlock a b = ∑_j a_j |11⟩⟨11|_{(b,j)}` of
  `H2q a` on block `b` (0-based `b` for the paper's block `⌈τ⌉`), and the ideal evolution over
  `(0, t]` is `U2qTD t a = e^{−iH^{(t)}} ⋯ e^{−iH^{(1)}}` (Eq. (B8)).
-/

namespace HamSimOptLB

open Matrix

variable {J : Type} [Fintype J] [DecidableEq J]

/-- The projector `|11⟩⟨11|_j` onto `|1⟩_{A_j} ⊗ |1⟩_{B_j}` (identity on the other qubits). -/
def proj11 (j : J) : Op (J × Fin 2) :=
  Matrix.diagonal fun x => if x (j, 0) = 1 ∧ x (j, 1) = 1 then 1 else 0

/-- `H_2q(a) = ∑_j a_j |11⟩⟨11|_j` (Eq. (B1)). -/
def H2q (a : J → ℝ) : Op (J × Fin 2) := ∑ j, ((a j : ℝ) : ℂ) • proj11 j

/-- Unit-time evolution `U_H = e^{−i H_2q(a)}` under the Hamiltonian of Definition B.1. -/
noncomputable def U2q {L : ℕ} (a : Fin L → ℝ) : Op (Fin L × Fin 2) := evolve 1 (H2q a)

/-- The copy `H^{(b)}_2q(a) = ∑_j a_j |11⟩⟨11|_{(b,j)}` of `H_2q(a)` on block `b` (Definition B.3). -/
def H2qBlock {t L : ℕ} (a : Fin L → ℝ) (b : Fin t) : Op ((Fin t × Fin L) × Fin 2) :=
  ∑ j, ((a j : ℝ) : ℂ) • proj11 (b, j)

/-- The ideal evolution over `(0, t]` of the time-dependent Hamiltonian of Definition B.3,
`H_2q(a, τ) = H^{(⌈τ⌉)}_2q(a)`: the ordered product `e^{−iH^{(t)}} ⋯ e^{−iH^{(1)}}` (Eq. (B8)). -/
noncomputable def U2qTD (t : ℕ) {L : ℕ} (a : Fin L → ℝ) : Op ((Fin t × Fin L) × Fin 2) :=
  (List.ofFn fun b : Fin t => evolve 1 (H2qBlock a b)).reverse.prod

end HamSimOptLB


