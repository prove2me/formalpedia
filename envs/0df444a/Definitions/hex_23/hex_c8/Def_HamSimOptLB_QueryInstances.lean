-- Prove2me | Definitions.hex_23.hex_c8.Def_HamSimOptLB_QueryInstances
-- name    : HamSimOptLB_QueryInstances
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:41:49.50876+00:00
-- url     : https://prove2.me/theorems/23c8a269-6f14-5f23-99cf-eb32a246e5a6
-- title:
--   Hard instances and sign oracles for the query lower bound: $H_{1q}(\vec a,s)=\sum_js_ja_j|1\rangle\langle1|_j$ (Definitions B.2, B.4, B.5)
-- statement:
--   Signs $s\in\{\pm1\}^L$ are maps into the units $\{\pm1\}$ of $\mathbb Z$.
--
--   **Definition B.2.** On $L$ qubits, $|1\rangle\langle1|_j$ is the projector onto $|1\rangle$ of qubit $j$ and
--   $$H_{1q}(\vec a,s)=\sum_{j=1}^Ls_ja_j|1\rangle\langle1|_j;\tag{B2}$$
--   $U_s=e^{-iH_{1q}(\vec a,s)}$ is its unit-time evolution. Its oracle is the **sign oracle** $O_s(j)=s_j$ (Definition B.5).
--
--   **Definition B.4.** For a positive integer $t$, on $Lt$ qubits in $t$ blocks and signs $s=(s^{(1)},\dots,s^{(t)})$, $H_{1q}(\vec a,s,\tau)=H^{(\lceil\tau\rceil)}_{1q}(\vec a,s^{(\lceil\tau\rceil)})$, where $H^{(b)}_{1q}(\vec a,s^{(b)})=\sum_js^{(b)}_ja_j|1\rangle\langle1|^{(b)}_j$ acts on block $b$ (B4). Its ideal evolution over $(0,t]$ is the ordered product $e^{-iH^{(t)}_{1q}}\cdots e^{-iH^{(1)}_{1q}}$, and its oracle is the **block-indexed sign oracle** $O_s(b,j)=s^{(b)}_j$ (Definition B.5).
-- source:
--   A. Zlokapa, R. R. Allen, A. W. Harrow, Optimal Lower Bounds for Hamiltonian Simulation, arXiv:2607.19852v1, Definition B.2, p. 8; Definitions B.4-B.5, p. 9

import Mathlib
import Definitions.hex_42.hex_14.Def_HamSimOptLB_TimeEvolution

/-!
# Hard instances and sign oracles for the query lower bound (Definitions B.2, B.4, B.5)

Zlokapa, Allen, Harrow, *Optimal Lower Bounds for Hamiltonian Simulation*, arXiv:2607.19852v1,
Definition B.2 (p. 8), Definition B.4 and Definition B.5 (p. 9).

* Signs `s ∈ {±1}^L` are maps `Fin L → ℤˣ`.
* `proj1 j = |1⟩⟨1|_j ⊗ I` and `H1q a s = ∑_j s_j a_j |1⟩⟨1|_j` (Eq. (B2)) on `L` qubits;
  `U1q a s = e^{−i H1q a s}` is its unit-time evolution. The oracle of this instance is the sign
  oracle `O_s(j) = s_j` (Definition B.5).
* Definition B.4 (positive integer `t`): `Lt` qubits labelled `Fin t × Fin L` in `t` blocks and
  signs `s = (s^{(1)}, …, s^{(t)})`; on `τ ∈ (b−1, b]` the Hamiltonian is
  `H1qBlock a s b = ∑_j s^{(b)}_j a_j |1⟩⟨1|_{(b,j)}`; the ideal evolution is the ordered product
  `U1qTD t a s = e^{−iH^{(t)}} ⋯ e^{−iH^{(1)}}`, and the oracle is the block-indexed sign oracle
  `O_s(b, j) = s^{(b)}_j`.
-/

namespace HamSimOptLB

open Matrix

variable {J : Type} [Fintype J] [DecidableEq J]

/-- The projector `|1⟩⟨1|_j` onto `|1⟩` of qubit `j` (identity on the other qubits). -/
def proj1 (j : J) : Op J := Matrix.diagonal fun x => if x j = 1 then 1 else 0

/-- `H_1q(a, s) = ∑_j s_j a_j |1⟩⟨1|_j` (Eq. (B2)). -/
def H1q {L : ℕ} (a : Fin L → ℝ) (s : Fin L → ℤˣ) : Op (Fin L) :=
  ∑ j, ((((s j : ℤ) : ℝ) * a j : ℝ) : ℂ) • proj1 j

/-- Unit-time evolution `U_s = e^{−i H_1q(a, s)}` (Definition B.2). -/
noncomputable def U1q {L : ℕ} (a : Fin L → ℝ) (s : Fin L → ℤˣ) : Op (Fin L) :=
  evolve 1 (H1q a s)

/-- The sign oracle `O_s(j) = s_j` (Definition B.5). -/
def signOracle {L : ℕ} (s : Fin L → ℤˣ) : Fin L → ℤˣ := s

/-- The copy `H^{(b)}_1q(a, s^{(b)}) = ∑_j s^{(b)}_j a_j |1⟩⟨1|_{(b,j)}` on block `b`
(Definition B.4). -/
def H1qBlock {t L : ℕ} (a : Fin L → ℝ) (s : Fin t → Fin L → ℤˣ) (b : Fin t) :
    Op (Fin t × Fin L) :=
  ∑ j, ((((s b j : ℤ) : ℝ) * a j : ℝ) : ℂ) • proj1 (b, j)

/-- The ideal evolution over `(0, t]` of the time-dependent Hamiltonian of Definition B.4: the
ordered product `e^{−iH^{(t)}} ⋯ e^{−iH^{(1)}}`. -/
noncomputable def U1qTD (t : ℕ) {L : ℕ} (a : Fin L → ℝ) (s : Fin t → Fin L → ℤˣ) :
    Op (Fin t × Fin L) :=
  (List.ofFn fun b : Fin t => evolve 1 (H1qBlock a s b)).reverse.prod

/-- The block-indexed sign oracle `O_s(b, j) = s^{(b)}_j` (Definition B.5). -/
def blockSignOracle {t L : ℕ} (s : Fin t → Fin L → ℤˣ) : Fin t × Fin L → ℤˣ :=
  fun q => s q.1 q.2

end HamSimOptLB


