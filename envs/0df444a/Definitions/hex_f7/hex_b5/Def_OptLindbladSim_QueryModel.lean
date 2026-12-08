-- Prove2me | Definitions.hex_f7.hex_b5.Def_OptLindbladSim_QueryModel
-- name    : OptLindbladSim_QueryModel
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T10:44:27.333695+00:00
-- url     : https://prove2.me/theorems/f7b55d9e-a30c-52f3-a618-c30a5cd20332
-- title:
--   Qubit oracles (4)-(5), time-indexed oracles (97)-(98), query count, and the complexity expressions of (7), (8), (104)
-- statement:
--   System on $s$ qubits; $U_H$ acts on $a_H+s$ qubits (ancilla first), $U_B$ on $a_B+e+s$ qubits with the label register of $e=\lceil\log_2(m+1)\rceil$ qubits storing labels in binary. `IsQubitHermEnc` and `IsQubitJumpEnc` are (4) and (5) in this layout ($P_L$ keeps the labels $1,\dots,m$). `oracles UH UB` is the oracle family of a published `OracleCircuit`; `queryCount` counts all calls of $U_H$ and $U_B$ (forward, inverse, controlled). $Q(\tau,\varepsilon)$ = `Qbound τ ε` $=\tau+\log(1/\varepsilon)/\log(e+\log(1/\varepsilon)/\tau)$ for $\tau\ne0$ and $0$ at $\tau=0$; `ellEps x ε` $=\log(e(1+x)/\varepsilon)$; `gateExpr τ ε a m ℓ` $=Q(\tau,\varepsilon)(a+\ell[\log(m+1)+\ell])$. Time-dependent model: a $k$-qubit time register in front; `timeOracle U` $=\sum_j|j\rangle\langle j|_T\otimes U_j$ (97); `IsTimeIndexedOracle J T …` says every block is a Hermitian unitary (resp. unitary) and the block at index $j<J$ satisfies (98) for $H(t_j)$, $B(t_j)$, $t_j=jT/J$.
--
--   **Formalization Note** One call to $\Omega$, $\Omega^\dagger$ or a controlled version is three calls to $U_H$, $U_B$, $U_B^\dagger$ (or controlled versions), so the two counts agree up to a factor 3 (p. 4). Blocks at unused time indices $j\ge J$ (when $J<2^k$) are arbitrary: the algorithm cannot rely on them. $Q(0,\varepsilon)=0$ is the limit of $Q(\tau,\varepsilon)$ as $\tau\to0^+$; the identity channel needs no queries (pp. 31-32).
-- source:
--   Chen, Gao, Wang, Zhou, Query-Optimal and Gate-Efficient Lindbladian Simulation, arXiv:2609.18757v2, Section 1.1, (4)-(8), p. 4; Section 8, (97)-(98), p. 32; Section 9, (104), p. 35

import Definitions.hex_fe.hex_83.Def_LindbladQueryOptimal_Simulation_Circuits
import Definitions.hex_9d.hex_0d.Def_OptLindbladSim_TimeDependent

/-!
Chen, Gao, Wang, Zhou, arXiv:2609.18757v2, Section 1.1, (4)-(8), p. 4, and Section 8, (97)-(98),
p. 32: the qubit form of the oracles, the query algorithms of Theorems 1.2, 8.1, 9.1, their query
count, and the complexity expressions.

**Formalization Note** A query algorithm is a published `OracleCircuit` on `s` system wires and
work wires that start in `|0⟩` and are traced out at the end (`circuitChannel`): its ordinary gates
are arbitrary one- and two-qubit unitaries (`elementaryCount` counts them), and it calls two
oracles, `U_H` (index `0`, on `a_H + s` qubits: ancilla `A_H` first, then the system) and `U_B`
(index `1`, on `a_B + e + s` qubits: `A_B`, the label register `E`, the system), each forward or
inverse, optionally controlled. The label register has `e = ⌈log₂(m+1)⌉` qubits and stores label `k`
in binary; `P_L` projects onto the labels `1, …, m`. A call to `Ω`, `Ω†` or a controlled version is
three such calls, and conversely, so the counts differ by a constant factor (p. 4). In the
time-dependent model the oracles carry a `k`-qubit time register in front and are block diagonal in
it (97); the block at time index `j < J` satisfies (98) at `t_j = jT/J`; the blocks at the unused
basis states `j ≥ J` (when `J < 2^k`) are arbitrary Hermitian unitaries, resp. unitaries. The
complexity expression `τ + log(1/ε)/log(e + log(1/ε)/τ)` is read as `0` at `τ = 0` (its limit;
the identity channel needs no query, p. 31).
-/

set_option autoImplicit false
noncomputable section
open scoped Matrix ComplexConjugate

namespace OptLindbladSim

open LindbladQueryOptimal.Simulation

/-- `e = ⌈log₂(m+1)⌉` qubits for the Kraus-label register. -/
def labQubits (m : ℕ) : ℕ := Nat.clog 2 (m + 1)

/-- The binary encoding of the label `k` on `e` qubits. -/
def labBits (e k : ℕ) : Bits e := fun i => k.testBit i.val

/-- The all-zero basis state. -/
def zeros (n : ℕ) : Bits n := fun _ => false

/-- (4) on qubits: `U_H = U_H†`, `U_H² = I`, `(⟨0|_{A_H} ⊗ I_S)U_H(|0⟩_{A_H} ⊗ I_S) = H/α_H`. -/
def IsQubitHermEnc (s aH : ℕ) (αH : ℝ) (UH : Op (Bits (aH + s))) (H : Op (Bits s)) : Prop :=
  UH.IsHermitian ∧ UH * UH = 1 ∧
    ∀ x y : Bits s, UH (joinBits (zeros aH) x) (joinBits (zeros aH) y) = H x y / αH

/-- (5) on qubits: `U_B` unitary and `(⟨0|_{A_B} ⊗ P_L)U_B(|0⟩_{A_B}|0⟩_E ⊗ I_S) = B/α_B`,
`B = Σ_k |k⟩_E ⊗ L_k` (the jump operator `L_k` is `L (k-1)`). -/
def IsQubitJumpEnc (s aB m : ℕ) (αB : ℝ) (UB : Op (Bits (aB + labQubits m + s)))
    (L : Fin m → Op (Bits s)) : Prop :=
  unitary UB ∧ ∀ (k : Fin m) (x y : Bits s),
    UB (joinBits (joinBits (zeros aB) (labBits (labQubits m) (k.val + 1))) x)
      (joinBits (joinBits (zeros aB) (labBits (labQubits m) 0)) y) = L k x y / αB

/-- Oracle widths: `U_H` on `a_H + s` qubits, `U_B` on `a_B + e + s` qubits. -/
def oWidth (s aH aB m : ℕ) : Fin 2 → ℕ := ![aH + s, aB + labQubits m + s]

/-- The oracle family `(U_H, U_B)` of a query algorithm. -/
def oracles {s aH aB m : ℕ} (UH : Op (Bits (aH + s))) (UB : Op (Bits (aB + labQubits m + s))) :
    ∀ j : Fin 2, Op (Bits (oWidth s aH aB m j)) :=
  fun j => match j with
  | 0 => UH
  | 1 => UB

/-- The number of queries: all calls to `U_H` and `U_B` (forward, inverse, controlled). -/
def queryCount {n : ℕ} {w : Fin 2 → ℕ} (c : OracleCircuit n 2 w) : ℕ :=
  oracleCount c.gates 0 + oracleCount c.gates 1

/-- `τ + log(1/ε)/log(e + log(1/ε)/τ)` of (7), with the value `0` at `τ = 0`. -/
def Qbound (τ ε : ℝ) : ℝ :=
  if τ = 0 then 0 else τ + Real.log (1 / ε) / Real.log (Real.exp 1 + Real.log (1 / ε) / τ)

/-- `ℓ = log(e(1 + x)/ε)`; Theorem 1.2 uses `x = τ`, Theorem 9.1 `x = τ + L_L T²`. -/
def ellEps (x ε : ℝ) : ℝ := Real.log (Real.exp 1 * (1 + x) / ε)

/-- The gate expression (8), (104): `Q(τ, ε)(a + ℓ[log(m+1) + ℓ])`. -/
def gateExpr (τ ε : ℝ) (a m : ℕ) (ℓ : ℝ) : ℝ :=
  Qbound τ ε * ((a : ℝ) + ℓ * (Real.log ((m : ℝ) + 1) + ℓ))

/-- The first `k` qubits (the time register). -/
def hiBits {k w : ℕ} (x : Bits (k + w)) : Bits k := fun i => x ⟨i.val, by omega⟩

/-- The last `w` qubits. -/
def loBits {k w : ℕ} (x : Bits (k + w)) : Bits w := fun i => x ⟨k + i.val, by omega⟩

/-- The integer stored in binary in a register. -/
def binVal {k : ℕ} (x : Bits k) : ℕ := ∑ i : Fin k, if x i then 2 ^ i.val else 0

/-- The time-indexed oracle `Σ_j |j⟩⟨j|_T ⊗ U_j` (97), time register first. -/
def timeOracle {k w : ℕ} (U : Bits k → Op (Bits w)) : Op (Bits (k + w)) :=
  fun x y => if hiBits x = hiBits y then U (hiBits x) (loBits x) (loBits y) else 0

/-- Oracle widths in the time-dependent model. -/
def oWidthT (k s aH aB m : ℕ) : Fin 2 → ℕ := ![k + (aH + s), k + (aB + labQubits m + s)]

/-- The oracle family `(U_H^{(J)}, U_B^{(J)})` of (97). -/
def tdOracles {k s aH aB m : ℕ} (UH : Bits k → Op (Bits (aH + s)))
    (UB : Bits k → Op (Bits (aB + labQubits m + s))) :
    ∀ j : Fin 2, Op (Bits (oWidthT k s aH aB m j)) :=
  fun j => match j with
  | 0 => timeOracle UH
  | 1 => timeOracle UB

/-- (97)-(98) for the grid `t_j = jT/J`: every block of `U_H^{(J)}` is a Hermitian unitary and
every block of `U_B^{(J)}` a unitary, and the block at `j < J` encodes `H(t_j)`, `B(t_j)`. -/
def IsTimeIndexedOracle {k s aH aB m : ℕ} (J : ℕ) (T αH αB : ℝ) (H : ℝ → Op (Bits s))
    (L : ℝ → Fin m → Op (Bits s)) (UH : Bits k → Op (Bits (aH + s)))
    (UB : Bits k → Op (Bits (aB + labQubits m + s))) : Prop :=
  ∀ x : Bits k, (UH x).IsHermitian ∧ UH x * UH x = 1 ∧ unitary (UB x) ∧
    (binVal x < J →
      IsQubitHermEnc s aH αH (UH x) (H ((binVal x : ℝ) * T / J)) ∧
      IsQubitJumpEnc s aB m αB (UB x) (L ((binVal x : ℝ) * T / J)))

end OptLindbladSim


