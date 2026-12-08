-- Prove2me | Definitions.hex_8b.hex_27.Def_GateEffTDHS_OracleAlgorithm
-- name    : GateEffTDHS_OracleAlgorithm
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T04:59:16.012632+00:00
-- url     : https://prove2.me/theorems/8b273e56-5e17-5739-9a34-6568e59fe789
-- title:
--   Algorithms given only the HAM-T_J oracle and their success criterion (Proposition 2, p. 5)
-- statement:
--   An **algorithm given only HAM-T_J** (for $J=2^m$, an $a$-qubit block-encoding register $A$ and an $n$-qubit system $S$) is any map that sends the oracle block family $O=(O_0,\dots,O_{J-1})$, $O_j$ an operator on $A\otimes S$, to an output map $\psi\mapsto \mathrm{Alg}(O)\psi$ from system states to states of $W\otimes S$, where $W$ is an arbitrary finite auxiliary register with a distinguished zero state $|0\rangle_W$. Its output therefore depends on the Hamiltonian only through the oracle.
--
--   Such an algorithm **approximates $U_H(T)$ to error $\varepsilon$ for every $H$ satisfying (2)** if for every Hermitian-valued $H$ with $\|H(t)\|\le\alpha$ and $\|H(t)-H(s)\|\le\beta|t-s|$ on $[0,T]$, every HAM-T_J block family for $H$ (Definition 2: Hermitian unitary $O_j$ with $(\langle0|_A\otimes I_S)O_j(|0\rangle_A\otimes I_S)=H(jT/J)/\alpha$), and every unit vector $\psi$,
--   $$\|\mathrm{Alg}(O)\psi-|0\rangle_W\otimes U_H(T)\psi\|\le\varepsilon .$$
--
--   **Formalization Note** No linearity, unitarity, circuit shape, query count or width is imposed on the output map, so every adaptive query algorithm with any ancilla register is an instance; the operator-norm criterion $\|A-U_H(T)\|\le\varepsilon$ is the case of a one-dimensional $W$ and a linear output map.
-- source:
--   Chen, Gao, Ji, Li, Wang, Zhou, Gate-Efficient Implementation of the Query-Optimal Time-Dependent Hamiltonian Simulation, arXiv:2608.30629v1, Proposition 2, p. 5

import Definitions.hex_7a.hex_28.Def_TDHamSim_QueryOptimal_Model

open scoped Matrix.Norms.L2Operator

/-!
Algorithms given only the HAM-T_J oracle — Chen, Gao, Ji, Li, Wang, Zhou, *Gate-Efficient
Implementation of the Query-Optimal Time-Dependent Hamiltonian Simulation*, arXiv:2608.30629v1,
Proposition 2, p. 5 (with (2) and Definition 2, p. 4).

Proposition 2 quantifies over "any algorithm that, given only HAM-T_J in (3) with t_j = jT/J,
approximates U_H(T) to error ε for every H satisfying (2)". The only property of such an algorithm
the statement uses is that its output depends on `H` through the oracle alone. We model an
algorithm as an arbitrary map from the oracle block family `O = (O_0, …, O_{J-1})`
(`J = 2^m`, each `O_j` acting on the `a`-qubit register `A` and the `n`-qubit system `S`)
to an output map on system states, landing in an auxiliary register `κ ⊗ S`; `z : κ` is the
auxiliary register's zero state. No linearity, circuit shape, query count or width is imposed,
so every adaptive query algorithm with any ancilla register is an instance.
-/

namespace GateEffTDHS

open TDHamSim.QueryOptimal

/-- An algorithm with access only to the HAM-T_J oracle (`J = 2^m`, `a` block-encoding qubits,
`n` system qubits, auxiliary register `κ`): its output on an input system state is a function of
the oracle block family `O : Fin (2^m) → Mat (Bits a × Bits n)` alone. -/
abbrev OracleAlgorithm (n a m : ℕ) (κ : Type) :=
  (Fin (2 ^ m) → Mat (Bits a × Bits n)) → Ket (Bits n) → Ket (κ × Bits n)

/-- The algorithm approximates `U_H(T)` to error `ε` for every `H` satisfying (2): for every
Hermitian `H` with `‖H(t)‖ ≤ α` and `‖H(t) − H(s)‖ ≤ β|t − s|` on `[0,T]`, every HAM-T_J block
family `O` for `H` (Definition 2: Hermitian unitary `O_j` with
`(⟨0|_A ⊗ I_S) O_j (|0⟩_A ⊗ I_S) = H(jT/J)/α`) and every unit state `ψ`, the full output is within
`ε` of `|0⟩_κ ⊗ U_H(T)ψ`. With `κ = Unit` and a linear output map this is the operator-norm
criterion `‖A − U_H(T)‖ ≤ ε`. -/
def ApproximatesEvolution {n a m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (z : κ)
    (Alg : OracleAlgorithm n a m κ) (α β T ε : ℝ) : Prop :=
  ∀ H : ℝ → Mat (Bits n), IsHamiltonian H α β T →
    ∀ O : Fin (2 ^ m) → Mat (Bits a × Bits n), IsHAMT H α T O →
      ∀ ψ : Ket (Bits n), ‖ψ‖ = 1 →
        ‖Alg O ψ - zeroIn z (act (propagator H T T) ψ)‖ ≤ ε

end GateEffTDHS


