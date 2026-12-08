-- Prove2me | Definitions.hex_9f.hex_b0.Def_HamSimOptLB_GateModel
-- name    : HamSimOptLB_GateModel
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:40:38.454207+00:00
-- url     : https://prove2.me/theorems/9fb0a821-4fd3-5445-b6d3-27f6d33a2d19
-- title:
--   Circuits of one- and two-qubit gates and channels using $G$ two-qubit gates (Appendix C, Eq. (C1))
-- statement:
--   A **gate** is a unitary acting on a set of one or two qubits (extended by the identity). A **circuit** is a finite sequence of gates, applied in order; its unitary is $W=g_k\cdots g_1$ and its **two-qubit gate count** is the number of its gates acting on two qubits.
--
--   With $m$ ancilla qubits, the circuit $W$ on the system and the ancillas defines the channel
--   $$\mathcal E_W(\rho)=\operatorname{tr}_{A}\big(W(\rho\otimes|0\cdots0\rangle\langle0\cdots0|_A)W^\dagger\big)\tag{C1}$$
--   (a Stinespring dilation with ancillas starting in $|0\rangle$).
--
--   A map $\mathcal E$ on the system is a **channel using $G$ two-qubit gates** if $\mathcal E=\sum_r p_r\mathcal E_{W_r}$ is a finite convex combination ($p_r\ge0$, $\sum_rp_r=1$) of such channels, each with its own number of ancillas, where every circuit $W_r$ has at most $G$ two-qubit gates. One-qubit gates and ancillas are free (Appendix C, p. 11; Theorem 1 refers to this definition).
-- source:
--   A. Zlokapa, R. R. Allen, A. W. Harrow, Optimal Lower Bounds for Hamiltonian Simulation, arXiv:2607.19852v1, Appendix C, Eq. (C1), p. 11; Theorem 1, p. 3

import Mathlib
import Definitions.hex_71.hex_61.Def_HamSimOptLB_Basic

/-!
# Circuits of one- and two-qubit gates and channels using `G` two-qubit gates

Zlokapa, Allen, Harrow, *Optimal Lower Bounds for Hamiltonian Simulation*, arXiv:2607.19852v1,
Appendix C, p. 11, Eq. (C1) (the formal gate count of a channel referred to by Theorem 1, p. 3).

A channel `E` uses `G` two-qubit gates if `E = ∑_r p_r E_r` is a finite convex combination of
channels `E_r(ρ) = tr_{A_r}(W_r (ρ ⊗ |0…0⟩⟨0…0|_{A_r}) W_r†)` (Stinespring dilations with `m_r`
ancilla qubits starting in `|0⟩`), where each `W_r` is a product of unitary gates on the system and
ancilla qubits, each gate acting on one or two qubits, and at most `G` gates of every `W_r` act on
two qubits. One-qubit gates and ancillas are free.
-/

namespace HamSimOptLB

open Matrix

variable {X : Type} [Fintype X] [DecidableEq X]

/-- A gate: a unitary `u` on a set `support` of one or two qubits. -/
structure Gate (X : Type) [Fintype X] [DecidableEq X] where
  /-- The qubits the gate acts on. -/
  support : Finset X
  one_le_card : 1 ≤ support.card
  card_le_two : support.card ≤ 2
  /-- The gate's unitary on its qubits. -/
  u : Matrix (support → Fin 2) (support → Fin 2) ℂ
  unitary : u ∈ Matrix.unitaryGroup (support → Fin 2) ℂ

/-- The operator `u ⊗ I` of a gate on the whole register. -/
def Gate.op (g : Gate X) : Op X := embedOp g.support g.u

/-- A circuit: a list of gates, applied in list order (the first gate acts first). -/
abbrev Circuit (X : Type) [Fintype X] [DecidableEq X] := List (Gate X)

/-- The unitary `W = g_k ⋯ g_2 g_1` of the circuit `[g_1, g_2, …, g_k]`. -/
def Circuit.unitary (c : Circuit X) : Op X := (c.map Gate.op).reverse.prod

/-- The number of two-qubit gates of a circuit. -/
def Circuit.twoQubitCount (c : Circuit X) : ℕ := c.countP (fun g => g.support.card = 2)

/-- `ρ ⊗ |0…0⟩⟨0…0|` on the system `X` and `m` ancilla qubits (labels `X ⊕ Fin m`). -/
def withZeroAncilla (m : ℕ) (ρ : Op X) : Op (X ⊕ Fin m) :=
  Matrix.of fun x y =>
    if (∀ i, x (Sum.inr i) = 0) ∧ (∀ i, y (Sum.inr i) = 0) then
      ρ (fun q => x (Sum.inl q)) (fun q => y (Sum.inl q))
    else 0

/-- The partial trace `tr_A` over the `m` ancilla qubits. -/
def traceAncilla (m : ℕ) (M : Op (X ⊕ Fin m)) : Op X :=
  Matrix.of fun x y => ∑ z : Fin m → Fin 2, M (Sum.elim x z) (Sum.elim y z)

/-- The channel `ρ ↦ tr_A (W (ρ ⊗ |0…0⟩⟨0…0|_A) W†)` with Stinespring dilation the circuit `W` on
the system and `m` ancilla qubits (Eq. (C1)). -/
def dilationChannel {m : ℕ} (W : Circuit (X ⊕ Fin m)) (ρ : Op X) : Op X :=
  traceAncilla m (W.unitary * withZeroAncilla m ρ * W.unitaryᴴ)

/-- `E` is a channel using `G` two-qubit gates (Appendix C, Eq. (C1)): a finite convex combination
`∑_r p_r E_r` of dilation channels whose circuits each contain at most `G` two-qubit gates (and any
number of one-qubit gates and ancilla qubits). -/
def IsGateChannel (G : ℕ) (E : Op X → Op X) : Prop :=
  ∃ (k : ℕ) (p : Fin k → ℝ) (m : Fin k → ℕ) (W : (r : Fin k) → Circuit (X ⊕ Fin (m r))),
    (∀ r, 0 ≤ p r) ∧ ∑ r, p r = 1 ∧ (∀ r, (W r).twoQubitCount ≤ G) ∧
      ∀ ρ, E ρ = ∑ r, ((p r : ℝ) : ℂ) • dilationChannel (W r) ρ

end HamSimOptLB


