-- Prove2me | Definitions.hex_be.hex_81.Def_PerfCompQPS_QQQAM
-- name    : PerfCompQPS_QQQAM
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:35:23.860189+00:00
-- url     : https://prove2.me/theorems/be81d908-07c6-5f1d-9553-ed3bcd9bdd9b
-- title:
--   Two-message quantum-public-coin verifiers (the verifier sends only halves of EPR pairs) and qq-QAM[c, s]
-- statement:
--   A **qq-QAM verifier** over $G$ has a number $w$ of EPR pairs, a number $r$ of reply qubits, a number $a$ of ancillas, a circuit over $G$ on $r+w+a$ qubits and an output wire. The verifier prepares $|\Phi^+\rangle^{\otimes w}$ on $(\mathsf M,\mathsf W)$ and sends the halves in $\mathsf M$ (its only message); a **prover** with private registers $P$, $P'$ (any finite bases), initial unit vector $|\chi\rangle$ on $P$ and a partial isometry $A:\mathsf M\otimes P\to\mathsf M'\otimes P'$ returns $\mathsf M'$ ($r$ qubits); the verifier applies its circuit to $(\mathsf M',\mathsf W,|\bar0\rangle)$ and accepts when the output wire is $1$. The acceptance probability is the squared norm of the accepting component.
--
--   $\text{qq-QAM}[c,s]$ over $G$: promise problems for which a polynomial-time machine maps every input $x$ to the code of a qq-QAM verifier $V_x$ with completeness $c$ (some prover accepted with probability $\ge c$ on yes inputs) and soundness $s$ (every prover accepted with probability $\le s$ on no inputs).
--
--   **Formalization Note** The reply register may have a different size from the sent register (as in Protocol 2); the prover's action is any partial isometry between them.
-- source:
--   Liu and Vidick, arXiv:2609.15926v3, Abstract and Section 1, pp. 1-2; Section 4, pp. 16-17

import Definitions.hex_81.hex_a8.Def_PerfCompQPS_Interactive

open Matrix

/-!
# Two-message quantum-public-coin proof systems and the class `qq-QAM[c, s]`

Liu and Vidick, arXiv:2609.15926v3, abstract and §1 (pp. 1-2), §4 (pp. 16-17): "two-message
quantum-public-coin quantum interactive proof systems in which the verifier's only message consists
of half-EPR pairs". The verifier prepares `w` EPR pairs `|Φ⁺⟩^{⊗w}` on `(M, W)`, sends the halves in
`M` and keeps the other halves in `W`; the prover returns a message register `M'` of `r` qubits
(any partial isometry from `M ⊗ P` to `M' ⊗ P'`, with private registers `P`, `P'` of any finite
dimension); the verifier applies a circuit over `G` to `(M', W)` and `a` ancillary qubits in `|0̄⟩`
and measures its output wire.
-/

namespace PerfCompQPS

open QMAPerfectCompleteness.Main
open QAlgorithms.Complexity (Str encNat PolyTimeComputable PromiseProblem)

/-- A qq-QAM verifier over `G`: the number `w` of EPR pairs (quantum public coins), the number `r`
of qubits of the prover's reply `M'`, the number `a` of ancillas, the final circuit on the wires
`M'` (`0, …, r-1`), `W` (`r, …, r+w-1`) and the ancillas, and its output wire. -/
structure QQVerifier (G : GateSet) where
  /-- `w`: the number of EPR pairs; their halves in `M` are the verifier's only message. -/
  coins : ℕ
  /-- `r`: the number of qubits of the prover's message `M'`. -/
  replyQubits : ℕ
  /-- The number of ancillary qubits, initialized to `|0⟩`. -/
  ancillas : ℕ
  /-- The verifier's final circuit on `(M', W, ancillas)`. -/
  gates : List (Instr G (replyQubits + coins + ancillas))
  /-- The output wire; value `1` means acceptance. -/
  output : Fin (replyQubits + coins + ancillas)

namespace QQVerifier

variable {G : GateSet} (V : QQVerifier G)

/-- Computational basis of the verifier's final register `(M', W, ancillas)`. -/
abbrev Wire := Basis (V.replyQubits + V.coins + V.ancillas)

/-- The `M'` part of a basis state. -/
def replyPart (u : V.Wire) : Basis V.replyQubits :=
  fun i => u (Fin.castAdd V.ancillas (Fin.castAdd V.coins i))

/-- The `W` part (the retained EPR halves) of a basis state. -/
def coinPart (u : V.Wire) : Basis V.coins :=
  fun i => u (Fin.castAdd V.ancillas (Fin.natAdd V.replyQubits i))

/-- The ancilla part of a basis state. -/
def ancPart (u : V.Wire) : Basis V.ancillas :=
  fun i => u (Fin.natAdd (V.replyQubits + V.coins) i)

/-- Self-delimiting binary code: `w`, `r`, `a`, the output wire (unary) and the circuit. -/
def encode : Str :=
  encNat V.coins ++ encNat V.replyQubits ++ encNat V.ancillas ++ encNat V.output.val ++
    encodeGates V.gates

end QQVerifier

/-- A prover for a qq-QAM verifier: private registers `P` (before) and `P'` (after its action), an
initial unit vector `|χ⟩` on `P`, and a partial isometry `A : M ⊗ P → M' ⊗ P'`. -/
structure QQProver {G : GateSet} (V : QQVerifier G) (P P' : Type) [Fintype P] [DecidableEq P]
    [Fintype P'] [DecidableEq P'] where
  /-- The initial state `|χ⟩` of the prover's private register. -/
  init : P → ℂ
  /-- `|χ⟩` is a unit vector. -/
  init_unit : ∑ q, ‖init q‖ ^ 2 = 1
  /-- The prover's action, a matrix from `M ⊗ P` to `M' ⊗ P'`. -/
  action : Matrix (Basis V.replyQubits × P') (Basis V.coins × P) ℂ
  /-- It is a partial isometry. -/
  partialIsometry : action * actionᴴ * action = action

namespace QQProver

variable {G : GateSet} {V : QQVerifier G} {P P' : Type} [Fintype P] [DecidableEq P]
  [Fintype P'] [DecidableEq P'] (pr : QQProver V P P')

/-- The state on `(M', W, ancillas) ⊗ P'` after the prover's action, ancillas `|0̄⟩`:
`2^{-w/2} ∑_y (A (|y⟩_M |χ⟩)) ⊗ |y⟩_W ⊗ |0̄⟩`. -/
noncomputable def midState : V.Wire × P' → ℂ := fun a =>
  if V.ancPart a.1 = (fun _ => false) then
    ((Real.sqrt (2 ^ V.coins))⁻¹ : ℂ) *
      ∑ q, pr.action (V.replyPart a.1, a.2) (V.coinPart a.1, q) * pr.init q
  else 0

/-- The terminal state: the verifier's final circuit applied to `midState`. -/
noncomputable def terminalState : V.Wire × P' → ℂ :=
  (Matrix.of fun (a b : V.Wire × P') =>
      circuitMatrix V.gates a.1 b.1 * (if a.2 = b.2 then 1 else 0)) *ᵥ pr.midState

/-- The acceptance probability: squared norm of the terminal component with output wire `1`. -/
noncomputable def acceptProb : ℝ :=
  ∑ a : V.Wire × P', if a.1 V.output then ‖pr.terminalState a‖ ^ 2 else 0

end QQProver

namespace QQVerifier

variable {G : GateSet} (V : QQVerifier G)

/-- Some prover is accepted with probability at least `c`. -/
def AcceptsWith (c : ℝ) : Prop :=
  ∃ (P P' : Type) (_ : Fintype P) (_ : DecidableEq P) (_ : Fintype P') (_ : DecidableEq P')
    (pr : QQProver V P P'), c ≤ pr.acceptProb

/-- Every prover is accepted with probability at most `s`. -/
def AcceptsAllAtMost (s : ℝ) : Prop :=
  ∀ (P P' : Type) [Fintype P] [DecidableEq P] [Fintype P'] [DecidableEq P']
    (pr : QQProver V P P'), pr.acceptProb ≤ s

end QQVerifier

/-- `qq-QAM[c, s]` over `G`: a polynomial-time multi-stack machine maps every input `x` to the code
of a qq-QAM verifier `V_x` such that every yes input has a prover accepted with probability at least
`c` and on every no input every prover is accepted with probability at most `s`. -/
def QQQAM (G : GateSet) (c s : ℝ) : Set PromiseProblem :=
  {L | ∃ (gen : Str → Str) (V : Str → QQVerifier G),
    PolyTimeComputable gen ∧ (∀ x, gen x = (V x).encode) ∧
    (∀ x ∈ L.yes, (V x).AcceptsWith c) ∧ (∀ x ∈ L.no, (V x).AcceptsAllAtMost s)}

end PerfCompQPS


