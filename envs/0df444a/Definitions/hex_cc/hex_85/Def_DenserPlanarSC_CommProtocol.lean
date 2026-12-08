-- Prove2me | Definitions.hex_cc.hex_85.Def_DenserPlanarSC_CommProtocol
-- name    : DenserPlanarSC_CommProtocol
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:14:20.060628+00:00
-- url     : https://prove2.me/theorems/cc85322c-1e1f-5120-898b-66ae226c3479
-- title:
--   Two-register storage/compute protocols and their quantum communication cost
-- statement:
--   The system consists of an $m$-qubit **compute register** $C$ and an $n$-qubit **storage register** $S$. A **protocol** is a finite sequence of steps, each of which is
--
--   - an arbitrary unitary on $C$ alone (free),
--   - an arbitrary unitary on $S$ alone (free), or
--   - a **communication step**: an arbitrary two-qubit unitary acting on one qubit of $C$ and one qubit of $S$ (cost $1$).
--
--   Moving one qubit between the registers is a SWAP communication step, and teleporting one qubit (one Bell pair and two classical bits, the "$\Theta(1)$ units" of the proof of Theorem 1) is simulated by $O(1)$ communication steps. The **unitary of the protocol** is the ordered product of its steps (the first step acts first) and its **communication cost** is the number of communication steps. The storage register has exactly $n$ qubits and no ancillae; every interaction between the registers is paid for qubit by qubit.
--
--   **Formalization Note** The paper measures the cost of `Sel` by "the quantum communication complexity of moving logical qubits between dense memory and compute", i.e. the number of `PauliPMk` instructions / Bell pairs (p. 32), without fixing a gate model; the two-qubit cross gate is the unit used here. Each standard unit (moved qubit, teleported qubit, Bell pair) is within a constant factor of it.
-- source:
--   Low, Huggins, Berry, Khattar, White, Rubin, Babbush, A Denser Planar Surface Code, arXiv:2605.30455v1, Section IV C, pp. 32-33

import Mathlib
import Definitions.hex_a2.hex_83.Def_DenserPlanarSC_QubitGates

set_option autoImplicit false

noncomputable section

open Matrix

namespace DenserPlanarSC

/-!
# Two-register storage/compute protocols and their quantum communication cost (Theorem 1)

arXiv:2605.30455v1, Section IV C, pp. 32-33.

The Hilbert space is that of an `m`-qubit compute register `C` and an `n`-qubit storage register
`S`, with basis `QBasis m × QBasis n` (compute first). A protocol is a finite sequence of steps,
each of which is

* `computeLocal U`: an arbitrary unitary `U` on `C` alone (free),
* `storageLocal V`: an arbitrary unitary `V` on `S` alone (free), or
* `comm i j W`: an arbitrary two-qubit unitary `W` acting on qubit `i` of `C` and qubit `j` of `S`
  (one unit of quantum communication; moving one qubit across is `W = SWAP`, and teleporting one
  qubit — one Bell pair plus two classical bits — is simulated by `O(1)` such steps).

Local operations on either side are free (the usual convention of quantum communication
complexity); every interaction between the two registers is a `comm` step on one compute qubit and
one storage qubit and costs one unit, so a cross-register gate touching `k` storage qubits costs at
least `k` steps. The storage side has exactly `n` qubits and no ancillae.
The protocol's unitary is the ordered product of its steps (the first step acts first), and its
communication cost is the number of `comm` steps.
-/

/-- One step of a two-register protocol on an `m`-qubit compute register and an `n`-qubit storage
register. -/
inductive ProtocolStep (m n : ℕ)
  /-- An arbitrary unitary on the compute register alone (no communication). -/
  | computeLocal (U : Matrix.unitaryGroup (QBasis m) ℂ)
  /-- An arbitrary unitary on the storage register alone (no communication). -/
  | storageLocal (V : Matrix.unitaryGroup (QBasis n) ℂ)
  /-- An arbitrary two-qubit unitary on compute qubit `i` and storage qubit `j`; its index is
  `(compute bit, storage bit)`. -/
  | comm (i : Fin m) (j : Fin n) (W : Matrix.unitaryGroup (Bool × Bool) ℂ)

/-- The matrix of a protocol step on `C ⊗ S` (basis `QBasis m × QBasis n`). -/
def ProtocolStep.toMatrix {m n : ℕ} :
    ProtocolStep m n → Matrix (QBasis m × QBasis n) (QBasis m × QBasis n) ℂ
  | .computeLocal U => Matrix.of fun cs cs' =>
      if cs.2 = cs'.2 then (U : Matrix (QBasis m) (QBasis m) ℂ) cs.1 cs'.1 else 0
  | .storageLocal V => Matrix.of fun cs cs' =>
      if cs.1 = cs'.1 then (V : Matrix (QBasis n) (QBasis n) ℂ) cs.2 cs'.2 else 0
  | .comm i j W => Matrix.of fun cs cs' =>
      if (∀ k, k ≠ i → cs.1 k = cs'.1 k) ∧ (∀ k, k ≠ j → cs.2 k = cs'.2 k) then
        (W : Matrix (Bool × Bool) (Bool × Bool) ℂ) (cs.1 i, cs.2 j) (cs'.1 i, cs'.2 j)
      else 0

/-- The communication cost of a step: `1` for a step coupling `S` and `C`, `0` otherwise. -/
def ProtocolStep.cost {m n : ℕ} : ProtocolStep m n → ℕ
  | .computeLocal _ => 0
  | .storageLocal _ => 0
  | .comm _ _ _ => 1

/-- A protocol: the list of its steps, in the order they are applied. -/
abbrev Protocol (m n : ℕ) := List (ProtocolStep m n)

/-- The unitary of a protocol: `U = U_last ⋯ U_2 U_1` (the head of the list acts first). -/
def Protocol.unitary {m n : ℕ} (P : Protocol m n) :
    Matrix (QBasis m × QBasis n) (QBasis m × QBasis n) ℂ :=
  P.foldl (fun acc st => st.toMatrix * acc) 1

/-- The quantum communication cost of a protocol: its number of communication steps. -/
def Protocol.commCost {m n : ℕ} (P : Protocol m n) : ℕ :=
  (P.map ProtocolStep.cost).sum

end DenserPlanarSC


