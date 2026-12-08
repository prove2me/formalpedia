-- Prove2me | Definitions.hex_e6.hex_3c.Def_HamSimLCU_LCUProcedure
-- name    : HamSimLCU_LCUProcedure
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:01:43.416412+00:00
-- url     : https://prove2.me/theorems/e63cf3c0-eb72-5b63-92c1-90b5d5303998
-- title:
--   Simulation procedures built from measured linear combinations of products of exponentials $e^{-iH_j\tau}$, and their cost
-- statement:
--   The class of procedures in Theorem 1 ("simulated … as a product of linear combinations of unitary operators", p. 1). A procedure for $H=H_1+\dots+H_m$ is a finite adaptive tree. Each step:
--
--   1. takes $a$ fresh ancilla qubits in $|0\dots0\rangle$;
--   2. runs a list of gates, each either a single-qubit unitary on an ancilla qubit, or $e^{-iH_j\tau}$ on the system controlled on a set $S$ of ancilla basis states;
--   3. measures the ancillas; the outcome $x$ chooses the next step.
--
--   Leaves declare success or failure. The data are fixed before $H$ is given, so $H$ is accessed only through the exponentials. A step applies $K_x=(\langle x|\otimes1)\,\mathrm{Circuit}\,(|0\rangle\otimes1)$, a linear combination of products of exponentials.
--
--   * $\mathrm{goodProb}$: on a unit input $\psi$, the Born-rule probability of ending at a success leaf whose normalized output state satisfies a given property.
--   * $\mathrm{cost}$: the maximum over runs of the number of gates (ancilla gates and controlled exponentials) plus ancilla measurements.
-- source:
--   A. M. Childs, N. Wiebe, Hamiltonian Simulation Using Linear Combinations of Unitary Operations, arXiv:1202.5822v1, Theorem 1 (p. 1); the circuits of Lemma 2 and Theorem 3 (pp. 2-3)

import Mathlib
import Definitions.hex_fd.hex_f4.Def_HamSimLCU_Basic

/-!
# Simulation procedures built from linear combinations of products of exponentials

Childs, Wiebe, arXiv:1202.5822v1, Theorem 1 (p. 1): "`e^{−iHt}` can be simulated on a quantum
computer … as a product of linear combinations of unitary operators", with cost counted in
"elementary operations and exponentials of the `H_j`s". This file fixes that class of procedures.

A procedure for `H = H_1 + ⋯ + H_m` is a finite adaptive tree of steps. Each step uses a fresh
register of `a` ancilla qubits in `|0…0⟩` and runs a circuit made of
* single-qubit gates on an ancilla qubit (`Gate.anc i G`, `G` a `2 × 2` unitary), and
* exponentials `e^{−iH_jτ}` applied to the system, controlled on the ancilla basis states in a set
  `S` (`Gate.cexp S j τ`; `S = univ` is an uncontrolled exponential),
then measures all ancillas in the computational basis; the outcome `x` selects the next step.
Leaves are labelled success or failure. The data of a procedure (gates, times `τ`, sets `S`,
branching) are fixed before the Hamiltonian is given, so a procedure accesses `H` only through
the exponentials `e^{−iH_jτ}`.

Every step applies to the system the branch operator `K_x = (⟨x| ⊗ 1) Circuit (|0⟩ ⊗ 1)`, a linear
combination of products of exponentials; a run applies a product of such operators.

* `gateOp H g`, `circuitOp H gs` (the first gate of the list acts first), `branchOp H gs x = K_x`.
* `goodProb H good P v`: run on the (unnormalized) state `v`, the total probability of reaching a
  success leaf whose normalized output state satisfies `good` (Born rule: an outcome sequence has
  probability `‖K_{x_s} ⋯ K_{x_1} ψ‖²` for a unit input `ψ`).
* `cost P`: the maximum, over all runs, of the number of gates (ancilla gates and controlled
  exponentials) plus the number of ancilla measurements.
-/

namespace HamSimLCU

open Matrix

/-- A gate of a step on `a` ancilla qubits, for a Hamiltonian with `m` terms. -/
inductive Gate (m a : ℕ)
  /-- A single-qubit unitary `G` on ancilla qubit `i`. -/
  | anc (i : Fin a) (G : Matrix.unitaryGroup (Fin 2) ℂ)
  /-- `e^{−iH_jτ}` on the system, controlled on the ancilla basis states in `S`. -/
  | cexp (S : Finset (Fin a → Fin 2)) (j : Fin m) (τ : ℝ)

/-- An adaptive procedure: a finite tree of measured LCU steps with success/failure leaves. -/
inductive Proc (m : ℕ)
  /-- Stop, declaring success (`true`) or failure (`false`). -/
  | stop (success : Bool)
  /-- Run a circuit on `a` fresh ancilla qubits, measure them, and continue with `next x`. -/
  | step (a : ℕ) (gates : List (Gate m a)) (next : (Fin a → Fin 2) → Proc m)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix of a gate on `(ancilla register) × system`. -/
noncomputable def gateOp {m a : ℕ} (H : Fin m → Matrix ι ι ℂ) :
    Gate m a → Matrix ((Fin a → Fin 2) × ι) ((Fin a → Fin 2) × ι) ℂ
  | .anc i G => fun x y =>
      if x.2 = y.2 ∧ (∀ l, l ≠ i → x.1 l = y.1 l) then (G : Matrix (Fin 2) (Fin 2) ℂ) (x.1 i) (y.1 i)
      else 0
  | .cexp S j τ => fun x y =>
      if x.1 = y.1 then
        (if x.1 ∈ S then SparseHamSim.evol (H j) τ x.2 y.2 else (1 : Matrix ι ι ℂ) x.2 y.2)
      else 0

/-- The matrix of a circuit; the first gate of the list is applied first. -/
noncomputable def circuitOp {m a : ℕ} (H : Fin m → Matrix ι ι ℂ) (gs : List (Gate m a)) :
    Matrix ((Fin a → Fin 2) × ι) ((Fin a → Fin 2) × ι) ℂ :=
  ((gs.map (gateOp H)).reverse).prod

/-- The branch operator `K_x = (⟨x| ⊗ 1) Circuit (|0⟩ ⊗ 1)` of outcome `x`. -/
noncomputable def branchOp {m a : ℕ} (H : Fin m → Matrix ι ι ℂ) (gs : List (Gate m a))
    (x : Fin a → Fin 2) : Matrix ι ι ℂ :=
  fun u v => circuitOp H gs (x, u) (0, v)

open Classical in
/-- Run `P` on the (unnormalized) state `v`: the probability of ending at a success leaf with a
normalized output state satisfying `good`. For a unit input this is the Born-rule probability. -/
noncomputable def goodProb {m : ℕ} (H : Fin m → Matrix ι ι ℂ) (good : (ι → ℂ) → Prop) :
    Proc m → (ι → ℂ) → ℝ
  | .stop b, v =>
      if b = true ∧ good (((vnorm v : ℂ)⁻¹) • v) then vnorm v ^ 2 else 0
  | .step _ gs next, v => ∑ x, goodProb H good (next x) (branchOp H gs x *ᵥ v)

/-- The cost of a procedure: the maximum, over all runs, of the number of gates (single-qubit
ancilla gates and controlled exponentials `e^{−iH_jτ}`) plus ancilla measurements. -/
def cost {m : ℕ} : Proc m → ℕ
  | .stop _ => 0
  | .step a gs next => gs.length + a + Finset.univ.sup fun x => cost (next x)

end HamSimLCU


