-- Prove2me | Definitions.hex_7c.hex_b5.Def_PauliPureTomo_runFrom
-- name    : PauliPureTomo_runFrom
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:07:51.306173+00:00
-- url     : https://prove2.me/theorems/7cb545ea-31af-59ca-83be-760122d84aba
-- title:
--   Static data structures on the randomized real RAM (Proposition 17's model)
-- statement:
--   The model of Proposition 17 (p. 15). **Cost model.** The paper fixes none. Running times are counted on the published randomized real RAM `MatMulTimeLP` (unit-cost real arithmetic, square roots, comparisons, indirect addressing, and one fresh uniform draw on $[0,1]$ per step; a program counter past the end halts). The running time `haltTime` is the number of executed instructions, and every time bound is worst case over the random tape.
--
--   A data structure is a pair of programs. The **setup** program runs on $[n]$ followed by the $2^n$ amplitudes of $|\psi\rangle$. A **query** with a Pauli string $P\in\{I,X,Y,Z\}^n$ runs the query program from the memory left by the setup, with the program counter reset and the letters of $P$ ($0,1,2,3=I,X,Y,Z$) written into the real cells $0,\dots,n-1$; its answer is the real cell $n$ after it halts. Each query starts from the same memory with a fresh tape, so the structure is static and the answers to repeated queries are independent. The **space** used is the set of cells (real or index) written by an executed instruction during the setup or any query.
-- source:
--   Grewal, Gupta, He, Sen, Singhal, Nearly Time-Optimal Pure State Tomography with Pauli Measurements, arXiv:2601.04444v2, Proposition 17, p. 15

import Mathlib
import Definitions.hex_19.hex_d2.Def_PauliPureTomo_basisSchemeSuccess

/-!
# Static data structures on the randomized real RAM (Proposition 17)

Grewal, Gupta, He, Sen, Singhal, arXiv:2601.04444v2, Proposition 17 (p. 15).

A data structure is a pair of RAM programs (`MatMulTimeLP`): a *setup* program, run on the
input from the initial state, and a *query* program, run from the memory left by the setup with
the program counter reset to `0` and the query written into the real cells `0, …, n−1`
(a Pauli string, letters `0,1,2,3 = I,X,Y,Z`). Every query starts from the same memory, with a
fresh tape: the structure is static, so answers to repeated queries are independent.
The answer is the real cell `n` after the query has halted.

`writeTarget P s` is the cell written by the instruction executed in state `s` (`(false, i)`
for the real cell `i`, `(true, i)` for the index cell `i`); the space of a computation is the
set of cells it writes.
-/

set_option autoImplicit false
open scoped BigOperators ComplexConjugate Matrix ComplexOrder ENNReal
open MeasureTheory
noncomputable section

namespace PauliPureTomo

open LindbladTolerant.Testing MatMulTimeLP

/-- The state after `t` steps of `P` started in the state `s` (tape coordinates `0, 1, …`). -/
def runFrom (P : Program) (ω : Tape) (s : State) : ℕ → State
  | 0 => s
  | t + 1 => step P ω t (runFrom P ω s t)

/-- The cell written by the instruction executed in the state `s`, if any. -/
def writeTarget (P : Program) (s : State) : Option (Bool × ℕ) :=
  match P[s.pc]? with
  | some (Instr.rconst i _) => some (false, i)
  | some (Instr.radd i _ _) => some (false, i)
  | some (Instr.rsub i _ _) => some (false, i)
  | some (Instr.rmul i _ _) => some (false, i)
  | some (Instr.rdiv i _ _) => some (false, i)
  | some (Instr.rsqrt i _) => some (false, i)
  | some (Instr.rload i _) => some (false, i)
  | some (Instr.rstore i _) => some (false, s.N i)
  | some (Instr.nconst i _) => some (true, i)
  | some (Instr.nadd i _ _) => some (true, i)
  | some (Instr.nsub i _ _) => some (true, i)
  | some (Instr.nload i _) => some (true, i)
  | some (Instr.nstore i _) => some (true, s.N i)
  | some (Instr.gauss i) => some (false, i)
  | some (Instr.unif i) => some (false, i)
  | _ => none

/-- The query state: the memory `s` with the Pauli string `P` written into the real cells
`0, …, n−1` and the program counter reset to `0`. -/
def queryInit {n : ℕ} (s : State) (P : Pauli n) : State :=
  ⟨0, fun i => if h : i < n then (((P ⟨i, h⟩ : Fin 4) : ℕ) : ℝ) else s.R i, s.N⟩

/-- The answer of the query program: the real cell `n` after `T` steps. -/
def queryAnswer {n : ℕ} (Qp : Program) (s : State) (P : Pauli n) (T : ℕ) (ω : Tape) : ℝ :=
  (runFrom Qp ω (queryInit s P) T).R n

end PauliPureTomo


