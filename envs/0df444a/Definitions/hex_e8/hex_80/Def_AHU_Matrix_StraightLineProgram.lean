-- Prove2me | Definitions.hex_e8.hex_80.Def_AHU_Matrix_StraightLineProgram
-- name    : AHU_Matrix_StraightLineProgram
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T12:51:42.709735+00:00
-- url     : https://prove2.me/theorems/e88084b0-8593-5508-8a44-72d2b4f4bdc7
-- title:
--   Straight-line computations with +, −, × and their operation counts (§6.2)
-- statement:
--   A **straight-line computation** with inputs indexed by $\iota$ and outputs indexed by $o$ is a finite list of instructions; instruction number $t$ applies addition, subtraction or multiplication to two operands, each an input or the result of an earlier instruction, and each output is an input or the result of an instruction. The same computation is evaluated in every ring $R$ (not necessarily commutative; a product is taken in the order its operands are given). `mulCount`, `addSubCount` and `opCount` count multiplications, additions/subtractions and all arithmetic operations. `ComputesProduct n π`: $\pi$ is well formed and, for every ring $R$ and all $n\times n$ matrices $A,B$ over $R$, its outputs $(i,j)$ on the inputs $A[i,j]$, $B[i,j]$ are $(AB)[i,j]$.
--
--   **Formalization Note** The book counts the arithmetic operations of a computation without defining a model in §6.2; this is the straight-line model in which its proofs of Lemma 6.4 and Theorem 6.1 count. No constants and no division are available. Rings are quantified in `Type`.
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), §6.2 (operation counts in Lemma 6.4 and Theorem 6.1), pp. 230–231

import Mathlib

/-!
Straight-line computations with ring operations, used to count the arithmetic operations of
Lemma 6.4 and Theorem 6.1 — Aho, Hopcroft & Ullman, *The Design and Analysis of Computer
Algorithms* (1974), §6.2, pp. 230–231.

A computation over inputs indexed by `ι` is a finite list of instructions; instruction number `t`
applies `+`, `−` or `×` to two operands, each an input `x_i` or the result of an earlier
instruction `s < t`. The same program is evaluated in every ring `R` (not necessarily
commutative: `×` multiplies its operands in the order given). Outputs, indexed by `ο`, are
operands. Only `+`, `−`, `×` are available: no constants, no division.
-/

namespace AHU.Matrix

/-- The arithmetic operations of a computation: addition, subtraction, multiplication. -/
inductive ArithOp
  | add
  | sub
  | mul
  deriving DecidableEq

/-- An operand: an input `x_i`, or the result of instruction number `s`. -/
abbrev Operand (ι : Type*) := ι ⊕ ℕ

/-- One instruction: `op` applied to the operands `lhs`, `rhs` (in this order). -/
structure Instr (ι : Type*) where
  op : ArithOp
  lhs : Operand ι
  rhs : Operand ι

/-- A straight-line computation with inputs `ι` and outputs `ο`. -/
structure StraightLineProgram (ι ο : Type*) where
  instrs : List (Instr ι)
  out : ο → Operand ι

namespace StraightLineProgram

variable {ι ο : Type*}

/-- An operand may be used before instruction `t` if it is an input or the result of an
instruction `s < t`. -/
def OperandOK (t : ℕ) : Operand ι → Prop
  | Sum.inl _ => True
  | Sum.inr s => s < t

/-- Well-formedness: instruction `t` uses only inputs and results of instructions `s < t`, and
every output is an input or the result of some instruction. -/
def WellFormed (π : StraightLineProgram ι ο) : Prop :=
  (∀ t : Fin π.instrs.length,
      OperandOK t (π.instrs.get t).lhs ∧ OperandOK t (π.instrs.get t).rhs) ∧
  ∀ o : ο, OperandOK π.instrs.length (π.out o)

/-- Apply an arithmetic operation in a ring. -/
def ArithOp.eval {R : Type*} [Ring R] : ArithOp → R → R → R
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b

/-- Value of an operand, given the inputs `x` and the results `vs` computed so far. (The default
`0` for an out-of-range result index is never used by a well-formed program.) -/
def operandValue {R : Type*} [Ring R] (x : ι → R) (vs : List R) : Operand ι → R
  | Sum.inl i => x i
  | Sum.inr s => vs.getD s 0

/-- The list of results of all instructions, executed in order, on inputs `x`. -/
def results {R : Type*} [Ring R] (π : StraightLineProgram ι ο) (x : ι → R) : List R :=
  π.instrs.foldl
    (fun vs ins => vs ++ [ArithOp.eval ins.op (operandValue x vs ins.lhs)
      (operandValue x vs ins.rhs)]) []

/-- The outputs of the computation on inputs `x`. -/
def eval {R : Type*} [Ring R] (π : StraightLineProgram ι ο) (x : ι → R) : ο → R :=
  fun o => operandValue x (π.results x) (π.out o)

/-- Number of multiplications. -/
def mulCount (π : StraightLineProgram ι ο) : ℕ :=
  (π.instrs.filter (fun ins => decide (ins.op = ArithOp.mul))).length

/-- Number of additions and subtractions. -/
def addSubCount (π : StraightLineProgram ι ο) : ℕ :=
  (π.instrs.filter (fun ins => decide (ins.op ≠ ArithOp.mul))).length

/-- Total number of arithmetic operations. -/
def opCount (π : StraightLineProgram ι ο) : ℕ := π.instrs.length

end StraightLineProgram

/-- Inputs of an `n × n` matrix product: the entries `A[i, j]` (`Sum.inl (i, j)`) and
`B[i, j]` (`Sum.inr (i, j)`). -/
def productInputs {R : Type*} {n : ℕ} (A B : _root_.Matrix (Fin n) (Fin n) R) :
    (Fin n × Fin n) ⊕ (Fin n × Fin n) → R
  | Sum.inl ij => A ij.1 ij.2
  | Sum.inr ij => B ij.1 ij.2

/-- A computation `π` *multiplies `n × n` matrices* over every ring: it is well formed and, for
every ring `R` and all `A, B`, its output `(i, j)` is `(AB)[i, j]`. -/
def ComputesProduct (n : ℕ)
    (π : StraightLineProgram ((Fin n × Fin n) ⊕ (Fin n × Fin n)) (Fin n × Fin n)) : Prop :=
  π.WellFormed ∧
  ∀ (R : Type) [Ring R] (A B : _root_.Matrix (Fin n) (Fin n) R),
    π.eval (productInputs A B) = fun ij => (A * B) ij.1 ij.2

end AHU.Matrix


