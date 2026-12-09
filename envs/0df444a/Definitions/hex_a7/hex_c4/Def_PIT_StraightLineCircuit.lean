-- Prove2me | Definitions.hex_a7.hex_c4.Def_PIT_StraightLineCircuit
-- name    : PIT_StraightLineCircuit
-- status  : Definition
-- author  : @LG
-- created : 2026-12-08T22:47:37.8868+00:00
-- url     : https://prove2.me/theorems/a7c40a0e-4635-5fc0-bd44-abf4e1750de3
-- title:
--   Straight-line arithmetic circuits (circuit size, not formula size)
-- statement:
--   An arithmetic circuit in Valiant's model is a straight-line program, not an expression tree.
--
--   1. A **step** is a constant from the coefficient type $K$, a variable indexed by $\nu$, or the sum or product of two gates named by natural-number indices.
--   2. A **circuit** is a nonempty finite list of steps, together with a designated output gate. A sum or product at position $p$ may read only indices strictly less than $p$, so the underlying graph is a DAG. The same earlier gate may be read by many later gates: a shared subcomputation is stored once.
--   3. The **size** of a circuit is its number of gates. Because a reused gate is counted once, this is circuit size, not the size of the unfolded formula.
--   4. The circuit **computes** the polynomial, in $K[\nu]$, given by evaluating the output gate. Constants and variables become constant polynomials and indeterminates; sums and products become the ring operations.
--   5. A function $s:\mathbb{N}\to\mathbb{N}$ is **polynomially bounded** when $s(n)\le c\cdot n^k+c$ for some constants $c,k$ and every $n$, including $n=0$.
--
--   The previous type `PIT.ArithCircuit` was an expression tree. Its size counted every use of a subexpression separately, so it measured formula size. Berkowitz's polynomial bound on the determinant is a statement about circuits with sharing, and the permanent lower bound intended by this mission is likewise a circuit lower bound. Both are expressed in this straight-line type.
--
--   **Formalization Note.** On a well-formed circuit the recursive clauses that return the zero polynomial for an addition or multiplication are unreachable: the topological side condition already forces both operands to be earlier gates. Those clauses exist only so the recursion is defined on every natural number. A circuit cannot have zero gates, because it must name an output gate.
-- source:
--   Leslie G. Valiant, Completeness classes in algebra, STOC 1979, https://doi.org/10.1145/800135.801417 — arithmetic circuits as directed acyclic graphs / straight-line programs, size equal to the number of gates. The expression-tree (formula) reading is the subclass in which no gate is shared.

import Mathlib

/-!
# PIT — straight-line arithmetic circuits

An arithmetic circuit is a straight-line program: a finite list of gates in
topological order. Each gate is a constant, a variable, or the sum or product
of two earlier gates. A gate may be read by many later gates, so a shared
subcomputation is stored once. `Circuit.size` is the number of gates and is
therefore circuit size, not the size of the unfolded expression tree (formula
size).
-/

namespace PIT

/-- One instruction of a straight-line arithmetic circuit. The arguments of
`add` and `mul` are indices of earlier gates. -/
inductive Step (K ν : Type) where
  | const : K → Step K ν
  | var : ν → Step K ν
  | add : ℕ → ℕ → Step K ν
  | mul : ℕ → ℕ → Step K ν

/-- An arithmetic circuit over constants from `K` and variables indexed by `ν`:
a nonempty straight-line program. `step p` may mention only gates of index
strictly less than `p`, so the underlying directed graph is acyclic. The same
earlier index may occur in many later steps (gate sharing). The value of the
circuit is the polynomial computed at `output`. -/
structure Circuit (K ν : Type) where
  nGates : ℕ
  step : Fin nGates → Step K ν
  output : Fin nGates
  earlier : ∀ (p : Fin nGates) (i j : ℕ),
    (step p = .add i j ∨ step p = .mul i j) → i < p.val ∧ j < p.val

namespace Circuit

variable {K ν : Type}

/-- Circuit size: the number of gates. A gate that is reused is counted once. -/
def size (C : Circuit K ν) : ℕ :=
  C.nGates

/-- The polynomial computed at gate number `p` (`0` if `p` is not a gate).
For a well-formed circuit the `0` branches of an `add` or `mul` are unreachable:
`earlier` forces both arguments to be strictly earlier gates. -/
noncomputable def gatePoly [CommRing K] (C : Circuit K ν) (p : ℕ) : MvPolynomial ν K :=
  if h : p < C.nGates then
    match C.step ⟨p, h⟩ with
    | .const c => MvPolynomial.C c
    | .var v => MvPolynomial.X v
    | .add i j =>
      if _ : i < p then
        if _ : j < p then C.gatePoly i + C.gatePoly j else 0
      else 0
    | .mul i j =>
      if _ : i < p then
        if _ : j < p then C.gatePoly i * C.gatePoly j else 0
      else 0
  else 0
termination_by p

/-- The polynomial computed by the circuit: the value of its output gate. -/
noncomputable def eval [CommRing K] (C : Circuit K ν) : MvPolynomial ν K :=
  C.gatePoly C.output

end Circuit

/-- A size bound `s : ℕ → ℕ` is polynomially bounded when
`s n ≤ c * n ^ k + c` for some constants `c`, `k` and every `n`. The additive
`c` is part of the bound, so the inequality is meaningful at `n = 0`. -/
def IsPolyBound (s : ℕ → ℕ) : Prop :=
  ∃ c k : ℕ, ∀ n, s n ≤ c * n ^ k + c

end PIT


