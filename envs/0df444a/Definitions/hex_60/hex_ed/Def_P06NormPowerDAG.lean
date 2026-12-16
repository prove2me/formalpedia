-- Prove2me | Definitions.hex_60.hex_ed.Def_P06NormPowerDAG
-- name    : P06NormPowerDAG
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-16T05:54:25.871163+00:00
-- url     : https://prove2.me/theorems/60eddbde-cd49-5252-b258-fd918bfdfdf6
-- title:
--   Shared arithmetic DAGs for powers of a quadratic form over F₂
-- statement:
--   The ordinary polynomial-ring circuit model for q = a² + ab + b²: finite acyclic gate traces over two indeterminates with free constants, inputs, additions, and scalar multiples, and a cost counting binary multiplication gates including squarings.
-- source:
--   P06-01:20261213T232248Z:01

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

/-! Core definitions for the P06 shared-DAG multiplication problem. -/

namespace NormPower

noncomputable section

abbrev F := ZMod 2
abbrev Poly := MvPolynomial (Fin 2) F

def a : Poly := MvPolynomial.X 0
def b : Poly := MvPolynomial.X 1

def q : Poly := a ^ 2 + a * b + b ^ 2

namespace QuadraticCircuitTrace

/-- Arithmetic-circuit gates; each binary product, including a square,
is one multiplication gate. -/
inductive Gate (σ : Type*) where
  | constant (c : F)
  | input (x : σ)
  | add (left right : ℕ)
  | scale (c : F) (input : ℕ)
  | multiply (left right : ℕ)
  deriving DecidableEq

def Gate.isMultiply {σ : Type*} : Gate σ → Bool
  | .multiply _ _ => true
  | _ => false

/-- A valid finite DAG prefix: every operation refers only to earlier nodes. -/
def Valid {σ : Type*} (n : ℕ) (gates : ℕ → Gate σ)
    (values : ℕ → MvPolynomial σ F) : Prop :=
  ∀ i, i < n → match gates i with
    | .constant c => values i = MvPolynomial.C c
    | .input x => values i = MvPolynomial.X x
    | .add j l => j < i ∧ l < i ∧ values i = values j + values l
    | .scale c j => j < i ∧ values i = MvPolynomial.C c * values j
    | .multiply j l => j < i ∧ l < i ∧ values i = values j * values l

/-- Count product gates in a finite prefix; additions and scalar multiples
are free, and a square is counted as one product gate. -/
def multiplicationPrefix {σ : Type*} (gates : ℕ → Gate σ) (n : ℕ) : ℕ :=
  ((Finset.range n).filter fun i => (gates i).isMultiply).card

end QuadraticCircuitTrace

end
end NormPower

namespace Definitions.Def_P06NormPowerDAG

abbrev F := NormPower.F
abbrev Poly := NormPower.Poly
abbrev Gate := NormPower.QuadraticCircuitTrace.Gate
noncomputable abbrev q := NormPower.q

/-- A finite, well-formed shared arithmetic DAG over the two polynomial
indeterminates. The underlying ring is ordinary `F₂[a,b]`, not a Boolean
quotient. -/
def P06NormPowerDAG (n : ℕ) (gates : ℕ → Gate (Fin 2))
    (values : ℕ → Poly) : Prop :=
  NormPower.QuadraticCircuitTrace.Valid n gates values

/-- The charged multiplication cost for a DAG prefix. -/
def multiplicationCount (gates : ℕ → Gate (Fin 2)) (n : ℕ) : ℕ :=
  NormPower.QuadraticCircuitTrace.multiplicationPrefix gates n

end Definitions.Def_P06NormPowerDAG


