-- Prove2me | Definitions.hex_ec.hex_19.Def_OAIQ842AE002
-- name    : OAIQ842AE002
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T01:15:47.69126+00:00
-- url     : https://prove2.me/theorems/ec1904cf-7cba-52fc-92d1-d8b4f7589946
-- title:
--   Definitions bundle OAIQ842AE002 of the split of OpenAI, The abc conjecture
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.ABC.Effective.log_radical_bound`, `OAI.NumberTheory.ABC.Effective.explicit_abc_bound`, `OAI.NumberTheory.ABC.Effective.strict_cutoff`, `OAI.NumberTheory.ABC.Effective.optimal_multiplier`, `OAI.NumberTheory.ABC.Effective.primrec_maximizers` and `OAI.NumberTheory.ABC.Effective.primrec_optimum`, carved from OpenAI's openai/math development (OpenAI, *The abc conjecture*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 1288 declarations of OpenAI's Lean: 1286 definitions, 1 inductive type or structure and 1 theorem. The definitions and types are `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_2519_1_10`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_2519_1_3`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_2519_1_7`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_2519_1_8`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_2610_1_1`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_2610_1_10`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_2610_1_11`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_2610_1_12`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_2610_1_13`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_2610_1_19`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_2610_1_6`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_2610_1_9`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_5147_1_0`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_5147_1_1`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_5147_1_19`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_5147_1_22`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_5147_1_23`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_5147_1_24`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_5147_1_28`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_5147_1_31`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_5147_1_49`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_5147_1_5`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_5147_1_6`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_5147_1_7`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_5147_1_8`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_851_1_1`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_851_1_11`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_851_1_16`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_851_1_17`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_851_1_23`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_851_1_3`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_851_1_53`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_851_1_7`, `OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_1642_1_0`, `OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_1642_1_1`, `OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_1642_1_7`, `OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_1790_1_0`, `OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_1790_1_1`, `OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_1790_1_11`, `OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_1790_1_14` and 1247 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `ABC_Effective_Assembly`, `ABC_Effective_Fold_BoxScales`, `ABC_Effective_Fold_CongruenceBridge`, `ABC_Effective_Fold_ElementaryMove`, `ABC_Effective_Fold_NetworkConstruction`, `ABC_Effective_Fold_PaddedPath`, `ABC_Effective_Fold_SimultaneousTransport`, `ABC_Effective_Line_ValuativeCriterion`, `ABC_Effective_Price_Budget`, `ABC_Polar_LinearFold`, `ABC_Polar_LinearLaplacian`, `ABC_Polar_LinearReduction`, `ABC_Polar_LinearSquare`, `ABC_Transport_ExpansionScheduleProof`, `ABC_Transport_HermiteHeight`, `Transcendence_Arith_Geometry_Transference`, `Transcendence_Arith_Scl_Simplex`, `Transcendence_Schanuel_TensorHeight_Powers`, `Transcendence_Tensor_Diagonal_DSLRealize`, `Transcendence_Tensor_Diagonal_DiskRouting`.
--
--   **Imports.** It imports no bundle or statement, only Mathlib.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ842AE004`, `OAIQ842AE005`, `OAIQ842AE006` and `OAIQ842AE007`.
-- source:
--   OpenAI, The abc conjecture, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.WithTop
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.MvPolynomial.Supported
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Monoid.ToMulBot
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Fin
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.PerfectPairing.Basic
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.Ideal.Basic
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.Rat
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Expand
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion

section
-- module Solutions.OAIQ842AE.ABC_Polar_LinearFold
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Folding from the square-free case

To achieve cap q, replace each variable by the sum of q−1 copies
and apply a retraction for the repeated matrix with cap two. Modulo
the squares of the copies, the sum itself has q-th power zero.
-/

namespace OAI.NumberTheory.ABC.Polar

/-- Largest ideal inside the kernel of an additive map. -/
def annihilator {R S : Type*} [CommSemiring R] [AddCommMonoid S]
    (L : R →+ S) : Ideal R where
  carrier := {x | ∀ y, L (x * y) = 0}
  zero_mem' y := by rw [zero_mul, map_zero]
  add_mem' := by
    intro x x' hx hx' y
    rw [add_mul, map_add, hx, hx', add_zero]
  smul_mem' := by
    intro r x hx y
    rw [smul_eq_mul, mul_comm r, mul_assoc, hx]

open MvPolynomial

end OAI.NumberTheory.ABC.Polar
end

section
-- module Solutions.OAIQ842AE.ABC_Polar_LinearLaplacian
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Koszul positivity

We work in what amounts to the *dual* Koszul complex for the column
linear forms, with a scalar function on the cube as a 0-form and
its gradient given by applying `down` for each column.
For a closed 1-form in homogeneous degree small compared to the
number of rows, we prove that vanishing of its Laplacian implies
that it is zero. We only need degree one of the complex, and carry
out the Laplacian calculation just on closed 1-forms.
-/

namespace OAI.NumberTheory.ABC.Polar.Cube
open Fintype

variable {I J : Type*} [Fintype I] [DecidableEq I]

variable (A : I → J → ℤ)

variable [Fintype J]

/-- Quadratic form corresponding to the commutator matrix at `s`. -/
noncomputable def Q (s : Finset I) (v : J → ℝ) : ℝ :=
  ∑ i, (if i ∈ s then (-1 : ℤ) else 1) • (∑ j, (A i j : ℝ) * v j) ^ 2

end OAI.NumberTheory.ABC.Polar.Cube
end

section
-- module Solutions.OAIQ842AE.ABC_Polar_LinearReduction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reduction of square-free solutions

For a fixed rational solution, clear denominators in the finitely
many polynomials `w(s)` and reduce modulo any prime not dividing
the denominator.
-/

namespace OAI.NumberTheory.ABC.Polar.Cube

open MvPolynomial

variable {I J : Type*} [Fintype I] [DecidableEq I] {A : I → J → ℤ} {D : ℕ}

-- Compare Transcendence.Groups.clear_poly_denoms_int (single polynomial case).
attribute [local instance] MvPolynomial.algebraMvPolynomial in
lemma clear {T : Type*} [Finite T] (w : T → MvPolynomial J ℚ) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ v : T → MvPolynomial J ℤ,
      (fun s ↦ map (algebraMap ℤ ℚ) (v s)) = (fun s ↦ C (d : ℚ) * w s) := by
  obtain ⟨⟨_, d, hd, rfl⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite
    ((nonZeroDivisors ℤ).map (C (σ := J))) w
  refine ⟨d, nonZeroDivisors.ne_zero hd, ?_⟩
  have hh (s) : ∃ b, map (algebraMap ℤ ℚ) b = C (d : ℚ) * w s := by
    obtain ⟨b, hb⟩ := h s
    change algebraMap _ _ b = C d • w s at hb
    rw [Algebra.smul_def, MvPolynomial.algebraMap_def, map_C] at hb
    exact ⟨b, hb⟩
  choose v hv using hh
  exact ⟨v, funext hv⟩

open Filter

end OAI.NumberTheory.ABC.Polar.Cube
end

section
-- module Solutions.OAIQ842AE.ABC_Polar_LinearSquare
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Retraction in the square-free case

Convert a solution of the cube recurrence into a linear retraction
with variable caps two.
-/

namespace OAI.NumberTheory.ABC.Polar.Cube

open MvPolynomial

noncomputable section

variable {I J K : Type*} [Fintype I] [CommRing K]

/-- Extend `w` from square-free indices by zero. -/
def val (w : Finset I → MvPolynomial J K) (m : I →₀ ℕ) : MvPolynomial J K :=
  if ∀ i, m i ≤ 1 then w m.support else 0

def extend (w : Finset I → MvPolynomial J K) :
    MvPolynomial I K →ₗ[K] MvPolynomial J K :=
  (basisMonomials I K).constr K (val w)

end

end OAI.NumberTheory.ABC.Polar.Cube
end

section
-- module Solutions.OAIQ842AE.Transcendence_Arith_Scl_Simplex
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Incremental sparse linear feasibility

A small dual-simplex engine for `scl`. We work homogeneously; for a finite
system with some strict inequalities, feasibility is equivalent by scaling
to feasibility replacing open zero bounds by one.
Row coefficients and infeasibility certificates are integers. The procedure
is an untrusted oracle; its certificates are turned into Lean proofs
separately.

## API

Open `OAI.NumberTheory.Transcendence.Arith.Scl`. The variables are `x[0]`, ..., `x[n-1]`,
ranging freely over the rationals or reals.

* Make a tableau `let t := Simplex.init n`.
* Assert constraints with `t := t.push rel form`. This doesn't yet check
  feasibility. `form` is a list of pairs `(variable index, coefficient)`,
  denoting a sum of terms. Variable indices must be less than `n`. A
  constraint is oriented `0 ≤ form` for `rel = .le` (similarly `.lt`, `.eq`).
* Use `t.repair pivotBudget`. If feasible, expect `some (.ok t')`,
  an updated tableau on the same system; can continue incrementally.
  If infeasible, expect `some (.error cert)`, a sparse certificate.
  `cert` is a list of pairs `(n + constraint index, coefficient)`.
  Constraint indices are 0-based, in order of assertion. Coefficients
  nonzero, positive except possibly for equations. The corresponding
  combination of constraints should be `0 < 0`. (Of course the user
  must produce the actual Lean proof in a separate step.)
  `none` means pivot budget would be exceeded.

## Implementation

Call the linear form of a constraint its slack variable. Each original
or slack variable has a nominal value (zero in general, one for strict
slacks). `Table.nonbasic` gives the nonbasic variables: the original
variables are linear forms on these (hence so are the slacks).
The current assignment sets the nonbasic variables to their nominal
values.

Repair picks the first violated constraint, computes its row on
nonbasic variables, and looks for a nonbasic variable which could
move in a feasible direction to restore this constraint. If there is
none we have a conflict: multiplying out the row gives our certificate.
Otherwise pivot, ignoring possible violation of other constraints
(which will be caught in subsequent iterations if still violated). The
sparse implementation has explicit rows only for the originals, and
keeps a conservative bitset of possibly violated constraints.

Intended for sparse, short forms in hundreds or maybe a few thousands
of variables; there's recursive code along lists of terms.
-/

meta section
namespace OAI.NumberTheory.Transcendence.Arith.Scl

namespace Simplex

@[inline] def sc (k : Int) (p : Nat × Int) :=
  if k == 1 then p else (p.1, k*p.2)

end Simplex
end OAI.NumberTheory.Transcendence.Arith.Scl
end
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Assembly
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Assembly

open ABC
open Real

/-! ## Multiplicity parameters -/

@[reducible] noncomputable def ec87256_851_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 196607999))

@[reducible] noncomputable def ec87256_851_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535))

@[reducible] noncomputable def ec87256_851_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec87256_851_1_11 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12799))

@[reducible] noncomputable def ec87256_851_1_16 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 196607))

@[reducible] noncomputable def ec87256_851_1_17 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 128849018879999999))

@[reducible] noncomputable def ec87256_851_1_23 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

@[reducible] noncomputable def ec87256_851_1_53 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

/-! ## Channels -/

variable {K : Type}
  [Field K]
  [NumberField K]

@[reducible] noncomputable def ec87256_2519_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4222124650653396664319999))

@[reducible] noncomputable def ec87256_2519_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 14))

@[reducible] noncomputable def ec87256_2519_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 327679999))

@[reducible] noncomputable def ec87256_2519_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 327679))

@[reducible] noncomputable def ec87256_2610_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec87256_2610_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec87256_2610_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12799))

@[reducible] noncomputable def ec87256_2610_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 393215))

@[reducible] noncomputable def ec87256_2610_1_11 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def ec87256_2610_1_12 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 257698037759993))

@[reducible] noncomputable def ec87256_2610_1_13 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

@[reducible] noncomputable def ec87256_2610_1_19 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535999999))

/-! ## Price data -/

variable {e A}

@[reducible] noncomputable def ec87256_5147_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

@[reducible] noncomputable def ec87256_5147_1_1 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec87256_5147_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 503316479999999))

@[reducible] noncomputable def ec87256_5147_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9895604649983999999231))

@[reducible] noncomputable def ec87256_5147_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 767))

@[reducible] noncomputable def ec87256_5147_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 767999))

@[reducible] noncomputable def ec87256_5147_1_19 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec87256_5147_1_22 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))

@[reducible] noncomputable def ec87256_5147_1_23 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec87256_5147_1_24 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))

@[reducible] noncomputable def ec87256_5147_1_28 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec87256_5147_1_31 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec87256_5147_1_49 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

end OAI.NumberTheory.ABC.Effective.Assembly
end
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Fold_BoxScales
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

namespace OAI.NumberTheory.ABC.Effective.Fold

@[reducible] noncomputable def ec42542_1180_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

@[reducible] noncomputable def ec42542_1180_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1151))

@[reducible] noncomputable def ec42542_1180_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 37673))

@[reducible] noncomputable def ec42542_1180_1_13 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 214) (instOfNatNat (nat_lit 214))

@[reducible] noncomputable def ec42542_1180_1_14 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 196) (instOfNatNat (nat_lit 196))

@[reducible] noncomputable def ec42542_1180_1_16 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec42542_1180_1_22 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec42542_1180_1_41 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec42542_1180_1_48 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec42542_1180_1_51 :
    Real :=
  @OfNat.ofNat Real (nat_lit 512) (@instOfNatAtLeastTwo Real (nat_lit 512) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 511) (instOfNatNat (nat_lit 511))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 510) (instOfNatNat (nat_lit 510))))))

@[reducible] noncomputable def ec42542_1180_1_82 :
    Real :=
  ec42542_1180_1_41 ec42542_1180_1_48 ec42542_1180_1_16

@[reducible] noncomputable def ec42542_1362_1_1 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec42542_1362_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12799999))

@[reducible] noncomputable def ec42542_1362_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 164926744166148339020799))

@[reducible] noncomputable def ec42542_1362_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12799))

@[reducible] noncomputable def ec42542_1362_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 8388607999987199))

@[reducible] noncomputable def ec42542_1362_1_21 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 214) (instOfNatNat (nat_lit 214))

@[reducible] noncomputable def ec42542_1362_1_23 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))

@[reducible] noncomputable def ec42542_1362_1_24 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec42542_1362_1_27 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec42542_1362_1_29 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))

@[reducible] noncomputable def ec42542_1362_1_31 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec42542_1362_1_43 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec42542_1362_1_62 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec42542_1362_1_71 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec42542_1362_1_108 :
    Real :=
  ec42542_1362_1_62 ec42542_1362_1_71 ec42542_1362_1_24

@[reducible] noncomputable def ec42542_1492_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3199))

@[reducible] noncomputable def ec42542_1492_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 209715199999999))

@[reducible] noncomputable def ec42542_1492_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 319999))

@[reducible] noncomputable def ec42542_1492_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4123168604159999315199))

@[reducible] noncomputable def ec42542_1492_1_7 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec42542_1492_1_14 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec42542_1492_1_15 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 214) (instOfNatNat (nat_lit 214))

@[reducible] noncomputable def ec42542_1492_1_16 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100))

@[reducible] noncomputable def ec42542_1492_1_20 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))

@[reducible] noncomputable def ec42542_1492_1_21 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))

@[reducible] noncomputable def ec42542_1492_1_25 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec42542_1492_1_42 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec42542_1492_1_50 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec42542_1492_1_78 :
    Real :=
  ec42542_1492_1_42 ec42542_1492_1_50 ec42542_1492_1_14

end OAI.NumberTheory.ABC.Effective.Fold
end
end

section
-- module Solutions.OAIQ842AE.ABC_Transport_HermiteHeight
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Height of Hermite transport

Each linear factor of a basis polynomial costs at most `2 + m + |t|` as a
multiplier on the absolute coefficients after any of the translations
needed for the samples. We just pay the product over the fewer than
`m * ν` factors; passing to row sums costs at most one more such exponential.
The resulting bound works simultaneously on arbitrarily many blocks
(with `|t|` replaced by an upper bound). In contrast to the direct
node-change matrix there are no denominators to account for.
-/

namespace OAI.NumberTheory.ABC.Transport.Hermite
open Polynomial

variable {m ν : ℕ}

def Bound (x : ℝ) (p : ℝ[X]) (B : ℝ) : Prop :=
  ∀ k : ℕ, |(taylor x p).coeff k| ≤ B

end OAI.NumberTheory.ABC.Transport.Hermite
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Fold_CongruenceBridge
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Congruence bridge for padded masks

For small masks `x` and `y` congruent modulo `ℓ^s`, write `x⁻¹ * y`
as a word with small shifts divisible by `ℓ` as in `IntegralWord`.
Each letter gives a Hermite move on a repeated box whose matrix
reduces to the identity. Conjugation by `IdTrip.rematch` removes the
node offsets and lets us compose the repairs using bounds on
individual shifts alone. This gives the padded version of the
congruence bridge in §9.
-/

noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Fold

open ABC Transport
open scoped Pointwise
open Real (log)
open Hermite

/-! ## Batching and composition -/

/-! ## The padded list -/

section

variable {L : ℝ}
  {m ν : ℕ}

@[reducible] noncomputable def ec83087_3436_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 6399))

@[reducible] noncomputable def ec83087_3436_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

@[reducible] noncomputable def ec83087_3436_1_4 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec83087_3436_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4194303999999))

@[reducible] noncomputable def ec83087_3436_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 82463372083199999743))

@[reducible] noncomputable def ec83087_3436_1_16 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100))

@[reducible] noncomputable def ec83087_3436_1_17 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec83087_3436_1_18 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))

@[reducible] noncomputable def ec83087_3436_1_19 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))

@[reducible] noncomputable def ec83087_3436_1_22 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec83087_3436_1_24 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec83087_3436_1_42 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec83087_3436_1_52 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec83087_3436_1_77 :
    Real :=
  ec83087_3436_1_42 ec83087_3436_1_52 ec83087_3436_1_22

@[reducible] noncomputable def ec83087_3744_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 19660799))

@[reducible] noncomputable def ec83087_3744_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec83087_3744_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12799))

@[reducible] noncomputable def ec83087_3744_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1572863999))

@[reducible] noncomputable def ec83087_3744_1_12 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec83087_3744_1_16 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1030792151039999999))

@[reducible] noncomputable def ec83087_3744_1_18 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec83087_3744_1_21 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

@[reducible] noncomputable def ec83087_3744_1_23 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 6399))

@[reducible] noncomputable def ec83087_3744_1_34 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 20) (instOfNatNat (nat_lit 20))

@[reducible] noncomputable def ec83087_3744_1_35 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))

@[reducible] noncomputable def ec83087_3744_1_39 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec83087_3744_1_48 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100))

@[reducible] noncomputable def ec83087_3744_1_53 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))

@[reducible] noncomputable def ec83087_3744_1_54 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

@[reducible] noncomputable def ec83087_3744_1_59 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec83087_3744_1_82 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec83087_3744_1_92 :
    Real :=
  ec83087_3744_1_18 ec83087_3744_1_54

@[reducible] noncomputable def ec83087_3744_1_187 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec83087_3744_1_258 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec83087_3744_1_268 :
    Real :=
  @OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))))

@[reducible] noncomputable def ec83087_3744_1_360 :
    Real :=
  ec83087_3744_1_187 ec83087_3744_1_258 ec83087_3744_1_39

@[reducible] noncomputable def ec83087_3808_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 24))

@[reducible] noncomputable def ec83087_3808_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1638399))

@[reducible] noncomputable def ec83087_3808_1_4 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def ec83087_3808_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 107371888639999999))

@[reducible] noncomputable def ec83087_3808_1_6 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec83087_3808_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 49))

@[reducible] noncomputable def ec83087_3808_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 163836499))

@[reducible] noncomputable def ec83087_3808_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2111017228173311998361599))

@[reducible] noncomputable def ec83087_3808_1_21 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 70) (instOfNatNat (nat_lit 70))

@[reducible] noncomputable def ec83087_3808_1_24 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100))

@[reducible] noncomputable def ec83087_3808_1_25 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec83087_3808_1_27 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))

@[reducible] noncomputable def ec83087_3808_1_29 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))

@[reducible] noncomputable def ec83087_3808_1_35 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec83087_3808_1_39 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec83087_3808_1_50 :
    Real → Real → Real :=
  @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid))

@[reducible] noncomputable def ec83087_3808_1_60 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec83087_3808_1_68 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec83087_3808_1_71 :
    Real :=
  @OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))))

@[reducible] noncomputable def ec83087_3808_1_112 :
    Real :=
  ec83087_3808_1_60 ec83087_3808_1_68 ec83087_3808_1_25

@[reducible] noncomputable def ec83087_4450_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec83087_4450_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec83087_4450_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 39321599))

@[reducible] noncomputable def ec83087_4450_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 425201762303999999))

@[reducible] noncomputable def ec83087_4450_1_10 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def ec83087_4450_1_11 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec83087_4450_1_15 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

@[reducible] noncomputable def ec83087_4450_1_19 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535))

@[reducible] noncomputable def ec83087_4450_1_22 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63305584560046079999999))

@[reducible] noncomputable def ec83087_4450_1_26 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12799))

@[reducible] noncomputable def ec83087_4450_1_27 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 96596656127999))

@[reducible] noncomputable def ec83087_4450_1_29 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 6553599))

@[reducible] noncomputable def ec83087_4450_1_30 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9830399))

@[reducible] noncomputable def ec83087_4450_1_32 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 483183820799))

@[reducible] noncomputable def ec83087_4450_1_37 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 648806399))

@[reducible] noncomputable def ec83087_4450_1_39 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 593))

@[reducible] noncomputable def ec83087_4450_1_46 :
    Nat → Real :=
  fun (ν : Nat) ↦ ec83087_4450_1_11 ν

@[reducible] noncomputable def ec83087_4450_1_54 :
    Nat → Real :=
  fun (m : Nat) ↦ ec83087_4450_1_11 m

@[reducible] noncomputable def ec83087_4450_1_55 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec83087_4450_1_57 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100))

@[reducible] noncomputable def ec83087_4450_1_58 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))

@[reducible] noncomputable def ec83087_4450_1_59 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))

@[reducible] noncomputable def ec83087_4450_1_62 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec83087_4450_1_66 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec83087_4450_1_68 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 101) (instOfNatNat (nat_lit 101))

@[reducible] noncomputable def ec83087_4450_1_70 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec83087_4450_1_77 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))

@[reducible] noncomputable def ec83087_4450_1_80 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))

@[reducible] noncomputable def ec83087_4450_1_89 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))

@[reducible] noncomputable def ec83087_4450_1_91 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec83087_4450_1_106 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec83087_4450_1_147 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec83087_4450_1_152 :
    Nat → Nat → Nat :=
  @HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)

@[reducible] noncomputable def ec83087_4450_1_180 :
    Real :=
  ec83087_4450_1_11 ec83087_4450_1_59

@[reducible] noncomputable def ec83087_4450_1_199 :
    Real → Real → Real :=
  @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid))

@[reducible] noncomputable def ec83087_4450_1_207 :
    Nat → Nat → Nat :=
  fun (m ν : Nat) ↦ ec83087_4450_1_152 m ν

@[reducible] noncomputable def ec83087_4450_1_303 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec83087_4450_1_306 :
    Nat → Nat → Real :=
  fun (m ν : Nat) ↦ ec83087_4450_1_11 (ec83087_4450_1_207 m ν)

@[reducible] noncomputable def ec83087_4450_1_362 :
    Nat → Nat → Real :=
  fun (m ν : Nat) ↦ ec83087_4450_1_147 (ec83087_4450_1_54 m) (ec83087_4450_1_46 ν)

@[reducible] noncomputable def ec83087_4450_1_402 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec83087_4450_1_403 :
    Real :=
  @OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec83087_4450_1_66 (@Nat.instNeZeroSucc ec83087_4450_1_62)))

@[reducible] noncomputable def ec83087_4450_1_405 :
    Real :=
  @OfNat.ofNat Real (nat_lit 12) (@instOfNatAtLeastTwo Real (nat_lit 12) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 11) (instOfNatNat (nat_lit 11))) (@Nat.instNeZeroSucc ec83087_4450_1_70)))

@[reducible] noncomputable def ec83087_4450_1_537 :
    Real :=
  ec83087_4450_1_303 ec83087_4450_1_402 ec83087_4450_1_70

@[reducible] noncomputable def ec83087_5475_1_0 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def ec83087_5475_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12799))

@[reducible] noncomputable def ec83087_5475_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 16775167999))

@[reducible] noncomputable def ec83087_5475_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 216146393834717183999974399))

@[reducible] noncomputable def ec83087_5475_1_5 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec83087_5475_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 25599))

@[reducible] noncomputable def ec83087_5475_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 10993774100479999999))

@[reducible] noncomputable def ec83087_5475_1_9 :
    Nat → Real :=
  fun (m : Nat) ↦ ec83087_5475_1_5 m

@[reducible] noncomputable def ec83087_5475_1_19 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))

@[reducible] noncomputable def ec83087_5475_1_21 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 20) (instOfNatNat (nat_lit 20))

@[reducible] noncomputable def ec83087_5475_1_24 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))

@[reducible] noncomputable def ec83087_5475_1_25 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec83087_5475_1_26 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))

@[reducible] noncomputable def ec83087_5475_1_27 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec83087_5475_1_28 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec83087_5475_1_38 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec83087_5475_1_54 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec83087_5475_1_70 :
    Real :=
  @OfNat.ofNat Real (nat_lit 12) (@instOfNatAtLeastTwo Real (nat_lit 12) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 11) (instOfNatNat (nat_lit 11))) (@Nat.instNeZeroSucc ec83087_5475_1_27)))

@[reducible] noncomputable def ec83087_5475_1_72 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec83087_5475_1_108 :
    Real :=
  ec83087_5475_1_54 ec83087_5475_1_72 ec83087_5475_1_27

@[reducible] noncomputable def ec83087_5746_1_0 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec83087_5746_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12799))

@[reducible] noncomputable def ec83087_5746_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 8219948929253375999974399))

@[reducible] noncomputable def ec83087_5746_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 639999))

@[reducible] noncomputable def ec83087_5746_1_6 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def ec83087_5746_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 637951999))

@[reducible] noncomputable def ec83087_5746_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 418088222719999999))

@[reducible] noncomputable def ec83087_5746_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 25599))

@[reducible] noncomputable def ec83087_5746_1_13 :
    Nat → Real :=
  fun (m : Nat) ↦ ec83087_5746_1_0 m

@[reducible] noncomputable def ec83087_5746_1_25 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 50) (instOfNatNat (nat_lit 50))

@[reducible] noncomputable def ec83087_5746_1_27 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))

@[reducible] noncomputable def ec83087_5746_1_28 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec83087_5746_1_29 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))

@[reducible] noncomputable def ec83087_5746_1_30 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))

@[reducible] noncomputable def ec83087_5746_1_31 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec83087_5746_1_34 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec83087_5746_1_36 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec83087_5746_1_47 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec83087_5746_1_56 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec83087_5746_1_67 :
    Real :=
  @OfNat.ofNat Real (nat_lit 12) (@instOfNatAtLeastTwo Real (nat_lit 12) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 11) (instOfNatNat (nat_lit 11))) (@Nat.instNeZeroSucc ec83087_5746_1_28)))

@[reducible] noncomputable def ec83087_5746_1_71 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec83087_5746_1_108 :
    Real :=
  ec83087_5746_1_56 ec83087_5746_1_71 ec83087_5746_1_28

@[reducible] noncomputable def ec83087_5791_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 799))

@[reducible] noncomputable def ec83087_5791_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 491519999))

@[reducible] noncomputable def ec83087_5791_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec83087_5791_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 29554872554618879999999))

@[reducible] noncomputable def ec83087_5791_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 11796479))

@[reducible] noncomputable def ec83087_5791_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 644264755199))

@[reducible] noncomputable def ec83087_5791_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 655359))

@[reducible] noncomputable def ec83087_5791_1_13 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 29553841762467839999999))

@[reducible] noncomputable def ec83087_5791_1_15 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4))

@[reducible] noncomputable def ec83087_5791_1_16 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2))

@[reducible] noncomputable def ec83087_5791_1_18 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 999))

@[reducible] noncomputable def ec83087_5791_1_20 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 299))

@[reducible] noncomputable def ec83087_5791_1_22 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 644245094399))

@[reducible] noncomputable def ec83087_5791_1_23 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1966079))

@[reducible] noncomputable def ec83087_5791_1_26 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 199))

@[reducible] noncomputable def ec83087_5791_1_28 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1352914698239999999))

@[reducible] noncomputable def ec83087_5791_1_30 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 13529146982399999999))

@[reducible] noncomputable def ec83087_5791_1_32 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 52428799))

@[reducible] noncomputable def ec83087_5791_1_33 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 149))

@[reducible] noncomputable def ec83087_5791_1_36 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 322122547199999999))

@[reducible] noncomputable def ec83087_5791_1_40 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 619315199))

@[reducible] noncomputable def ec83087_5791_1_41 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 165150719999))

@[reducible] noncomputable def ec83087_5791_1_43 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1931722751999))

@[reducible] noncomputable def ec83087_5791_1_44 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535))

@[reducible] noncomputable def ec83087_5791_1_48 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 589823))

@[reducible] noncomputable def ec83087_5791_1_49 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 85899345919999999))

@[reducible] noncomputable def ec83087_5791_1_50 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9830399))

@[reducible] noncomputable def ec83087_5791_1_51 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1352914698239999))

@[reducible] noncomputable def ec83087_5791_1_55 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 24))

@[reducible] noncomputable def ec83087_5791_1_56 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 45095583743999))

@[reducible] noncomputable def ec83087_5791_1_57 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3932159))

@[reducible] noncomputable def ec83087_5791_1_58 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

@[reducible] noncomputable def ec83087_5791_1_65 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 20643839999))

@[reducible] noncomputable def ec83087_5791_1_68 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 10823317585919999))

@[reducible] noncomputable def ec83087_5791_1_69 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 196607))

@[reducible] noncomputable def ec83087_5791_1_73 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 132930517711454207999))

@[reducible] noncomputable def ec83087_5791_1_74 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 644235263999))

@[reducible] noncomputable def ec83087_5791_1_76 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1329305177114542079999998))

@[reducible] noncomputable def ec83087_5791_1_82 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 157286399))

@[reducible] noncomputable def ec83087_5791_1_83 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12386303999))

@[reducible] noncomputable def ec83087_5791_1_89 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 131071999))

@[reducible] noncomputable def ec83087_5791_1_90 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 38399))

@[reducible] noncomputable def ec83087_5791_1_91 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 15))

@[reducible] noncomputable def ec83087_5791_1_92 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 593))

@[reducible] noncomputable def ec83087_5791_1_95 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9999))

@[reducible] noncomputable def ec83087_5791_1_96 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2064383999))

@[reducible] noncomputable def ec83087_5791_1_98 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1329305177114542079999999))

@[reducible] noncomputable def ec83087_5791_1_102 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec83087_5791_1_106 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 19660799))

@[reducible] noncomputable def ec83087_5791_1_108 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def ec83087_5791_1_110 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec83087_5791_1_113 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 45097156607999))

@[reducible] noncomputable def ec83087_5791_1_114 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

@[reducible] noncomputable def ec83087_5791_1_117 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 644254924799))

@[reducible] noncomputable def ec83087_5791_1_120 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 8117488189439999999))

@[reducible] noncomputable def ec83087_5791_1_127 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12799))

@[reducible] noncomputable def ec83087_5791_1_129 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def ec83087_5791_1_130 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 6553599))

@[reducible] noncomputable def ec83087_5791_1_131 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 108233175859199999999))

@[reducible] noncomputable def ec83087_5791_1_133 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2028358729727999))

@[reducible] noncomputable def ec83087_5791_1_139 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 405874409471999999))

@[reducible] noncomputable def ec83087_5791_1_144 :
    Nat → Real :=
  fun (m : Nat) ↦ ec83087_5791_1_110 m

@[reducible] noncomputable def ec83087_5791_1_149 :
    Int → Real :=
  fun (t : Int) ↦ @Int.cast Real Real.instIntCast t

@[reducible] noncomputable def ec83087_5791_1_154 :
    Nat → Real :=
  fun (ν : Nat) ↦ ec83087_5791_1_110 ν

@[reducible] noncomputable def ec83087_5791_1_163 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))

@[reducible] noncomputable def ec83087_5791_1_164 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec83087_5791_1_166 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec83087_5791_1_169 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec83087_5791_1_189 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 20) (instOfNatNat (nat_lit 20))

@[reducible] noncomputable def ec83087_5791_1_197 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec83087_5791_1_208 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))

@[reducible] noncomputable def ec83087_5791_1_218 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100))

@[reducible] noncomputable def ec83087_5791_1_222 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 150) (instOfNatNat (nat_lit 150))

@[reducible] noncomputable def ec83087_5791_1_250 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))

@[reducible] noncomputable def ec83087_5791_1_280 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec83087_5791_1_329 :
    Real → Real → Real :=
  @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd)

@[reducible] noncomputable def ec83087_5791_1_393 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec83087_5791_1_457 :
    Int → Real :=
  fun (t : Int) ↦ @abs Real Real.lattice Real.instAddGroup (ec83087_5791_1_149 t)

@[reducible] noncomputable def ec83087_5791_1_736 :
    Nat → Real → Real :=
  fun (ν : Nat) ↦ ec83087_5791_1_393 (ec83087_5791_1_154 ν)

@[reducible] noncomputable def ec83087_5791_1_955 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec83087_5791_1_1195 :
    Nat → Real :=
  fun (ν : Nat) ↦ ec83087_5791_1_736 ν ec83087_5791_1_280

@[reducible] noncomputable def ec83087_5791_1_1244 :
    Real :=
  @OfNat.ofNat Real (nat_lit 12) (@instOfNatAtLeastTwo Real (nat_lit 12) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 11) (instOfNatNat (nat_lit 11))) (@Nat.instNeZeroSucc ec83087_5791_1_169)))

@[reducible] noncomputable def ec83087_5791_1_1271 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec83087_5791_1_1525 :
    Nat → Real :=
  fun (m : Nat) ↦ ec83087_5791_1_393 ec83087_5791_1_1271 (ec83087_5791_1_144 m)

@[reducible] noncomputable def ec83087_5791_1_1654 :
    Real :=
  ec83087_5791_1_955 ec83087_5791_1_1271 ec83087_5791_1_169

@[reducible] noncomputable def ec83087_5791_1_1684 :
    Nat → Real → Real :=
  fun (m : Nat) ↦ ec83087_5791_1_393 (ec83087_5791_1_1525 m)

@[reducible] noncomputable def ec83087_5791_1_1772 :
    Nat → Nat → Real :=
  fun (m ν : Nat) ↦ ec83087_5791_1_1684 m (ec83087_5791_1_154 ν)

@[reducible] noncomputable def ec83087_5791_1_1816 :
    Nat → Real :=
  fun (m : Nat) ↦ ec83087_5791_1_1684 m ec83087_5791_1_280

@[reducible] noncomputable def ec83087_5791_1_2055 :
    Nat → Nat → Real :=
  fun (m ν : Nat) ↦ ec83087_5791_1_736 ν (ec83087_5791_1_1816 m)

@[reducible] noncomputable def ec83087_5850_1_1 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec83087_5850_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 511))

@[reducible] noncomputable def ec83087_5850_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 5119))

@[reducible] noncomputable def ec83087_5850_1_5 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def ec83087_5850_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65970697666559994879))

@[reducible] noncomputable def ec83087_5850_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3355443199999))

@[reducible] noncomputable def ec83087_5850_1_21 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 70) (instOfNatNat (nat_lit 70))

@[reducible] noncomputable def ec83087_5850_1_22 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))

@[reducible] noncomputable def ec83087_5850_1_23 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec83087_5850_1_27 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))

@[reducible] noncomputable def ec83087_5850_1_29 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))

@[reducible] noncomputable def ec83087_5850_1_30 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))

@[reducible] noncomputable def ec83087_5850_1_31 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec83087_5850_1_37 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec83087_5850_1_46 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec83087_5850_1_57 :
    Real → Real → Real :=
  @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid))

@[reducible] noncomputable def ec83087_5850_1_62 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec83087_5850_1_66 :
    Real → Real :=
  ec83087_5850_1_46 ec83087_5850_1_37

@[reducible] noncomputable def ec83087_5850_1_69 :
    Real → Real :=
  ec83087_5850_1_57 ec83087_5850_1_37

@[reducible] noncomputable def ec83087_5850_1_80 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec83087_5850_1_124 :
    Real :=
  ec83087_5850_1_62 ec83087_5850_1_80 ec83087_5850_1_23

@[reducible] noncomputable def ec83087_6347_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 499))

@[reducible] noncomputable def ec83087_6347_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3199))

@[reducible] noncomputable def ec83087_6347_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 953599))

@[reducible] noncomputable def ec83087_6347_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec83087_6347_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 393215))

@[reducible] noncomputable def ec83087_6347_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 98303999999))

@[reducible] noncomputable def ec83087_6347_1_11 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec83087_6347_1_12 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 327679999999))

@[reducible] noncomputable def ec83087_6347_1_14 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec83087_6347_1_16 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

@[reducible] noncomputable def ec83087_6347_1_19 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 393215999))

@[reducible] noncomputable def ec83087_6347_1_20 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 257698037759999999))

@[reducible] noncomputable def ec83087_6347_1_22 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9830399))

@[reducible] noncomputable def ec83087_6347_1_23 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535))

@[reducible] noncomputable def ec83087_6347_1_25 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 19660799))

@[reducible] noncomputable def ec83087_6347_1_26 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 25769803775999))

@[reducible] noncomputable def ec83087_6347_1_29 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12799))

@[reducible] noncomputable def ec83087_6347_1_31 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 299))

@[reducible] noncomputable def ec83087_6347_1_33 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 196607999999))

@[reducible] noncomputable def ec83087_6347_1_35 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3))

@[reducible] noncomputable def ec83087_6347_1_38 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 49))

@[reducible] noncomputable def ec83087_6347_1_51 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))

@[reducible] noncomputable def ec83087_6347_1_58 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec83087_6347_1_61 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec83087_6347_1_68 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 20) (instOfNatNat (nat_lit 20))

@[reducible] noncomputable def ec83087_6347_1_70 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))

@[reducible] noncomputable def ec83087_6347_1_79 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec83087_6347_1_106 :
    Real → Real → Real :=
  @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd)

@[reducible] noncomputable def ec83087_6347_1_235 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec83087_6347_1_323 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec83087_6347_1_557 :
    Real :=
  ec83087_6347_1_235 ec83087_6347_1_323 ec83087_6347_1_61

@[reducible] noncomputable def ec83087_6711_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec83087_6711_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9830399))

@[reducible] noncomputable def ec83087_6711_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec83087_6711_1_12 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12799))

@[reducible] noncomputable def ec83087_6711_1_13 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 98303999999))

@[reducible] noncomputable def ec83087_6711_1_14 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

@[reducible] noncomputable def ec83087_6711_1_17 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec83087_6711_1_20 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 49))

@[reducible] noncomputable def ec83087_6711_1_22 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 11796479999))

@[reducible] noncomputable def ec83087_6711_1_34 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec83087_6711_1_43 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec83087_6711_1_49 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))

@[reducible] noncomputable def ec83087_6711_1_50 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))

@[reducible] noncomputable def ec83087_6711_1_51 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))

@[reducible] noncomputable def ec83087_6711_1_52 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 150) (instOfNatNat (nat_lit 150))

@[reducible] noncomputable def ec83087_6711_1_55 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec83087_6711_1_76 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec83087_6711_1_172 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec83087_6711_1_235 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec83087_6711_1_344 :
    Real :=
  ec83087_6711_1_172 ec83087_6711_1_235 ec83087_6711_1_34

@[reducible] noncomputable def ec83087_6711_1g1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 655359999999))

@[reducible] noncomputable def ec83087_6711_1g1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec83087_6711_1g1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 999))

@[reducible] noncomputable def ec83087_6711_1g1_11 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12799))

@[reducible] noncomputable def ec83087_6711_1g1_12 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 98303999999))

@[reducible] noncomputable def ec83087_6711_1g1_13 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def ec83087_6711_1g1_17 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec83087_6711_1g1_18 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9830399))

@[reducible] noncomputable def ec83087_6711_1g1_19 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 511999))

@[reducible] noncomputable def ec83087_6711_1g1_21 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def ec83087_6711_1g1_23 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec83087_6711_1g1_29 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

@[reducible] noncomputable def ec83087_6711_1g1_30 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 49))

@[reducible] noncomputable def ec83087_6711_1g1_31 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 201326591999999))

@[reducible] noncomputable def ec83087_6711_1g1_34 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 25599))

@[reducible] noncomputable def ec83087_6711_1g1_44 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec83087_6711_1g1_47 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec83087_6711_1g1_57 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))

@[reducible] noncomputable def ec83087_6711_1g1_61 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))

@[reducible] noncomputable def ec83087_6711_1g1_65 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 70) (instOfNatNat (nat_lit 70))

@[reducible] noncomputable def ec83087_6711_1g1_68 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 50) (instOfNatNat (nat_lit 50))

@[reducible] noncomputable def ec83087_6711_1g1_76 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec83087_6711_1g1_106 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec83087_6711_1g1_112 :
    Real → Real → Real :=
  @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd)

@[reducible] noncomputable def ec83087_6711_1g1_229 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec83087_6711_1g1_254 :
    Real → Real :=
  ec83087_6711_1g1_106 ec83087_6711_1g1_76

@[reducible] noncomputable def ec83087_6711_1g1_286 :
    Real → Real :=
  @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) ec83087_6711_1g1_76

@[reducible] noncomputable def ec83087_6711_1g1_333 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec83087_6711_1g1_509 :
    Real :=
  ec83087_6711_1g1_229 ec83087_6711_1g1_333 ec83087_6711_1g1_44

end

@[reducible] noncomputable def ec83087_7351_1g2_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4))

@[reducible] noncomputable def ec83087_7351_1g2_8 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def ec83087_7351_1g2_11 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

@[reducible] noncomputable def ec83087_7351_1g2_12 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec83087_7351_1g2_15 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12799))

@[reducible] noncomputable def ec83087_7351_1g2_19 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec83087_7351_1g2_28 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec83087_7351_1g2_41 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))

@[reducible] noncomputable def ec83087_7351_1g2_46 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec83087_7351_1g2_185 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec83087_7351_1g2_194 :
    Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec83087_7351_1g2_46

@[reducible] noncomputable def ec83087_7351_1g2_224 :
    Real → Real :=
  @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) ec83087_7351_1g2_46

@[reducible] noncomputable def ec83087_7351_1g2_237 :
    Real :=
  @OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))

@[reducible] noncomputable def ec83087_7351_1g2_240 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec83087_7351_1g2_251 :
    Real :=
  ec83087_7351_1g2_8 ec83087_7351_1g2_237

@[reducible] noncomputable def ec83087_7351_1g2_312 :
    Real :=
  ec83087_7351_1g2_224 ec83087_7351_1g2_237

@[reducible] noncomputable def ec83087_7351_1g2_314 :
    Real :=
  ec83087_7351_1g2_194 ec83087_7351_1g2_251

@[reducible] noncomputable def ec83087_7351_1g2_319 :
    Real :=
  ec83087_7351_1g2_185 ec83087_7351_1g2_240 ec83087_7351_1g2_28

@[reducible] noncomputable def ec83087_7351_1g4_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 167772159999999))

@[reducible] noncomputable def ec83087_7351_1g4_1 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec83087_7351_1g4_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3199))

@[reducible] noncomputable def ec83087_7351_1g4_5 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def ec83087_7351_1g4_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255999))

@[reducible] noncomputable def ec83087_7351_1g4_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3298534883327999967999))

@[reducible] noncomputable def ec83087_7351_1g4_16 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec83087_7351_1g4_20 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))

@[reducible] noncomputable def ec83087_7351_1g4_21 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))

@[reducible] noncomputable def ec83087_7351_1g4_25 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))

@[reducible] noncomputable def ec83087_7351_1g4_26 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))

@[reducible] noncomputable def ec83087_7351_1g4_27 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec83087_7351_1g4_31 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec83087_7351_1g4_35 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec83087_7351_1g4_51 :
    Real → Real → Real :=
  @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid))

@[reducible] noncomputable def ec83087_7351_1g4_57 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec83087_7351_1g4_60 :
    Real → Real :=
  ec83087_7351_1g4_35 ec83087_7351_1g4_31

@[reducible] noncomputable def ec83087_7351_1g4_64 :
    Real → Real :=
  ec83087_7351_1g4_51 ec83087_7351_1g4_31

@[reducible] noncomputable def ec83087_7351_1g4_68 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec83087_7351_1g4_109 :
    Real :=
  ec83087_7351_1g4_57 ec83087_7351_1g4_68 ec83087_7351_1g4_16

@[reducible] noncomputable def ec83087_7351_1g5_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 747519))

@[reducible] noncomputable def ec83087_7351_1g5_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 489894707199999))

@[reducible] noncomputable def ec83087_7351_1g5_2 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec83087_7351_1g5_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9631721859317759999231))

@[reducible] noncomputable def ec83087_7351_1g5_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

@[reducible] noncomputable def ec83087_7351_1g5_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 767))

@[reducible] noncomputable def ec83087_7351_1g5_23 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))

@[reducible] noncomputable def ec83087_7351_1g5_24 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec83087_7351_1g5_25 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec83087_7351_1g5_27 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))

@[reducible] noncomputable def ec83087_7351_1g5_28 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))

@[reducible] noncomputable def ec83087_7351_1g5_30 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec83087_7351_1g5_31 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec83087_7351_1g5_35 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec83087_7351_1g5_52 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec83087_7351_1g5_61 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec83087_7351_1g5_98 :
    Real :=
  ec83087_7351_1g5_52 ec83087_7351_1g5_61 ec83087_7351_1g5_25

@[reducible] noncomputable def ec83087_7667_1_0 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def ec83087_7667_1_1 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec83087_7667_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 13107199999))

@[reducible] noncomputable def ec83087_7667_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 257698037759999999))

@[reducible] noncomputable def ec83087_7667_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 19))

@[reducible] noncomputable def ec83087_7667_1_14 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec83087_7667_1_15 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 50) (instOfNatNat (nat_lit 50))

@[reducible] noncomputable def ec83087_7667_1_17 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 70) (instOfNatNat (nat_lit 70))

@[reducible] noncomputable def ec83087_7667_1_19 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))

@[reducible] noncomputable def ec83087_7667_1_22 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))

@[reducible] noncomputable def ec83087_7667_1_23 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec83087_7667_1_41 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec83087_7667_1_45 :
    Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec83087_7667_1_23

@[reducible] noncomputable def ec83087_7667_1_47 :
    Real → Real :=
  @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) ec83087_7667_1_23

@[reducible] noncomputable def ec83087_7667_1_51 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec83087_7667_1_87 :
    Real :=
  ec83087_7667_1_41 ec83087_7667_1_51 ec83087_7667_1_14

end OAI.NumberTheory.ABC.Effective.Fold
end
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Fold_ElementaryMove
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The folded elementary move

Our padding approach to §9 is described at `Fold.Encoding`. Here we
show that the foldable-ride requirement with that encoding permits elementary
moves (`Pad.canMove`).
-/

noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Fold.Pad
open ABC.Transport
open Hermite Real

variable {L : ℝ}
  {σ : ℝ}
  {m ν : ℕ}

@[reducible] noncomputable def ec70722_1642_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12799))

@[reducible] noncomputable def ec70722_1642_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1664639999))

@[reducible] noncomputable def ec70722_1642_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 25599))

@[reducible] noncomputable def ec70722_1790_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 21474836479))

@[reducible] noncomputable def ec70722_1790_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

@[reducible] noncomputable def ec70722_1790_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec70722_1790_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 838860799))

@[reducible] noncomputable def ec70722_1790_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 838886399))

@[reducible] noncomputable def ec70722_1790_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec70722_1790_1_11 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 838873599))

@[reducible] noncomputable def ec70722_1790_1_14 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 358399))

@[reducible] noncomputable def ec70722_1790_1_15 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3276819))

@[reducible] noncomputable def ec70722_1790_1_20 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 655359))

@[reducible] noncomputable def ec70722_1790_1_21 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 42949672959))

@[reducible] noncomputable def ec70722_1790_1_23 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 48640844799))

@[reducible] noncomputable def ec70722_1790_1_25 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12799))

@[reducible] noncomputable def ec70722_1790_1_26 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 327679))

@[reducible] noncomputable def ec70722_1790_1_28 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def ec70722_1790_1_35 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 24438363914239))

@[reducible] noncomputable def ec70722_1790_1_38 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 6399))

@[reducible] noncomputable def ec70722_3027_1_2 :
    [AddGroup Real] → Real → Real :=
  @abs Real Real.lattice

@[reducible] noncomputable def ec70722_3027_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec70722_3027_1_6 :
    AddGroup Real :=
  @AddCommGroup.toAddGroup Real Real.instAddCommGroup

@[reducible] noncomputable def ec70722_3027_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec70722_3027_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12799))

@[reducible] noncomputable def ec70722_3027_1_11 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def ec70722_3027_1_16 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1844674407370955161529))

@[reducible] noncomputable def ec70722_3027_1_19 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec70722_3027_1_21 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

@[reducible] noncomputable def ec70722_3027_1_22 :
    AddGroupWithOne Real :=
  @Ring.toAddGroupWithOne Real Real.instRing

@[reducible] noncomputable def ec70722_3027_1_23 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 6399))

@[reducible] noncomputable def ec70722_3027_1_30 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec70722_3027_1_32 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec70722_3027_1_34 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec70722_3027_1_60 :
    Real → Real :=
  @ec70722_3027_1_2 ec70722_3027_1_6

@[reducible] noncomputable def ec70722_3027_1_62 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec70722_3027_1_176 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec70722_3027_1_252 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec70722_3027_1_388 :
    Real :=
  ec70722_3027_1_176 ec70722_3027_1_252 ec70722_3027_1_32

@[reducible] noncomputable def ec70722_3156_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 895))

@[reducible] noncomputable def ec70722_3156_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1279))

@[reducible] noncomputable def ec70722_3156_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4249))

@[reducible] noncomputable def ec70722_3156_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127))

@[reducible] noncomputable def ec70722_3156_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4))

@[reducible] noncomputable def ec70722_3156_1_12 :
    [Pow Real Nat] → HPow Real Nat Real :=
  @instHPow Real Nat

@[reducible] noncomputable def ec70722_3156_1_15 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4217))

@[reducible] noncomputable def ec70722_3156_1_16 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3))

@[reducible] noncomputable def ec70722_3156_1_18 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 29493))

@[reducible] noncomputable def ec70722_3156_1_19 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

@[reducible] noncomputable def ec70722_3156_1_21 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 15))

@[reducible] noncomputable def ec70722_3156_1_25 :
    [self : HPow Real Nat Real] → Real → Nat → Real :=
  @HPow.hPow Real Nat Real

@[reducible] noncomputable def ec70722_3156_1_30 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec70722_3156_1_35 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec70722_3156_1_41 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec70722_3156_1_56 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec70722_3156_1_60 :
    Real → Real → Real :=
  @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd)

@[reducible] noncomputable def ec70722_3156_1_150 :
    Real → Nat → Real :=
  @ec70722_3156_1_25 (@ec70722_3156_1_12 (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec70722_3156_1_212 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec70722_3156_1_354 :
    Real :=
  ec70722_3156_1_150 ec70722_3156_1_212 ec70722_3156_1_30

@[reducible] noncomputable def ec70722_5296_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3199))

@[reducible] noncomputable def ec70722_5296_1_2 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec70722_5296_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 106233))

@[reducible] noncomputable def ec70722_5296_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 7))

@[reducible] noncomputable def ec70722_5296_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63685))

@[reducible] noncomputable def ec70722_5296_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def ec70722_5296_1_12 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1919))

@[reducible] noncomputable def ec70722_5296_1_13 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

@[reducible] noncomputable def ec70722_5296_1_25 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))

@[reducible] noncomputable def ec70722_5296_1_32 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 600) (instOfNatNat (nat_lit 600))

@[reducible] noncomputable def ec70722_5296_1_36 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 570) (instOfNatNat (nat_lit 570))

@[reducible] noncomputable def ec70722_5296_1_37 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec70722_5296_1_40 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec70722_5296_1_46 :
    Real → Real → Real :=
  @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd)

@[reducible] noncomputable def ec70722_5296_1_85 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec70722_5296_1_127 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec70722_5296_1_201 :
    Real :=
  ec70722_5296_1_85 ec70722_5296_1_127 ec70722_5296_1_37

@[reducible] noncomputable def ec70722_5424_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 639))

@[reducible] noncomputable def ec70722_5424_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

@[reducible] noncomputable def ec70722_5424_1_5 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec70722_5424_1_6 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def ec70722_5424_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 21185))

@[reducible] noncomputable def ec70722_5424_1_16 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec70722_5424_1_18 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 40) (instOfNatNat (nat_lit 40))

@[reducible] noncomputable def ec70722_5424_1_20 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 50) (instOfNatNat (nat_lit 50))

@[reducible] noncomputable def ec70722_5424_1_23 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec70722_5424_1_43 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec70722_5424_1_48 :
    Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec70722_5424_1_23

@[reducible] noncomputable def ec70722_5424_1_50 :
    Real → Real :=
  @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) ec70722_5424_1_23

@[reducible] noncomputable def ec70722_5424_1_58 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec70722_5424_1_100 :
    Real :=
  ec70722_5424_1_43 ec70722_5424_1_58 ec70722_5424_1_16

@[reducible] noncomputable def ec70722_6765_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 383))

@[reducible] noncomputable def ec70722_6765_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 10569749))

@[reducible] noncomputable def ec70722_6765_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 318335))

@[reducible] noncomputable def ec70722_6765_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127))

@[reducible] noncomputable def ec70722_6765_1_7 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec70722_6765_1_17 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 510) (instOfNatNat (nat_lit 510))

@[reducible] noncomputable def ec70722_6765_1_18 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec70722_6765_1_21 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec70722_6765_1_22 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec70722_6765_1_23 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec70722_6765_1_30 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec70722_6765_1_41 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec70722_6765_1_55 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec70722_6765_1_80 :
    Real :=
  ec70722_6765_1_41 ec70722_6765_1_55 ec70722_6765_1_18

end OAI.NumberTheory.ABC.Effective.Fold.Pad
end
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Fold_PaddedPath
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# From a folded path to a transport on the pad

Match each block of pads to its right translate by a small mask.
A repair modulo `ℓ^s` connects this translate to the encoded list.
Centrality lets us use the same match at the other end of the path,
after repairing the small translation for `ℓ`.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Fold

open ABC Transport Real

variable {L : ℝ}

@[reducible] noncomputable def ec4237_2497_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 294911999999))

@[reducible] noncomputable def ec4237_2497_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1572863))

@[reducible] noncomputable def ec4237_2497_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 196607999))

@[reducible] noncomputable def ec4237_2497_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec4237_2497_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1030792151039999))

@[reducible] noncomputable def ec4237_2497_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 131071999999))

@[reducible] noncomputable def ec4237_2497_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12799))

@[reducible] noncomputable def ec4237_2497_1_12 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec4237_2497_1_15 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec4237_2497_1_16 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 128849018879999999))

@[reducible] noncomputable def ec4237_2497_1_17 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3))

@[reducible] noncomputable def ec4237_2497_1_21 :
    [Pow Real Nat] → HPow Real Nat Real :=
  @instHPow Real Nat

@[reducible] noncomputable def ec4237_2497_1_24 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

@[reducible] noncomputable def ec4237_2497_1_25 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 49))

@[reducible] noncomputable def ec4237_2497_1_27 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 199))

@[reducible] noncomputable def ec4237_2497_1_28 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 449))

@[reducible] noncomputable def ec4237_2497_1_32 :
    [self : HPow Real Nat Real] → Real → Nat → Real :=
  @HPow.hPow Real Nat Real

@[reducible] noncomputable def ec4237_2497_1_42 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec4237_2497_1_44 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))

@[reducible] noncomputable def ec4237_2497_1_47 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))

@[reducible] noncomputable def ec4237_2497_1_50 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))

@[reducible] noncomputable def ec4237_2497_1_53 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec4237_2497_1_67 :
    Real → Real → Real :=
  @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd)

@[reducible] noncomputable def ec4237_2497_1_169 :
    Real → Nat → Real :=
  @ec4237_2497_1_32 (@ec4237_2497_1_21 (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec4237_2497_1_233 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec4237_2497_1_359 :
    Real :=
  ec4237_2497_1_169 ec4237_2497_1_233 ec4237_2497_1_42

end OAI.NumberTheory.ABC.Effective.Fold
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Fold_NetworkConstruction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.NumberTheory.ABC.Effective.Fold

open ABC Transport Real

namespace Plan

noncomputable section

@[reducible] noncomputable def ec41470_1924_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec41470_1924_1_3 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def ec41470_1924_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def ec41470_1924_1_6 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

@[reducible] noncomputable def ec41470_1924_1_9 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec41470_1924_1_11 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec41470_1924_1_14 :
    Real → Real → Real :=
  @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid))

@[reducible] noncomputable def ec41470_1924_1_35 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec41470_1924_1_6 (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec41470_1924_1_36 :
    Real :=
  @OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc ec41470_1924_1_6)))

@[reducible] noncomputable def ec41470_1924_1_37 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec41470_1924_1_43 :
    Real :=
  ec41470_1924_1_3 ec41470_1924_1_35

@[reducible] noncomputable def ec41470_2000_1_0 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec41470_2000_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 511))

@[reducible] noncomputable def ec41470_2000_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 511999))

@[reducible] noncomputable def ec41470_2000_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 6597069766645933668351))

@[reducible] noncomputable def ec41470_2000_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 335544319999487))

@[reducible] noncomputable def ec41470_2000_1_22 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))

@[reducible] noncomputable def ec41470_2000_1_23 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec41470_2000_1_26 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec41470_2000_1_27 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec41470_2000_1_30 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))

@[reducible] noncomputable def ec41470_2000_1_34 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec41470_2000_1_46 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec41470_2000_1_62 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec41470_2000_1_74 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec41470_2000_1_104 :
    Real :=
  ec41470_2000_1_62 ec41470_2000_1_74 ec41470_2000_1_27

@[reducible] noncomputable def ec41470_2444_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3199))

@[reducible] noncomputable def ec41470_2444_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 19199))

@[reducible] noncomputable def ec41470_2444_1_10 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec41470_2444_1_11 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 214) (instOfNatNat (nat_lit 214))

@[reducible] noncomputable def ec41470_2444_1_14 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 220) (instOfNatNat (nat_lit 220))

@[reducible] noncomputable def ec41470_2444_1_18 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec41470_2444_1_33 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec41470_2444_1_43 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec41470_2444_1_70 :
    Real :=
  ec41470_2444_1_33 ec41470_2444_1_43 ec41470_2444_1_10

@[reducible] noncomputable def ec41470_3400_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 7))

@[reducible] noncomputable def ec41470_3400_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 22439526399))

@[reducible] noncomputable def ec41470_3400_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec41470_3400_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 87654399))

@[reducible] noncomputable def ec41470_3400_1_14 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec41470_3400_1_15 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 342399))

@[reducible] noncomputable def ec41470_3400_1_18 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 91086))

@[reducible] noncomputable def ec41470_3400_1_19 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 419430399))

@[reducible] noncomputable def ec41470_3400_1_20 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def ec41470_3400_1_21 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec41470_3400_1_23 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 275199))

@[reducible] noncomputable def ec41470_3400_1_25 :
    Real → Real → Prop :=
  @LE.le Real Real.instLE

@[reducible] noncomputable def ec41470_3400_1_26 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

@[reducible] noncomputable def ec41470_3400_1_27 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 26470742438707199999999))

@[reducible] noncomputable def ec41470_3400_1_30 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 44879052799))

@[reducible] noncomputable def ec41470_3400_1_32 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3199))

@[reducible] noncomputable def ec41470_3400_1_34 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 40391147519999))

@[reducible] noncomputable def ec41470_3400_1_35 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 13235371219353599999999))

@[reducible] noncomputable def ec41470_3400_1_37 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12799))

@[reducible] noncomputable def ec41470_3400_1_40 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 20195573759999))

@[reducible] noncomputable def ec41470_3400_1_45 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 6285002))

@[reducible] noncomputable def ec41470_3400_1_51 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 10749))

@[reducible] noncomputable def ec41470_3400_1_52 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2748799))

@[reducible] noncomputable def ec41470_3400_1_77 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 214) (instOfNatNat (nat_lit 214))

@[reducible] noncomputable def ec41470_3400_1_83 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))

@[reducible] noncomputable def ec41470_3400_1_84 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100))

@[reducible] noncomputable def ec41470_3400_1_91 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec41470_3400_1_94 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec41470_3400_1_103 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec41470_3400_1_113 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))

@[reducible] noncomputable def ec41470_3400_1_118 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))

@[reducible] noncomputable def ec41470_3400_1_129 :
    Real :=
  @OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)

@[reducible] noncomputable def ec41470_3400_1_140 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec41470_3400_1_174 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec41470_3400_1_236 :
    Real → Real → Real :=
  @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid))

@[reducible] noncomputable def ec41470_3400_1_355 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec41470_3400_1_378 :
    Real → Real :=
  ec41470_3400_1_174 ec41470_3400_1_140

@[reducible] noncomputable def ec41470_3400_1_424 :
    Real → Real :=
  ec41470_3400_1_236 ec41470_3400_1_140

@[reducible] noncomputable def ec41470_3400_1_477 :
    Real :=
  @OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (@Nat.instNeZeroSucc ec41470_3400_1_113)))

@[reducible] noncomputable def ec41470_3400_1_484 :
    Real :=
  @OfNat.ofNat Real (nat_lit 6) (@instOfNatAtLeastTwo Real (nat_lit 6) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))))

@[reducible] noncomputable def ec41470_3400_1_486 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec41470_3400_1_512 :
    Real :=
  ec41470_3400_1_20 ec41470_3400_1_484

@[reducible] noncomputable def ec41470_3400_1_702 :
    Real :=
  ec41470_3400_1_355 ec41470_3400_1_486 ec41470_3400_1_103

@[reducible] noncomputable def ec41470_3400_1g1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 13161841379246079999999))

@[reducible] noncomputable def ec41470_3400_1g1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 22439526399))

@[reducible] noncomputable def ec41470_3400_1g1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec41470_3400_1g1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 40166752255999))

@[reducible] noncomputable def ec41470_3400_1g1_12 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec41470_3400_1g1_15 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 91086))

@[reducible] noncomputable def ec41470_3400_1g1_16 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1333788671999999))

@[reducible] noncomputable def ec41470_3400_1g1_17 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 419430399))

@[reducible] noncomputable def ec41470_3400_1g1_18 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def ec41470_3400_1g1_19 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec41470_3400_1g1_21 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 275199))

@[reducible] noncomputable def ec41470_3400_1g1_22 :
    Real → Real → Prop :=
  @LE.le Real Real.instLE

@[reducible] noncomputable def ec41470_3400_1g1_23 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2035199))

@[reducible] noncomputable def ec41470_3400_1g1_24 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

@[reducible] noncomputable def ec41470_3400_1g1_25 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 20083376127999))

@[reducible] noncomputable def ec41470_3400_1g1_27 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 44879052799))

@[reducible] noncomputable def ec41470_3400_1g1_28 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 26323682758492159999999))

@[reducible] noncomputable def ec41470_3400_1g1_30 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3199))

@[reducible] noncomputable def ec41470_3400_1g1_32 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2559))

@[reducible] noncomputable def ec41470_3400_1g1_34 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12699359300812799989759))

@[reducible] noncomputable def ec41470_3400_1g1_35 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12799))

@[reducible] noncomputable def ec41470_3400_1g1_41 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 645922815999999))

@[reducible] noncomputable def ec41470_3400_1g1_42 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 26223352322457599989759))

@[reducible] noncomputable def ec41470_3400_1g1_43 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 6285002))

@[reducible] noncomputable def ec41470_3400_1g1_44 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 985599))

@[reducible] noncomputable def ec41470_3400_1g1_49 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 10749))

@[reducible] noncomputable def ec41470_3400_1g1_50 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2748799))

@[reducible] noncomputable def ec41470_3400_1g1_73 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))

@[reducible] noncomputable def ec41470_3400_1g1_82 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec41470_3400_1g1_83 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 995) (instOfNatNat (nat_lit 995))

@[reducible] noncomputable def ec41470_3400_1g1_86 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))

@[reducible] noncomputable def ec41470_3400_1g1_89 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100))

@[reducible] noncomputable def ec41470_3400_1g1_90 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec41470_3400_1g1_101 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 610) (instOfNatNat (nat_lit 610))

@[reducible] noncomputable def ec41470_3400_1g1_103 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec41470_3400_1g1_105 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 214) (instOfNatNat (nat_lit 214))

@[reducible] noncomputable def ec41470_3400_1g1_107 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))

@[reducible] noncomputable def ec41470_3400_1g1_108 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))

@[reducible] noncomputable def ec41470_3400_1g1_124 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec41470_3400_1g1_153 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec41470_3400_1g1_227 :
    Real → Real → Real :=
  @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid))

@[reducible] noncomputable def ec41470_3400_1g1_291 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec41470_3400_1g1_311 :
    Real → Real :=
  ec41470_3400_1g1_153 ec41470_3400_1g1_124

@[reducible] noncomputable def ec41470_3400_1g1_337 :
    Real → Real :=
  ec41470_3400_1g1_227 ec41470_3400_1g1_124

@[reducible] noncomputable def ec41470_3400_1g1_383 :
    Real :=
  @OfNat.ofNat Real (nat_lit 6) (@instOfNatAtLeastTwo Real (nat_lit 6) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))))

@[reducible] noncomputable def ec41470_3400_1g1_398 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec41470_3400_1g1_403 :
    Real :=
  @OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (@Nat.instNeZeroSucc ec41470_3400_1g1_108)))

@[reducible] noncomputable def ec41470_3400_1g1_429 :
    Real :=
  ec41470_3400_1g1_18 ec41470_3400_1g1_383

@[reducible] noncomputable def ec41470_3400_1g1_594 :
    Real :=
  ec41470_3400_1g1_291 ec41470_3400_1g1_398 ec41470_3400_1g1_90

@[reducible] noncomputable def ec41470_3772_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 51199))

@[reducible] noncomputable def ec41470_3772_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 76799))

@[reducible] noncomputable def ec41470_3772_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec41470_3772_1_11 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 22817013759999))

@[reducible] noncomputable def ec41470_3772_1_13 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12799))

@[reducible] noncomputable def ec41470_3772_1_14 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec41470_3772_1_15 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1649267441661483417599))

@[reducible] noncomputable def ec41470_3772_1_16 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4915199))

@[reducible] noncomputable def ec41470_3772_1_22 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def ec41470_3772_1_23 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec41470_3772_1_25 :
    Real → Real → Prop :=
  @LE.le Real Real.instLE

@[reducible] noncomputable def ec41470_3772_1_26 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

@[reducible] noncomputable def ec41470_3772_1_28 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3221225471995084799))

@[reducible] noncomputable def ec41470_3772_1_29 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4915199999))

@[reducible] noncomputable def ec41470_3772_1_32 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127999))

@[reducible] noncomputable def ec41470_3772_1_33 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3199))

@[reducible] noncomputable def ec41470_3772_1_34 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 19660799))

@[reducible] noncomputable def ec41470_3772_1_37 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2516582399999))

@[reducible] noncomputable def ec41470_3772_1_38 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3))

@[reducible] noncomputable def ec41470_3772_1_41 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 38))

@[reducible] noncomputable def ec41470_3772_1_44 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 299))

@[reducible] noncomputable def ec41470_3772_1_45 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1023))

@[reducible] noncomputable def ec41470_3772_1_46 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2516582399))

@[reducible] noncomputable def ec41470_3772_1_48 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 196607999999))

@[reducible] noncomputable def ec41470_3772_1_55 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 6399))

@[reducible] noncomputable def ec41470_3772_1_74 :
    [self : HMul Real Real Real] → Real → Real → Real :=
  @HMul.hMul Real Real Real

@[reducible] noncomputable def ec41470_3772_1_76 :
    [self : HDiv Real Real Real] → Real → Real → Real :=
  @HDiv.hDiv Real Real Real

@[reducible] noncomputable def ec41470_3772_1_79 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 214) (instOfNatNat (nat_lit 214))

@[reducible] noncomputable def ec41470_3772_1_81 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))

@[reducible] noncomputable def ec41470_3772_1_82 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec41470_3772_1_83 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 11) (instOfNatNat (nat_lit 11))

@[reducible] noncomputable def ec41470_3772_1_89 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))

@[reducible] noncomputable def ec41470_3772_1_104 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))

@[reducible] noncomputable def ec41470_3772_1_110 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 50) (instOfNatNat (nat_lit 50))

@[reducible] noncomputable def ec41470_3772_1_113 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec41470_3772_1_128 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec41470_3772_1_159 :
    Real → Real → Real :=
  @ec41470_3772_1_74 (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec41470_3772_1_171 :
    NonUnitalNonAssocRing Real :=
  @NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing Real (@NonUnitalCommRing.toNonUnitalNonAssocCommRing Real (@CommRing.toNonUnitalCommRing Real Real.commRing))

@[reducible] noncomputable def ec41470_3772_1_268 :
    Real → Real → Real :=
  @ec41470_3772_1_76 (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid))

@[reducible] noncomputable def ec41470_3772_1_292 :
    @HasDistribNeg Real (@Distrib.toMul Real (@NonUnitalNonAssocSemiring.toDistrib Real (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring Real ec41470_3772_1_171))) :=
  @NonUnitalNonAssocRing.toHasDistribNeg Real ec41470_3772_1_171

@[reducible] noncomputable def ec41470_3772_1_346 :
    DivInvMonoid Real :=
  @DivisionMonoid.toDivInvMonoid Real (@DivisionCommMonoid.toDivisionMonoid Real (@CommGroupWithZero.toDivisionCommMonoid Real (@Semifield.toCommGroupWithZero Real (@Field.toSemifield Real Real.instField))))

@[reducible] noncomputable def ec41470_3772_1_410 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec41470_3772_1_432 :
    Mul Real :=
  @Distrib.toMul Real (@NonUnitalNonAssocSemiring.toDistrib Real (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring Real ec41470_3772_1_171))

@[reducible] noncomputable def ec41470_3772_1_553 :
    Real :=
  @OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))

@[reducible] noncomputable def ec41470_3772_1_564 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec41470_3772_1_565 :
    Real :=
  @OfNat.ofNat Real (nat_lit 7) (@instOfNatAtLeastTwo Real (nat_lit 7) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))))

@[reducible] noncomputable def ec41470_3772_1_570 :
    Real → Real → Real :=
  @ec41470_3772_1_76 (@instHDiv Real (@DivInvMonoid.toDiv Real ec41470_3772_1_346))

@[reducible] noncomputable def ec41470_3772_1_596 :
    Real :=
  ec41470_3772_1_22 ec41470_3772_1_565

@[reducible] noncomputable def ec41470_3772_1_776 :
    Real → Real :=
  @Neg.neg Real (@InvolutiveNeg.toNeg Real (@HasDistribNeg.toInvolutiveNeg Real (@MulOne.toMul Real (@MulOneClass.toMulOne Real (@Monoid.toMulOneClass Real (@DivInvMonoid.toMonoid Real ec41470_3772_1_346)))) ec41470_3772_1_292))

@[reducible] noncomputable def ec41470_3772_1_797 :
    Real :=
  ec41470_3772_1_410 ec41470_3772_1_564 ec41470_3772_1_113

@[reducible] noncomputable def ec41470_4531_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1599))

@[reducible] noncomputable def ec41470_4531_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 41231686041599999315199))

@[reducible] noncomputable def ec41470_4531_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3199))

@[reducible] noncomputable def ec41470_4531_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2097151999999999))

@[reducible] noncomputable def ec41470_4531_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 223999))

@[reducible] noncomputable def ec41470_4531_1_11 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec41470_4531_1_12 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3199999))

@[reducible] noncomputable def ec41470_4531_1_13 :
    Real → Real → Prop :=
  @LE.le Real Real.instLE

@[reducible] noncomputable def ec41470_4531_1_14 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 799))

@[reducible] noncomputable def ec41470_4531_1_16 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 19199))

@[reducible] noncomputable def ec41470_4531_1_26 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))

@[reducible] noncomputable def ec41470_4531_1_28 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 196) (instOfNatNat (nat_lit 196))

@[reducible] noncomputable def ec41470_4531_1_30 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec41470_4531_1_31 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))

@[reducible] noncomputable def ec41470_4531_1_36 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec41470_4531_1_37 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 214) (instOfNatNat (nat_lit 214))

@[reducible] noncomputable def ec41470_4531_1_39 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 56) (instOfNatNat (nat_lit 56))

@[reducible] noncomputable def ec41470_4531_1_40 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 220) (instOfNatNat (nat_lit 220))

@[reducible] noncomputable def ec41470_4531_1_48 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec41470_4531_1_54 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec41470_4531_1_85 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec41470_4531_1_105 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec41470_4531_1_108 :
    Real :=
  @OfNat.ofNat Real (nat_lit 512) (@instOfNatAtLeastTwo Real (nat_lit 512) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 511) (instOfNatNat (nat_lit 511))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 510) (instOfNatNat (nat_lit 510))))))

@[reducible] noncomputable def ec41470_4531_1_186 :
    Real :=
  ec41470_4531_1_85 ec41470_4531_1_105 ec41470_4531_1_30

@[reducible] noncomputable def ec41470_4617_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 251658239999))

@[reducible] noncomputable def ec41470_4617_1_1 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec41470_4617_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3199))

@[reducible] noncomputable def ec41470_4617_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127))

@[reducible] noncomputable def ec41470_4617_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 19199))

@[reducible] noncomputable def ec41470_4617_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 20223))

@[reducible] noncomputable def ec41470_4617_1_11 :
    Real → Real → Prop :=
  @LE.le Real Real.instLE

@[reducible] noncomputable def ec41470_4617_1_12 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12799))

@[reducible] noncomputable def ec41470_4617_1_29 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec41470_4617_1_30 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 214) (instOfNatNat (nat_lit 214))

@[reducible] noncomputable def ec41470_4617_1_35 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec41470_4617_1_36 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 56) (instOfNatNat (nat_lit 56))

@[reducible] noncomputable def ec41470_4617_1_37 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 220) (instOfNatNat (nat_lit 220))

@[reducible] noncomputable def ec41470_4617_1_39 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))

@[reducible] noncomputable def ec41470_4617_1_43 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec41470_4617_1_53 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec41470_4617_1_88 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec41470_4617_1_107 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec41470_4617_1_184 :
    Real :=
  ec41470_4617_1_88 ec41470_4617_1_107 ec41470_4617_1_29

@[reducible] noncomputable def ec41470_4703_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 19199))

@[reducible] noncomputable def ec41470_4703_1_1 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec41470_4703_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 58982399999999))

@[reducible] noncomputable def ec41470_4703_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 89999))

@[reducible] noncomputable def ec41470_4703_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec41470_4703_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3199))

@[reducible] noncomputable def ec41470_4703_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127))

@[reducible] noncomputable def ec41470_4703_1_12 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 20223))

@[reducible] noncomputable def ec41470_4703_1_13 :
    Real → Real → Prop :=
  @LE.le Real Real.instLE

@[reducible] noncomputable def ec41470_4703_1_15 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1159641169919999999999))

@[reducible] noncomputable def ec41470_4703_1_26 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 56) (instOfNatNat (nat_lit 56))

@[reducible] noncomputable def ec41470_4703_1_28 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100))

@[reducible] noncomputable def ec41470_4703_1_29 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec41470_4703_1_30 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))

@[reducible] noncomputable def ec41470_4703_1_33 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 214) (instOfNatNat (nat_lit 214))

@[reducible] noncomputable def ec41470_4703_1_36 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 220) (instOfNatNat (nat_lit 220))

@[reducible] noncomputable def ec41470_4703_1_39 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec41470_4703_1_40 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))

@[reducible] noncomputable def ec41470_4703_1_42 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec41470_4703_1_76 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec41470_4703_1_102 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec41470_4703_1_179 :
    Real :=
  ec41470_4703_1_76 ec41470_4703_1_102 ec41470_4703_1_39

@[reducible] noncomputable def ec41470_5001_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3276799999999))

@[reducible] noncomputable def ec41470_5001_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535))

@[reducible] noncomputable def ec41470_5001_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec41470_5001_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4999))

@[reducible] noncomputable def ec41470_5001_1_13 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12799))

@[reducible] noncomputable def ec41470_5001_1_15 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 51539607551999999))

@[reducible] noncomputable def ec41470_5001_1_18 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec41470_5001_1_19 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec41470_5001_1_22 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3))

@[reducible] noncomputable def ec41470_5001_1_26 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

@[reducible] noncomputable def ec41470_5001_1_27 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 327679999))

@[reducible] noncomputable def ec41470_5001_1_28 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 49))

@[reducible] noncomputable def ec41470_5001_1_29 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 78643199))

@[reducible] noncomputable def ec41470_5001_1_36 :
    Nat → Real :=
  fun (d₁ : Nat) ↦ ec41470_5001_1_18 d₁

@[reducible] noncomputable def ec41470_5001_1_40 :
    Nat → Real :=
  fun (d₂ : Nat) ↦ ec41470_5001_1_18 d₂

@[reducible] noncomputable def ec41470_5001_1_41 :
    Nat → Real :=
  fun (d₃ : Nat) ↦ ec41470_5001_1_18 d₃

@[reducible] noncomputable def ec41470_5001_1_43 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec41470_5001_1_46 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))

@[reducible] noncomputable def ec41470_5001_1_49 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))

@[reducible] noncomputable def ec41470_5001_1_50 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100))

@[reducible] noncomputable def ec41470_5001_1_51 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1200) (instOfNatNat (nat_lit 1200))

@[reducible] noncomputable def ec41470_5001_1_53 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))

@[reducible] noncomputable def ec41470_5001_1_68 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

@[reducible] noncomputable def ec41470_5001_1_75 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec41470_5001_1_90 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec41470_5001_1_106 :
    Nat → Nat → Nat :=
  @HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)

@[reducible] noncomputable def ec41470_5001_1_109 :
    Real :=
  ec41470_5001_1_18 ec41470_5001_1_49

@[reducible] noncomputable def ec41470_5001_1_141 :
    Nat → Nat → Nat :=
  fun (d₁ d₂ : Nat) ↦ ec41470_5001_1_106 d₁ d₂

@[reducible] noncomputable def ec41470_5001_1_198 :
    Nat → Real → Real :=
  fun (d₃ : Nat) ↦ ec41470_5001_1_90 (ec41470_5001_1_41 d₃)

@[reducible] noncomputable def ec41470_5001_1_212 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec41470_5001_1_215 :
    Nat → Nat → Real :=
  fun (d₁ d₂ : Nat) ↦ ec41470_5001_1_18 (ec41470_5001_1_141 d₁ d₂)

@[reducible] noncomputable def ec41470_5001_1_249 :
    Nat → Nat → Real :=
  fun (d₁ d₂ : Nat) ↦ ec41470_5001_1_90 (ec41470_5001_1_36 d₁) (ec41470_5001_1_40 d₂)

@[reducible] noncomputable def ec41470_5001_1_266 :
    Nat → Real :=
  fun (d₃ : Nat) ↦ ec41470_5001_1_198 d₃ ec41470_5001_1_75

@[reducible] noncomputable def ec41470_5001_1_281 :
    Nat → Nat → Real → Real :=
  fun (d₁ d₂ : Nat) ↦ ec41470_5001_1_90 (ec41470_5001_1_215 d₁ d₂)

@[reducible] noncomputable def ec41470_5001_1_288 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec41470_5001_1_292 :
    Nat → Nat → Nat → Real :=
  fun (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_18 (ec41470_5001_1_106 (ec41470_5001_1_141 d₁ d₂) d₃)

@[reducible] noncomputable def ec41470_5001_1_303 :
    Nat → Nat → Nat → Real :=
  fun (d₁ d₂ d₃ : Nat) ↦ Real.log (ec41470_5001_1_292 d₁ d₂ d₃)

@[reducible] noncomputable def ec41470_5001_1_310 :
    Nat → Nat → Nat → Real :=
  fun (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_281 d₁ d₂ (ec41470_5001_1_41 d₃)

@[reducible] noncomputable def ec41470_5001_1_338 :
    Nat → Nat → Real :=
  fun (d₁ d₂ : Nat) ↦ ec41470_5001_1_281 d₁ d₂ ec41470_5001_1_75

@[reducible] noncomputable def ec41470_5001_1_342 :
    Nat → Nat → Nat → Real :=
  fun (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_198 d₃ (ec41470_5001_1_249 d₁ d₂)

@[reducible] noncomputable def ec41470_5001_1_407 :
    Real :=
  ec41470_5001_1_212 ec41470_5001_1_288 ec41470_5001_1_43

@[reducible] noncomputable def ec41470_5001_1_409 :
    Nat → Nat → Nat → Real :=
  fun (d₁ d₂ d₃ : Nat) ↦ ec41470_5001_1_198 d₃ (ec41470_5001_1_338 d₁ d₂)

@[reducible] noncomputable def ec41470_6677_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 299))

@[reducible] noncomputable def ec41470_6677_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec41470_6677_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 183500799999999))

@[reducible] noncomputable def ec41470_6677_1_13 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12799))

@[reducible] noncomputable def ec41470_6677_1_14 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def ec41470_6677_1_17 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec41470_6677_1_19 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 117964799999999))

@[reducible] noncomputable def ec41470_6677_1_21 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec41470_6677_1_27 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

@[reducible] noncomputable def ec41470_6677_1_29 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 179999))

@[reducible] noncomputable def ec41470_6677_1_32 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 279999))

@[reducible] noncomputable def ec41470_6677_1_42 :
    Nat → Real :=
  fun (d : Nat) ↦ ec41470_6677_1_21 d

@[reducible] noncomputable def ec41470_6677_1_51 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))

@[reducible] noncomputable def ec41470_6677_1_52 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec41470_6677_1_54 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec41470_6677_1_55 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))

@[reducible] noncomputable def ec41470_6677_1_57 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec41470_6677_1_62 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1200) (instOfNatNat (nat_lit 1200))

@[reducible] noncomputable def ec41470_6677_1_65 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

@[reducible] noncomputable def ec41470_6677_1_66 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))

@[reducible] noncomputable def ec41470_6677_1_67 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))

@[reducible] noncomputable def ec41470_6677_1_76 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec41470_6677_1_112 :
    Real :=
  ec41470_6677_1_21 ec41470_6677_1_55

@[reducible] noncomputable def ec41470_6677_1_214 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec41470_6677_1_291 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec41470_6677_1_417 :
    Real :=
  ec41470_6677_1_214 ec41470_6677_1_291 ec41470_6677_1_57

@[reducible] noncomputable def ec41470_6787_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9599))

@[reducible] noncomputable def ec41470_6787_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 49))

@[reducible] noncomputable def ec41470_6787_1_15 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec41470_6787_1_16 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 196) (instOfNatNat (nat_lit 196))

@[reducible] noncomputable def ec41470_6787_1_17 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec41470_6787_1_24 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec41470_6787_1_43 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec41470_6787_1_51 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec41470_6787_1_54 :
    Real :=
  @OfNat.ofNat Real (nat_lit 512) (@instOfNatAtLeastTwo Real (nat_lit 512) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 511) (instOfNatNat (nat_lit 511))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 510) (instOfNatNat (nat_lit 510))))))

@[reducible] noncomputable def ec41470_6787_1_82 :
    Real :=
  ec41470_6787_1_43 ec41470_6787_1_51 ec41470_6787_1_15

@[reducible] noncomputable def ec41470_6787_1g1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 6399))

@[reducible] noncomputable def ec41470_6787_1g1_12 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec41470_6787_1g1_17 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))

@[reducible] noncomputable def ec41470_6787_1g1_18 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 196) (instOfNatNat (nat_lit 196))

@[reducible] noncomputable def ec41470_6787_1g1_19 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec41470_6787_1g1_21 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec41470_6787_1g1_25 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec41470_6787_1g1_38 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec41470_6787_1g1_48 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec41470_6787_1g1_49 :
    Real :=
  @OfNat.ofNat Real (nat_lit 512) (@instOfNatAtLeastTwo Real (nat_lit 512) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 511) (instOfNatNat (nat_lit 511))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 510) (instOfNatNat (nat_lit 510))))))

@[reducible] noncomputable def ec41470_6787_1g1_50 :
    Real :=
  @OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec41470_6787_1g1_19 (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))

@[reducible] noncomputable def ec41470_6787_1g1_69 :
    Real :=
  ec41470_6787_1g1_38 ec41470_6787_1g1_48 ec41470_6787_1g1_12

@[reducible] noncomputable def ec41470_6894_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127))

@[reducible] noncomputable def ec41470_6894_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 26879))

@[reducible] noncomputable def ec41470_6894_1_13 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec41470_6894_1_14 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 214) (instOfNatNat (nat_lit 214))

@[reducible] noncomputable def ec41470_6894_1_15 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec41470_6894_1_18 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec41470_6894_1_34 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec41470_6894_1_40 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec41470_6894_1_72 :
    Real :=
  ec41470_6894_1_34 ec41470_6894_1_40 ec41470_6894_1_15

@[reducible] noncomputable def ec41470_6894_1g1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 19199))

@[reducible] noncomputable def ec41470_6894_1g1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 6399))

@[reducible] noncomputable def ec41470_6894_1g1_15 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec41470_6894_1g1_17 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 20) (instOfNatNat (nat_lit 20))

@[reducible] noncomputable def ec41470_6894_1g1_20 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))

@[reducible] noncomputable def ec41470_6894_1g1_23 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 214) (instOfNatNat (nat_lit 214))

@[reducible] noncomputable def ec41470_6894_1g1_24 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec41470_6894_1g1_25 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec41470_6894_1g1_34 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec41470_6894_1g1_51 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec41470_6894_1g1_64 :
    Real :=
  @OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec41470_6894_1g1_24 (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))

@[reducible] noncomputable def ec41470_6894_1g1_66 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec41470_6894_1g1_87 :
    Real :=
  ec41470_6894_1g1_51 ec41470_6894_1g1_66 ec41470_6894_1g1_15

@[reducible] noncomputable def ec41470_7091_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec41470_7091_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 57599))

@[reducible] noncomputable def ec41470_7091_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3199))

@[reducible] noncomputable def ec41470_7091_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec41470_7091_1_10 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def ec41470_7091_1_13 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12799))

@[reducible] noncomputable def ec41470_7091_1_14 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2693803488051199999))

@[reducible] noncomputable def ec41470_7091_1_16 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2693803488051199))

@[reducible] noncomputable def ec41470_7091_1_18 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 275199))

@[reducible] noncomputable def ec41470_7091_1_21 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1765411053929234431999999999))

@[reducible] noncomputable def ec41470_7091_1_24 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec41470_7091_1_26 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 10522669881599))

@[reducible] noncomputable def ec41470_7091_1_29 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

@[reducible] noncomputable def ec41470_7091_1_49 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))

@[reducible] noncomputable def ec41470_7091_1_54 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 196) (instOfNatNat (nat_lit 196))

@[reducible] noncomputable def ec41470_7091_1_56 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))

@[reducible] noncomputable def ec41470_7091_1_60 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))

@[reducible] noncomputable def ec41470_7091_1_61 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec41470_7091_1_62 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec41470_7091_1_63 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 214) (instOfNatNat (nat_lit 214))

@[reducible] noncomputable def ec41470_7091_1_65 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec41470_7091_1_86 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec41470_7091_1_104 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec41470_7091_1_151 :
    Real → Real → Real :=
  @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid))

@[reducible] noncomputable def ec41470_7091_1_230 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec41470_7091_1_247 :
    Real → Real :=
  ec41470_7091_1_104 ec41470_7091_1_86

@[reducible] noncomputable def ec41470_7091_1_273 :
    Real → Real :=
  ec41470_7091_1_151 ec41470_7091_1_86

@[reducible] noncomputable def ec41470_7091_1_303 :
    Real :=
  @OfNat.ofNat Real (nat_lit 512) (@instOfNatAtLeastTwo Real (nat_lit 512) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 511) (instOfNatNat (nat_lit 511))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 510) (instOfNatNat (nat_lit 510))))))

@[reducible] noncomputable def ec41470_7091_1_308 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec41470_7091_1_315 :
    Real :=
  @OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (@Nat.instNeZeroSucc ec41470_7091_1_49)))

@[reducible] noncomputable def ec41470_7091_1_454 :
    Real :=
  ec41470_7091_1_230 ec41470_7091_1_308 ec41470_7091_1_65

@[reducible] noncomputable def ec41470_7091_1g1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2680334470610943999))

@[reducible] noncomputable def ec41470_7091_1g1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 57599))

@[reducible] noncomputable def ec41470_7091_1g1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3199))

@[reducible] noncomputable def ec41470_7091_1g1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec41470_7091_1g1_10 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec41470_7091_1g1_13 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12799))

@[reducible] noncomputable def ec41470_7091_1g1_15 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2693803488051199))

@[reducible] noncomputable def ec41470_7091_1g1_18 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1756583998659588259839999999))

@[reducible] noncomputable def ec41470_7091_1g1_19 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec41470_7091_1g1_21 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def ec41470_7091_1g1_24 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 275199))

@[reducible] noncomputable def ec41470_7091_1g1_26 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 10522669881599))

@[reducible] noncomputable def ec41470_7091_1g1_29 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

@[reducible] noncomputable def ec41470_7091_1g1_47 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec41470_7091_1g1_52 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))

@[reducible] noncomputable def ec41470_7091_1g1_54 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec41470_7091_1g1_56 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 995) (instOfNatNat (nat_lit 995))

@[reducible] noncomputable def ec41470_7091_1g1_60 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec41470_7091_1g1_61 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))

@[reducible] noncomputable def ec41470_7091_1g1_68 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 214) (instOfNatNat (nat_lit 214))

@[reducible] noncomputable def ec41470_7091_1g1_69 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 196) (instOfNatNat (nat_lit 196))

@[reducible] noncomputable def ec41470_7091_1g1_71 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))

@[reducible] noncomputable def ec41470_7091_1g1_84 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec41470_7091_1g1_106 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec41470_7091_1g1_159 :
    Real → Real → Real :=
  @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid))

@[reducible] noncomputable def ec41470_7091_1g1_228 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec41470_7091_1g1_250 :
    Real → Real :=
  ec41470_7091_1g1_106 ec41470_7091_1g1_84

@[reducible] noncomputable def ec41470_7091_1g1_273 :
    Real → Real :=
  ec41470_7091_1g1_159 ec41470_7091_1g1_84

@[reducible] noncomputable def ec41470_7091_1g1_311 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec41470_7091_1g1_313 :
    Real :=
  @OfNat.ofNat Real (nat_lit 512) (@instOfNatAtLeastTwo Real (nat_lit 512) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 511) (instOfNatNat (nat_lit 511))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 510) (instOfNatNat (nat_lit 510))))))

@[reducible] noncomputable def ec41470_7091_1g1_314 :
    Real :=
  @OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (@Nat.instNeZeroSucc ec41470_7091_1g1_61)))

@[reducible] noncomputable def ec41470_7091_1g1_454 :
    Real :=
  ec41470_7091_1g1_228 ec41470_7091_1g1_311 ec41470_7091_1g1_60

@[reducible] noncomputable def ec41470_7169_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec41470_7169_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3276799))

@[reducible] noncomputable def ec41470_7169_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 49))

@[reducible] noncomputable def ec41470_7169_1_8 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def ec41470_7169_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 638975999))

@[reducible] noncomputable def ec41470_7169_1_13 :
    [self : HMul Real Real Real] → Real → Real → Real :=
  @HMul.hMul Real Real Real

@[reducible] noncomputable def ec41470_7169_1_15 :
    [self : HDiv Real Real Real] → Real → Real → Real :=
  @HDiv.hDiv Real Real Real

@[reducible] noncomputable def ec41470_7169_1_22 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))

@[reducible] noncomputable def ec41470_7169_1_24 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec41470_7169_1_25 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))

@[reducible] noncomputable def ec41470_7169_1_28 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 196) (instOfNatNat (nat_lit 196))

@[reducible] noncomputable def ec41470_7169_1_38 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec41470_7169_1_50 :
    NonUnitalNonAssocRing Real :=
  @NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing Real (@NonUnitalCommRing.toNonUnitalNonAssocCommRing Real (@CommRing.toNonUnitalCommRing Real Real.commRing))

@[reducible] noncomputable def ec41470_7169_1_51 :
    Real → Real → Real :=
  @ec41470_7169_1_13 (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec41470_7169_1_63 :
    @HasDistribNeg Real (@Distrib.toMul Real (@NonUnitalNonAssocSemiring.toDistrib Real (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring Real ec41470_7169_1_50))) :=
  @NonUnitalNonAssocRing.toHasDistribNeg Real ec41470_7169_1_50

@[reducible] noncomputable def ec41470_7169_1_78 :
    DivInvMonoid Real :=
  @DivisionMonoid.toDivInvMonoid Real (@DivisionCommMonoid.toDivisionMonoid Real (@CommGroupWithZero.toDivisionCommMonoid Real (@Semifield.toCommGroupWithZero Real (@Field.toSemifield Real Real.instField))))

@[reducible] noncomputable def ec41470_7169_1_83 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec41470_7169_1_86 :
    Mul Real :=
  @Distrib.toMul Real (@NonUnitalNonAssocSemiring.toDistrib Real (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring Real ec41470_7169_1_50))

@[reducible] noncomputable def ec41470_7169_1_98 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec41470_7169_1_102 :
    Real :=
  @OfNat.ofNat Real (nat_lit 512) (@instOfNatAtLeastTwo Real (nat_lit 512) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 511) (instOfNatNat (nat_lit 511))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 510) (instOfNatNat (nat_lit 510))))))

@[reducible] noncomputable def ec41470_7169_1_154 :
    Real :=
  ec41470_7169_1_83 ec41470_7169_1_98 ec41470_7169_1_24

end

end Plan
end OAI.NumberTheory.ABC.Effective.Fold
end

section
-- module Solutions.OAIQ842AE.ABC_Transport_ExpansionScheduleProof
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Funding the path

At each scale `X`, with initial and final scales `L` and `Y`, set

```
σ = exp (-X / (16*s)) + exp (-L / (16*s)) * sqrt (X/Y).
```

This follows the manuscript's two terms. The first term prevents the
number of Hermite nodes from growing too quickly to keep the offsets
manageable. The second term keeps `X / σ`, which governs the height
charge, at most of order `Y sqrt (X/Y)` for fixed `L`, even if `Y` is enormous.
Both terms are summable on the geometric grid with exponentially small
(in `L`) sum, so also the leakage is exponentially small.

To absorb coarse factors, below `overhead s L` is exponential in `L`
but much smaller than the inverse initial strip error `1 / strip s L`.
-/

noncomputable section

namespace OAI.NumberTheory.ABC.Transport.Expansion

open Real (exp log sqrt)

def overhead (s L : ℝ) : ℝ := exp (L / (128*s))

structure Large (s R L : ℝ) : Prop where
  s_min : 10^6 ≤ s
  bound : s ≤ R
  initial : R^8 ≤ L

end OAI.NumberTheory.ABC.Transport.Expansion
end
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Fold_SimultaneousTransport
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Folding result for the one-target argument

Combine box expansion and repair modulo the auxiliary primes to construct the network.
-/

namespace OAI.NumberTheory.ABC.Effective.Fold

@[reducible] noncomputable def ec68313_865_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1288490188799999999))

@[reducible] noncomputable def ec68313_865_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535999999))

@[reducible] noncomputable def ec68313_865_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec68313_865_1_6 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec68313_865_1_15 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec68313_865_1_17 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100))

@[reducible] noncomputable def ec68313_865_1_18 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))

@[reducible] noncomputable def ec68313_865_1_21 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))

@[reducible] noncomputable def ec68313_865_1_22 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 101) (instOfNatNat (nat_lit 101))

@[reducible] noncomputable def ec68313_865_1_27 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec68313_865_1_42 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec68313_865_1_50 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec68313_865_1_54 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec68313_865_1_78 :
    Real :=
  ec68313_865_1_42 ec68313_865_1_50 ec68313_865_1_15

end OAI.NumberTheory.ABC.Effective.Fold
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Line_ValuativeCriterion
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A valuative criterion for spanning by products

Abstract core of the span lemma for the effective abc paper.
If the nonempty words in generators do not span 1 over the generic
base, there is a separating log valuation. Instead of passing
to fractions in the hypothesis, we work directly with polynomial
relations. Instead of a DVR we use an arbitrary valuation
centered at zero in formal generator space (the prime cut out by
the variables), via the seed valuation API.

Once we have a relation, we also pack word lengths into a short
window as needed for Frobenius extraction later on.
-/

namespace OAI.NumberTheory.ABC.Effective.Line.Span

open MvPolynomial

universe u
variable (B : Type*) [CommRing B]
variable {R : Type u} [CommRing R] [Algebra B R] (G : Set R)

/-- Span of words in a length window. -/
def window (a b : ℕ) : Submodule B R :=
  Submodule.span B {x | ∃ l : List R, (∀ y ∈ l, y ∈ G) ∧
    a ≤ l.length ∧ l.length ≤ b ∧ x = l.prod}

end OAI.NumberTheory.ABC.Effective.Line.Span
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Price_Budget
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.NumberTheory.ABC.Effective.Price
open ABC
open Real (log)

@[reducible] noncomputable def ec59007_541_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 24561254399))

@[reducible] noncomputable def ec59007_541_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1599))

@[reducible] noncomputable def ec59007_541_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec59007_541_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12799))

@[reducible] noncomputable def ec59007_541_1_13 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec59007_541_1_14 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec59007_541_1_16 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 638975999999))

@[reducible] noncomputable def ec59007_541_1_19 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2457599))

@[reducible] noncomputable def ec59007_541_1_21 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

@[reducible] noncomputable def ec59007_541_1_30 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))

@[reducible] noncomputable def ec59007_541_1_32 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec59007_541_1_34 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))

@[reducible] noncomputable def ec59007_541_1_36 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))

@[reducible] noncomputable def ec59007_541_1_49 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))

@[reducible] noncomputable def ec59007_541_1_52 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec59007_541_1_68 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec59007_541_1_172 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec59007_541_1_231 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec59007_541_1_235 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec59007_541_1_236 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec59007_541_1_348 :
    Real :=
  ec59007_541_1_172 ec59007_541_1_231 ec59007_541_1_32

@[reducible] noncomputable def ec59007_799_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535))

@[reducible] noncomputable def ec59007_799_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 19660799))

@[reducible] noncomputable def ec59007_799_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec59007_799_1_11 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12799))

@[reducible] noncomputable def ec59007_799_1_12 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 51539607551999999))

@[reducible] noncomputable def ec59007_799_1_15 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec59007_799_1_18 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

@[reducible] noncomputable def ec59007_799_1_19 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 78643199))

@[reducible] noncomputable def ec59007_799_1_21 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def ec59007_799_1_24 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec59007_799_1_27 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

@[reducible] noncomputable def ec59007_799_1_42 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 995) (instOfNatNat (nat_lit 995))

@[reducible] noncomputable def ec59007_799_1_46 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec59007_799_1_60 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))

@[reducible] noncomputable def ec59007_799_1_61 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))

@[reducible] noncomputable def ec59007_799_1_65 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))

@[reducible] noncomputable def ec59007_799_1_68 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec59007_799_1_89 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec59007_799_1_94 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec59007_799_1_119 :
    Real :=
  @OfNat.ofNat Real (nat_lit 64) (@instOfNatAtLeastTwo Real (nat_lit 64) Real.instNatCast (⟨by decide⟩ : Nat.AtLeastTwo 64))

@[reducible] noncomputable def ec59007_799_1_125 :
    Real :=
  ec59007_799_1_24 ec59007_799_1_65

@[reducible] noncomputable def ec59007_799_1_169 :
    Real → Real → Real :=
  @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid))

@[reducible] noncomputable def ec59007_799_1_246 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec59007_799_1_326 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec59007_799_1_449 :
    Real :=
  ec59007_799_1_246 ec59007_799_1_326 ec59007_799_1_46

@[reducible] noncomputable def ec59007_951_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 593))

@[reducible] noncomputable def ec59007_951_1_3 :
    [self : OfNat Real (nat_lit 2)] → Real :=
  @OfNat.ofNat Real (nat_lit 2)

@[reducible] noncomputable def ec59007_951_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1279))

@[reducible] noncomputable def ec59007_951_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec59007_951_1_14 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 58982399))

@[reducible] noncomputable def ec59007_951_1_17 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 204799))

@[reducible] noncomputable def ec59007_951_1_24 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 5898239399))

@[reducible] noncomputable def ec59007_951_1_31 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 299))

@[reducible] noncomputable def ec59007_951_1_33 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127999))

@[reducible] noncomputable def ec59007_951_1_36 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1638399))

@[reducible] noncomputable def ec59007_951_1_39 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 16777215))

@[reducible] noncomputable def ec59007_951_1_40 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 31))

@[reducible] noncomputable def ec59007_951_1_41 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 199))

@[reducible] noncomputable def ec59007_951_1_46 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3276799))

@[reducible] noncomputable def ec59007_951_1_48 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec59007_951_1_49 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12799))

@[reducible] noncomputable def ec59007_951_1_51 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 100663295))

@[reducible] noncomputable def ec59007_951_1_52 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def ec59007_951_1_53 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec59007_951_1_56 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

@[reducible] noncomputable def ec59007_951_1_58 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 5))

@[reducible] noncomputable def ec59007_951_1_59 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3852585664394035199))

@[reducible] noncomputable def ec59007_951_1_60 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535))

@[reducible] noncomputable def ec59007_951_1_62 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 19660799))

@[reducible] noncomputable def ec59007_951_1_69 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 5878579199))

@[reducible] noncomputable def ec59007_951_1_70 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def ec59007_951_1_72 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9830399))

@[reducible] noncomputable def ec59007_951_1_73 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3690987263))

@[reducible] noncomputable def ec59007_951_1_76 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3865470173183999999))

@[reducible] noncomputable def ec59007_951_1_77 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 24))

@[reducible] noncomputable def ec59007_951_1_78 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

@[reducible] noncomputable def ec59007_951_1_79 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 385258566451199))

@[reducible] noncomputable def ec59007_951_1_81 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 599))

@[reducible] noncomputable def ec59007_951_1_84 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 6399))

@[reducible] noncomputable def ec59007_951_1_93 :
    [Nat.AtLeastTwo (nat_lit 2)] → OfNat Real (nat_lit 2) :=
  @instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast

@[reducible] noncomputable def ec59007_951_1_103 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))

@[reducible] noncomputable def ec59007_951_1_113 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec59007_951_1_119 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 20) (instOfNatNat (nat_lit 20))

@[reducible] noncomputable def ec59007_951_1_139 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))

@[reducible] noncomputable def ec59007_951_1_142 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))

@[reducible] noncomputable def ec59007_951_1_152 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))

@[reducible] noncomputable def ec59007_951_1_153 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))

@[reducible] noncomputable def ec59007_951_1_168 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec59007_951_1_211 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec59007_951_1_269 :
    Real → Real → Real :=
  @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd)

@[reducible] noncomputable def ec59007_951_1_302 :
    Real :=
  @OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (⟨by decide⟩ : Nat.AtLeastTwo 16))

@[reducible] noncomputable def ec59007_951_1_311 :
    Real :=
  @OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast (⟨by decide⟩ : Nat.AtLeastTwo 8))

@[reducible] noncomputable def ec59007_951_1_317 :
    Real :=
  @ec59007_951_1_3 (@ec59007_951_1_93 (⟨by decide⟩ : Nat.AtLeastTwo 2))

@[reducible] noncomputable def ec59007_951_1_324 :
    Real :=
  ec59007_951_1_53 ec59007_951_1_142

@[reducible] noncomputable def ec59007_951_1_450 :
    Real → Real → Real :=
  @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid))

@[reducible] noncomputable def ec59007_951_1_634 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec59007_951_1_875 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec59007_951_1_887 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1001) (@instOfNatAtLeastTwo Real (nat_lit 1001) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))))))

@[reducible] noncomputable def ec59007_951_1_1158 :
    Real :=
  ec59007_951_1_634 ec59007_951_1_875 ec59007_951_1_113

@[reducible] noncomputable def ec59007_1470_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 64424509439999999))

@[reducible] noncomputable def ec59007_1470_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4))

@[reducible] noncomputable def ec59007_1470_1_4 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec59007_1470_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3276799999))

@[reducible] noncomputable def ec59007_1470_1_18 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec59007_1470_1_20 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec59007_1470_1_23 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))

@[reducible] noncomputable def ec59007_1470_1_24 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))

@[reducible] noncomputable def ec59007_1470_1_25 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 995) (instOfNatNat (nat_lit 995))

@[reducible] noncomputable def ec59007_1470_1_27 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec59007_1470_1_48 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec59007_1470_1_59 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec59007_1470_1_91 :
    Real :=
  ec59007_1470_1_48 ec59007_1470_1_59 ec59007_1470_1_20

@[reducible] noncomputable def ec59007_1512_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 15848429322279321599))

@[reducible] noncomputable def ec59007_1512_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec59007_1512_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1584842932223999))

@[reducible] noncomputable def ec59007_1512_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 15848429322279321598))

@[reducible] noncomputable def ec59007_1512_1_12 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2985002270759321599))

@[reducible] noncomputable def ec59007_1512_1_13 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 24215551999))

@[reducible] noncomputable def ec59007_1512_1_17 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 15869904158759321598))

@[reducible] noncomputable def ec59007_1512_1_22 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 24182783999))

@[reducible] noncomputable def ec59007_1512_1_23 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 131071))

@[reducible] noncomputable def ec59007_1512_1_24 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1586990415871999))

@[reducible] noncomputable def ec59007_1512_1_26 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2985002270759321598))

@[reducible] noncomputable def ec59007_1512_1_28 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535))

@[reducible] noncomputable def ec59007_1512_1_30 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec59007_1512_1_31 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 19660799))

@[reducible] noncomputable def ec59007_1512_1_33 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4554751999))

@[reducible] noncomputable def ec59007_1512_1_36 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec59007_1512_1_38 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

@[reducible] noncomputable def ec59007_1512_1_39 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 6553599))

@[reducible] noncomputable def ec59007_1512_1_41 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 15869904158759321599))

@[reducible] noncomputable def ec59007_1512_1_43 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12799))

@[reducible] noncomputable def ec59007_1512_1_44 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 298500227071999))

@[reducible] noncomputable def ec59007_1512_1_46 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3))

@[reducible] noncomputable def ec59007_1512_1_56 :
    Nat → Real :=
  fun (r : Nat) ↦ ec59007_1512_1_36 r

@[reducible] noncomputable def ec59007_1512_1_57 :
    Nat → Real :=
  fun (c : Nat) ↦ ec59007_1512_1_36 c

@[reducible] noncomputable def ec59007_1512_1_68 :
    Nat → Real :=
  fun (d : Nat) ↦ ec59007_1512_1_36 d

@[reducible] noncomputable def ec59007_1512_1_72 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec59007_1512_1_75 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec59007_1512_1_76 :
    Nat → Real :=
  fun (r : Nat) ↦ Real.log (ec59007_1512_1_56 r)

@[reducible] noncomputable def ec59007_1512_1_89 :
    Nat → Real :=
  fun (c : Nat) ↦ Real.log (ec59007_1512_1_57 c)

@[reducible] noncomputable def ec59007_1512_1_95 :
    Nat → Real :=
  fun (d : Nat) ↦ Real.log (ec59007_1512_1_68 d)

@[reducible] noncomputable def ec59007_1512_1_96 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))

@[reducible] noncomputable def ec59007_1512_1_100 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 995) (instOfNatNat (nat_lit 995))

@[reducible] noncomputable def ec59007_1512_1_102 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))

@[reducible] noncomputable def ec59007_1512_1_109 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))

@[reducible] noncomputable def ec59007_1512_1_114 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec59007_1512_1_115 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))

@[reducible] noncomputable def ec59007_1512_1_133 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec59007_1512_1_149 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec59007_1512_1_178 :
    Real → Real → Real :=
  @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd)

@[reducible] noncomputable def ec59007_1512_1_341 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec59007_1512_1_451 :
    Nat → Real :=
  fun (r : Nat) ↦ ec59007_1512_1_178 ec59007_1512_1_133 (ec59007_1512_1_76 r)

@[reducible] noncomputable def ec59007_1512_1_468 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec59007_1512_1_602 :
    Nat → Nat → Real :=
  fun (r c : Nat) ↦ ec59007_1512_1_178 (ec59007_1512_1_451 r) (ec59007_1512_1_89 c)

@[reducible] noncomputable def ec59007_1512_1_665 :
    Real :=
  ec59007_1512_1_341 ec59007_1512_1_468 ec59007_1512_1_75

@[reducible] noncomputable def ec59007_1512_1_725 :
    Nat → Nat → Nat → Real :=
  fun (r c d : Nat) ↦ ec59007_1512_1_178 (ec59007_1512_1_602 r c) (ec59007_1512_1_95 d)

@[reducible] noncomputable def ec59007_1512_1_4086 :
    Nat → Nat → Real :=
  fun (r c : Nat) ↦ ec59007_1512_1_602 r c

@[reducible] noncomputable def ec59007_1512_1_4096 :
    Nat → Nat → Nat → Real :=
  fun (r c d : Nat) ↦ ec59007_1512_1_725 r c d

@[reducible] noncomputable def ec59007_1512_1_4189 :
    Nat → Nat → Real :=
  fun (r c : Nat) ↦ ec59007_1512_1_4086 r c

@[reducible] noncomputable def ec59007_1512_1_4200 :
    Nat → Nat → Nat → Real :=
  fun (r c d : Nat) ↦ ec59007_1512_1_4096 r c d

@[reducible] noncomputable def ec59007_1512_1_4286 :
    Nat → Nat → Real :=
  fun (r c : Nat) ↦ ec59007_1512_1_4189 r c

@[reducible] noncomputable def ec59007_1512_1_4311 :
    Nat → Nat → Nat → Real :=
  fun (r c d : Nat) ↦ ec59007_1512_1_4200 r c d

@[reducible] noncomputable def ec59007_1931_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

@[reducible] noncomputable def ec59007_1931_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63103))

@[reducible] noncomputable def ec59007_1931_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3650722201599606783))

@[reducible] noncomputable def ec59007_1931_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 365072220159999))

@[reducible] noncomputable def ec59007_1931_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec59007_1931_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3276799))

@[reducible] noncomputable def ec59007_1931_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 7423))

@[reducible] noncomputable def ec59007_1931_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec59007_1931_1_13 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 5570559))

@[reducible] noncomputable def ec59007_1931_1_15 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 196607))

@[reducible] noncomputable def ec59007_1931_1_16 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def ec59007_1931_1_17 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec59007_1931_1_22 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1900543))

@[reducible] noncomputable def ec59007_1931_1_24 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def ec59007_1931_1_25 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535))

@[reducible] noncomputable def ec59007_1931_1_26 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 278524723199))

@[reducible] noncomputable def ec59007_1931_1_28 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 278527999))

@[reducible] noncomputable def ec59007_1931_1_30 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 182533962596332339199))

@[reducible] noncomputable def ec59007_1931_1_32 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12799))

@[reducible] noncomputable def ec59007_1931_1_37 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 5570559999))

@[reducible] noncomputable def ec59007_1931_1_62 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec59007_1931_1_63 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 90) (instOfNatNat (nat_lit 90))

@[reducible] noncomputable def ec59007_1931_1_64 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 21) (instOfNatNat (nat_lit 21))

@[reducible] noncomputable def ec59007_1931_1_65 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))

@[reducible] noncomputable def ec59007_1931_1_69 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))

@[reducible] noncomputable def ec59007_1931_1_72 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec59007_1931_1_75 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))

@[reducible] noncomputable def ec59007_1931_1_77 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec59007_1931_1_78 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))

@[reducible] noncomputable def ec59007_1931_1_89 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec59007_1931_1_99 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec59007_1931_1_135 :
    Real → Real → Real :=
  @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd)

@[reducible] noncomputable def ec59007_1931_1_138 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec59007_1931_1_151 :
    Real :=
  ec59007_1931_1_17 ec59007_1931_1_69

@[reducible] noncomputable def ec59007_1931_1_182 :
    Real → Real → Real :=
  @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid))

@[reducible] noncomputable def ec59007_1931_1_274 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec59007_1931_1_304 :
    Real → Real :=
  ec59007_1931_1_138 ec59007_1931_1_99

@[reducible] noncomputable def ec59007_1931_1_329 :
    Real → Real :=
  ec59007_1931_1_182 ec59007_1931_1_99

@[reducible] noncomputable def ec59007_1931_1_371 :
    Real :=
  @OfNat.ofNat Real (nat_lit 300) (@instOfNatAtLeastTwo Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 298) (instOfNatNat (nat_lit 298))))))

@[reducible] noncomputable def ec59007_1931_1_373 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc ec59007_1931_1_69)))

@[reducible] noncomputable def ec59007_1931_1_379 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec59007_1931_1_514 :
    Real :=
  ec59007_1931_1_274 ec59007_1931_1_379 ec59007_1931_1_77

end OAI.NumberTheory.ABC.Effective.Price
end

section
-- module Solutions.OAIQ842AE.Transcendence_Arith_Geometry_Transference
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A polynomial-loss transference principle, by hyperplane induction

We prove the estimates for Euclidean space and deduce the variant for
a complex matrix via an ellipsoid (image of Euclidean ball). This discharges
the TransferLaws assembly node.

For the Euclidean version we argue by induction on dimension n at scales
h fixed, primal radius n^(3/2)/h, dual radius √n h.

* If the group has a short nonzero vector (length ≤ 2n/h), project
  transversely. Dual tests for the projection are tests for the original;
  rounding along the segment contributes squared error ≤ (n/h)^2.
* If the group doesn't span, pass to a hyperplane after noting the target
  can have at most a small error in the transverse direction by the tests.
* Otherwise it's a lattice and Blichfeldt implies the existence of a short
  **dual** vector w (length ≤ h), made primitive. Translate the target by
  a lattice point to make its pairing with w small; by testing multiples of
  w it's even very small (≤ ‖w‖/h). Now intersect with the kernel of w,
  projecting the target into this hyperplane. A dual test here can be
  interpolated between two lifts differing by w that show up in the original
  test, establishing the induction hypothesis.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Real
open Module (Basis finrank)
open scoped Classical


open scoped RealInnerProductSpace

namespace TransferProof
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def Dual (Γ : Submodule ℤ E) (y : E) : Prop :=
  ∀ z ∈ Γ, ∃ n : ℤ, ⟪y, z⟫ = n

open Submodule

def Near (r : ℝ) := ∃ n : ℤ, |r-n| ≤ 1/8
def Hyp (n : ℕ) (h : ℝ) (Γ : Submodule ℤ E) (x : E) :=
  ∀ y, Dual Γ y → ‖y‖^2 ≤ n * h^2 → Near ⟪y, x⟫

def Claim (h : ℝ) (n : ℕ) : Prop :=
  ∀ {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F], finrank ℝ F = n →
  ∀ (Λ : Submodule ℤ F) (u : F), Hyp n h Λ u →
  ∃ z ∈ Λ, ‖u-z‖^2 * h^2 ≤ (n:ℝ)^3

open WithLp

open Matrix

end TransferProof

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Schanuel_TensorHeight_Powers
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Span bounds for restrictions of tensor powers
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

open scoped Classical

set_option maxHeartbeats 50000

variable {K S X Y : Type} [Field K] [NumberField K] [Fintype X] [Fintype Y]

def act (d : X × Y → ℤ) (v : X → K) (y : Y) : K :=
  ∑ x, v x * d (x, y)

/-! ### Bonds and their liquidity -/

universe u

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_DSLRealize
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bit bookkeeping: exposing bounded local equations

To turn the witness bits into a graph, expose a derivation as a finite
family of (possibly wide) local constraints with unique solution at
each given input.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open scoped Classical

variable {σ τ α β I : Type}
variable {w k l m : ℕ}

variable {J : Type}

namespace WirePlan

def extend (b : Bool) (u : I → Bool) : Option I → Bool :=
  (·.elim b u)

end WirePlan

/-! ### Grid constraints

For the Slab construction we turn the finite system of constraints into
a horizontal/vertical word system, still with unique trace. Each row carries
one bit (like the horizontal lines of a crossover grid), and each column,
a word. Consistency tests can happen at every intersection.

Compare `OAI/LinearAlgebra/SpectralBooks/GridPin`, e.g. GridPinTables,
for crossings carrying bits and implementing bipartite constraints/relations
for independent sets. We use the same layout with wider alphabets, and split
off this description layer from geometry.
-/

variable {b n : ℕ}

namespace WirePlan

abbrev Slot (w : ℕ) :=
  Option (Fin 2 ⊕ Unit ⊕ Unit ⊕ Fin (max 4 w))
abbrev Word (w : ℕ) := Slot w → Bool

abbrev smallQ (i : Fin 2) : Slot w := some (.inl i)
abbrev bitQ : Slot w := some (.inr (.inl ()))
abbrev rowQ : Slot w := some (.inr (.inr (.inl ())))
abbrev argQ (i : Fin (max 4 w)) : Slot w := some (.inr (.inr (.inr i)))

def score (v : Word w) : ℤ :=
  if v (smallQ 1) then -1 else if v (smallQ 0) then 1 else 0

end WirePlan

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_DiskRouting
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Routing boundary flows and a minor sparsity estimate

For the sparsity estimate see the last two sections.

Every connected port map, irrespective of genus, allows routing arbitrary
zero-sum flows on its exposed stubs in *some* boundary order, achieving the
corresponding area exactly. The routing can be taken linear.

We simply merge the cyclic words at vertices along a spanning tree, using
the rotation given by port order, and setting non-tree edges to zero.
-/

section
noncomputable section

/-! ## Contraction lemma

For the sparse-minor bound we need a linear version of patch replacement,
where each patch is collapsed to a single high-valence vertex. A low rank
bound (`Limited`) passes to the contracted graph with an appropriate choice
of cyclic words. -/

/-! ## Simple minor edge bound

Here we give a direct proof, bypassing Euler's formula.

Take independent uniform colors (red, green, blue) at vertices. In each red
vertex list, group the neighbors two at a time. A green-blue pair is a slot.
Given parameters, one scalar per slot, we send the first flow (x-coordinate)
along red-green edges corresponding to slots, and the second flow along
red-blue edges, using the slot parameter in both cases.

Crucially, total signed area is **positive definite** in the parameters:
at each red vertex each slot contributes a square and different slots don't
interact. At every other vertex one of the flows is absent, so area is zero.

Thus the linear constraints for balancing and testing the flows must be
injective: if they vanish we'd have total area zero. This bounds the number
of slots by 2·(number of relevant vertices) + k, controlling total list
length after averaging over colors.
-/

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor

variable {I : Type}

def slots (c : I → Fin 3) (i : I) : List I → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: l =>
    slots c i l + if c i = 0 ∧ c a = 1 ∧ c b = 2 then 1 else 0

def checks (s : Finset I) (l : I → List I) :
    (I → I → ℚ) →ₗ[ℚ] (↥s → ℚ) where
  toFun x i := ((l i).map (x i)).sum
  map_add' _ _ := funext fun _ => List.sum_map_add
  map_smul' _ _ := funext fun _ => List.sum_map_mul_left ..

open Finset

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor
end
end
end


