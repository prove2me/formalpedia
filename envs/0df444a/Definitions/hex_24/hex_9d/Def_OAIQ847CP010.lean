-- Prove2me | Definitions.hex_24.hex_9d.Def_OAIQ847CP010
-- name    : OAIQ847CP010
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T22:15:59.03913+00:00
-- url     : https://prove2.me/theorems/249d8cec-9ca4-580c-8601-556f810f1378
-- title:
--   Definitions bundle OAIQ847CP010 of the split of OpenAI, Curve-period approximation and subspace results (openai/math family 382, Lean-only)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.Transcendence.CurvePeriods.irrationality_exponent`, `OAI.NumberTheory.Transcendence.CurvePeriods.polynomial_approximation`, `OAI.NumberTheory.Transcendence.CurvePeriods.simultaneous_approximation`, `OAI.NumberTheory.Transcendence.CurvePeriods.projective_subspace`, `OAI.NumberTheory.Transcendence.CurvePeriods.integer_subspace`, `OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.polynomial_approximation` and `OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.simultaneous_approximation`, carved from OpenAI's openai/math development (OpenAI, *Curve-period approximation and subspace results (openai/math family 382, Lean-only)*, OpenAI Math Release, December 12, 2026, result family 382, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 662 declarations of OpenAI's Lean: 660 definitions, 1 inductive type or structure and 1 other declaration. The definitions and types are `OAI.NumberTheory.Transcendence.Batcher.pulseBlock`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1786_1_102`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1786_1_103`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1786_1_104`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1786_1_109`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1786_1_115`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1786_1_116`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1786_1_118`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1786_1_121`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1786_1_172`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1786_1_251`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1786_1_263`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1786_1_274`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1786_1_34`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1786_1_35`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1786_1_36`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1786_1_74`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1786_1_78`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_2713_1_158`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_2713_1_167`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_2713_1_178`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_2713_1_24`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_2713_1_25`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_2713_1_28`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_2713_1_31`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_2713_1_54`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_2713_1_68`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_2713_1_69`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_2713_1_72`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_2713_1_73`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_2713_1_74`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_2713_1_75`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_2713_1_77`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_2926_1_127`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_2926_1_130`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_2926_1_143`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_2926_1_41`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_2926_1_44`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_2926_1_45`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_2926_1_46` and 621 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`Transcendence_Arith_Gauge_Basic`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Gauge/Basic.lean), [`Transcendence_Mobile_Good`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Mobile/Good.lean), [`Transcendence_Mobile_Scales`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Mobile/Scales.lean), [`Transcendence_Mobile_Steps`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Mobile/Steps.lean), [`Transcendence_Mobile_Transfer`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Mobile/Transfer.lean), [`Transcendence_Shared_Batcher`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Shared/Batcher.lean), [`Transcendence_Shared_SpectralBooks_Energy`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Shared/SpectralBooks/Energy.lean), [`Transcendence_Shared_SpectralBooks_Fermion`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Shared/SpectralBooks/Fermion.lean), [`Transcendence_Shared_SpectralBooks_Kernel`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Shared/SpectralBooks/Kernel.lean), [`Transcendence_Tensor_Diagonal_DSLRealize`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/DSLRealize.lean), [`Transcendence_Tensor_Diagonal_DiskRouting`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/DiskRouting.lean).
--
--   **Imports.** It imports the bundles `OAIQ847CP001`, `OAIQ847CP002`, `OAIQ847CP003` and `OAIQ847CP004` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ847CP015` and `OAIQ847CP017`; the proofs of `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.KeyFromBridge.assembled_q847`, `OAI.NumberTheory.Transcendence.CurvePeriods.FrameTransfer.assembled_q847`, `OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.polynomial_approximation`, `OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.simultaneous_approximation`, `OAI.NumberTheory.Transcendence.CurvePeriods.Reduction.assembled_q847`, `OAI.NumberTheory.Transcendence.CurvePeriods.integer_subspace`, `OAI.NumberTheory.Transcendence.CurvePeriods.irrationality_exponent`, `OAI.NumberTheory.Transcendence.CurvePeriods.polynomial_approximation`, `OAI.NumberTheory.Transcendence.CurvePeriods.projective_subspace`, `OAI.NumberTheory.Transcendence.CurvePeriods.simultaneous_approximation`, `OAI.NumberTheory.Transcendence.Curves.Cover.Economy.economical_q847`, `OAI.NumberTheory.Transcendence.Curves.RCost.DetCost.assembled_q847`, `OAI.NumberTheory.Transcendence.Curves.RCost.Short.Deck.longer_q847`, `OAI.NumberTheory.Transcendence.Curves.RCost.Short.Joint.along_q847`, `OAI.NumberTheory.Transcendence.Curves.RCost.Short.Joint.image_cost_q847`, `OAI.NumberTheory.Transcendence.Curves.RCost.Short.exists_joint_q847`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseA.assemblyStep_q847` and `OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostDiagonal.assembled_q847`.
-- source:
--   OpenAI, Curve-period approximation and subspace results (openai/math family 382, Lean-only), OpenAI Math Release, December 12, 2026, https://github.com/openai/math (result family 382; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/382.md; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.Fin
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.Sym.Card
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Order.MinMax
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Instances.Matrix
import Definitions.hex_af.hex_47.Def_OAIQ847CP001
import Definitions.hex_96.hex_79.Def_OAIQ847CP002
import Definitions.hex_6a.hex_1d.Def_OAIQ847CP003
import Definitions.hex_91.hex_9c.Def_OAIQ847CP004

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Gauge_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-!
# Basic gauge calculus
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

open Real
open Module (Basis finrank)
open scoped Classical TensorProduct

variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {ι : Type*}

/-! ## Archimedean losses -/

/-! ## Light functions -/

export Laws (light_arch light_log mean_mono mean_arch mean_mul mean_add product_formula)

/-! ## Local seminorms -/

/-! ## Local gauges -/

/-! ## Global gauges -/

/-! ## Sup and test gauges -/

/-! ## Estimates via a basis -/

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Mobile_Scales
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Scale comparisons, format estimates and terminal compilation -/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open MatrixApprox Compiler
open Real (exp log)

@[reducible] noncomputable def ec99905_771_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17177120410173440) (nat_lit 1)

@[reducible] noncomputable def ec99905_771_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4980740) (nat_lit 1)

@[reducible] noncomputable def ec99905_771_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7077892) (nat_lit 1)

@[reducible] noncomputable def ec99905_771_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4718596) (nat_lit 1)

@[reducible] noncomputable def ec99905_771_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) (nat_lit 1)

@[reducible] noncomputable def ec99905_771_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26214662148) (nat_lit 1)

@[reducible] noncomputable def ec99905_771_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)

@[reducible] noncomputable def ec99905_771_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4980740) ec99905_771_1_4

@[reducible] noncomputable def ec99905_771_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) ec99905_771_1_11

@[reducible] noncomputable def ec99905_771_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17177120410173440) ec99905_771_1_3

@[reducible] noncomputable def ec99905_771_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4718596) ec99905_771_1_8

@[reducible] noncomputable def ec99905_771_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7077892) ec99905_771_1_7

@[reducible] noncomputable def ec99905_771_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec99905_771_1_9

@[reducible] noncomputable def ec99905_771_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26214662148) ec99905_771_1_10

@[reducible] noncomputable def ec99905_771_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4980740) ec99905_771_1_14

@[reducible] noncomputable def ec99905_771_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17177120410173440) ec99905_771_1_16

@[reducible] noncomputable def ec99905_771_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26214662148) ec99905_771_1_21

@[reducible] noncomputable def ec99905_771_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) ec99905_771_1_15

@[reducible] noncomputable def ec99905_771_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec99905_771_1_20

@[reducible] noncomputable def ec99905_771_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7077892) ec99905_771_1_18

@[reducible] noncomputable def ec99905_771_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4718596) ec99905_771_1_17

@[reducible] noncomputable def ec99905_771_1_34 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_771_1_27

@[reducible] noncomputable def ec99905_771_1_35 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_771_1_33

@[reducible] noncomputable def ec99905_771_1_36 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_771_1_30

@[reducible] noncomputable def ec99905_771_1_37 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_771_1_30

@[reducible] noncomputable def ec99905_771_1_38 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_771_1_28

@[reducible] noncomputable def ec99905_771_1_39 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_771_1_31

@[reducible] noncomputable def ec99905_771_1_40 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_771_1_32

@[reducible] noncomputable def ec99905_771_1_42 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_771_1_24

@[reducible] noncomputable def ec99905_771_1_43 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_771_1_32

@[reducible] noncomputable def ec99905_771_1_46 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_771_1_33

@[reducible] noncomputable def ec99905_771_1_47 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6552551424) ec99905_771_1_24

@[reducible] noncomputable def ec99905_771_1_48 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100000) ec99905_771_1_24

@[reducible] noncomputable def ec99905_771_1_49 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_771_1_27

@[reducible] noncomputable def ec99905_771_1_51 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_771_1_31

@[reducible] noncomputable def ec99905_771_1_52 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048577) ec99905_771_1_24

@[reducible] noncomputable def ec99905_771_1_53 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_771_1_28

@[reducible] noncomputable def ec99905_771_1_54 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec99905_771_1_24

@[reducible] noncomputable def ec99905_771_1_56 :
    Nat :=
  ec99905_771_1_37 (nat_lit 1)

@[reducible] noncomputable def ec99905_771_1_57 :
    Nat :=
  ec99905_771_1_51 (nat_lit 1)

@[reducible] noncomputable def ec99905_771_1_58 :
    Nat :=
  ec99905_771_1_53 (nat_lit 1)

@[reducible] noncomputable def ec99905_771_1_59 :
    Nat :=
  ec99905_771_1_49 (nat_lit 1)

@[reducible] noncomputable def ec99905_771_1_61 :
    Nat :=
  ec99905_771_1_39 (nat_lit 1)

@[reducible] noncomputable def ec99905_771_1_63 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4980740) ec99905_771_1_26

@[reducible] noncomputable def ec99905_771_1_65 :
    Nat :=
  ec99905_771_1_43 (nat_lit 1)

@[reducible] noncomputable def ec99905_771_1_66 :
    Nat :=
  ec99905_771_1_40 (nat_lit 1)

@[reducible] noncomputable def ec99905_771_1_67 :
    Nat :=
  ec99905_771_1_36 (nat_lit 1)

@[reducible] noncomputable def ec99905_771_1_68 :
    Nat :=
  ec99905_771_1_38 (nat_lit 1)

@[reducible] noncomputable def ec99905_771_1_69 :
    Nat :=
  ec99905_771_1_35 (nat_lit 1)

@[reducible] noncomputable def ec99905_771_1_70 :
    Nat :=
  ec99905_771_1_34 (nat_lit 1)

@[reducible] noncomputable def ec99905_771_1_71 :
    Nat :=
  ec99905_771_1_46 (nat_lit 1)

@[reducible] noncomputable def ec99905_771_1_72 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_771_1_63

@[reducible] noncomputable def ec99905_771_1_73 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_771_1_63

@[reducible] noncomputable def ec99905_771_1_76 :
    Nat :=
  ec99905_771_1_35 ec99905_771_1_8

@[reducible] noncomputable def ec99905_771_1_79 :
    Nat :=
  ec99905_771_1_37 ec99905_771_1_11

@[reducible] noncomputable def ec99905_771_1_80 :
    Nat :=
  ec99905_771_1_36 ec99905_771_1_11

@[reducible] noncomputable def ec99905_771_1_81 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_771_1_61

@[reducible] noncomputable def ec99905_771_1_82 :
    Nat :=
  ec99905_771_1_46 ec99905_771_1_8

@[reducible] noncomputable def ec99905_771_1_83 :
    Nat :=
  ec99905_771_1_43 ec99905_771_1_7

@[reducible] noncomputable def ec99905_771_1_84 :
    Nat :=
  ec99905_771_1_49 ec99905_771_1_3

@[reducible] noncomputable def ec99905_771_1_85 :
    Nat :=
  ec99905_771_1_34 ec99905_771_1_3

@[reducible] noncomputable def ec99905_771_1_86 :
    Nat :=
  ec99905_771_1_72 (nat_lit 1)

@[reducible] noncomputable def ec99905_771_1_88 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec99905_771_1_56

@[reducible] noncomputable def ec99905_771_1_89 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec99905_771_1_68

@[reducible] noncomputable def ec99905_771_1_90 :
    Nat :=
  ec99905_771_1_40 ec99905_771_1_7

@[reducible] noncomputable def ec99905_771_1_91 :
    Nat :=
  Nat.mul (nat_lit 6552551424) ec99905_771_1_70

@[reducible] noncomputable def ec99905_771_1_92 :
    Nat :=
  ec99905_771_1_38 ec99905_771_1_10

@[reducible] noncomputable def ec99905_771_1_93 :
    Nat :=
  ec99905_771_1_73 (nat_lit 1)

@[reducible] noncomputable def ec99905_771_1_94 :
    Nat :=
  Nat.mul (nat_lit 1048577) ec99905_771_1_59

@[reducible] noncomputable def ec99905_771_1_97 :
    Nat :=
  Nat.mul (nat_lit 100000) ec99905_771_1_58

@[reducible] noncomputable def ec99905_771_1_98 :
    Nat :=
  Nat.mul (nat_lit 1048577) ec99905_771_1_65

@[reducible] noncomputable def ec99905_771_1_99 :
    Nat :=
  Nat.mul (nat_lit 1048577) ec99905_771_1_71

@[reducible] noncomputable def ec99905_771_1_100 :
    Nat :=
  ec99905_771_1_51 ec99905_771_1_9

@[reducible] noncomputable def ec99905_771_1_101 :
    Nat :=
  ec99905_771_1_53 ec99905_771_1_10

@[reducible] noncomputable def ec99905_771_1_102 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_771_1_59

@[reducible] noncomputable def ec99905_771_1_106 :
    Nat :=
  Nat.mul (nat_lit 65536) ec99905_771_1_76

@[reducible] noncomputable def ec99905_771_1_107 :
    Nat :=
  ec99905_771_1_73 ec99905_771_1_4

@[reducible] noncomputable def ec99905_771_1_108 :
    Nat :=
  ec99905_771_1_40 ec99905_771_1_18

@[reducible] noncomputable def ec99905_771_1_109 :
    Nat :=
  ec99905_771_1_46 ec99905_771_1_17

@[reducible] noncomputable def ec99905_771_1_110 :
    Nat :=
  ec99905_771_1_39 ec99905_771_1_20

@[reducible] noncomputable def ec99905_771_1_111 :
    Nat :=
  ec99905_771_1_49 ec99905_771_1_16

@[reducible] noncomputable def ec99905_771_1_112 :
    Nat :=
  ec99905_771_1_51 ec99905_771_1_20

@[reducible] noncomputable def ec99905_771_1_113 :
    Nat :=
  ec99905_771_1_37 ec99905_771_1_15

@[reducible] noncomputable def ec99905_771_1_114 :
    Nat :=
  Nat.mul (nat_lit 1048577) ec99905_771_1_86

@[reducible] noncomputable def ec99905_771_1_115 :
    Nat :=
  ec99905_771_1_43 ec99905_771_1_18

@[reducible] noncomputable def ec99905_771_1_116 :
    Nat :=
  ec99905_771_1_36 ec99905_771_1_15

@[reducible] noncomputable def ec99905_771_1_117 :
    Nat :=
  ec99905_771_1_35 ec99905_771_1_17

@[reducible] noncomputable def ec99905_771_1_118 :
    Nat :=
  ec99905_771_1_34 ec99905_771_1_16

@[reducible] noncomputable def ec99905_771_1_119 :
    Nat :=
  ec99905_771_1_72 ec99905_771_1_4

@[reducible] noncomputable def ec99905_771_1_120 :
    Nat :=
  ec99905_771_1_38 ec99905_771_1_21

@[reducible] noncomputable def ec99905_771_1_121 :
    Nat :=
  Nat.mul (nat_lit 10) ec99905_771_1_90

@[reducible] noncomputable def ec99905_771_1_122 :
    Nat :=
  Nat.mul (nat_lit 65536) ec99905_771_1_101

@[reducible] noncomputable def ec99905_771_1_123 :
    Nat :=
  Nat.mul (nat_lit 655360) ec99905_771_1_85

@[reducible] noncomputable def ec99905_771_1_124 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4294280100184062)) ec99905_771_1_102

@[reducible] noncomputable def ec99905_771_1_126 :
    Nat :=
  Nat.mul (nat_lit 1000) ec99905_771_1_110

@[reducible] noncomputable def ec99905_771_1_127 :
    Nat :=
  Nat.mul (nat_lit 65536) ec99905_771_1_108

@[reducible] noncomputable def ec99905_771_1_128 :
    Nat :=
  Nat.mul (nat_lit 65536) ec99905_771_1_116

@[reducible] noncomputable def ec99905_771_1_130 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_771_1_119

@[reducible] noncomputable def ec99905_771_1_131 :
    Nat :=
  ec99905_771_1_73 ec99905_771_1_14

@[reducible] noncomputable def ec99905_771_1_132 :
    Nat :=
  ec99905_771_1_72 ec99905_771_1_14

@[reducible] noncomputable def ec99905_771_1_134 :
    Nat :=
  ec99905_771_1_73 ec99905_771_1_26

@[reducible] noncomputable def ec99905_771_1_135 :
    Nat :=
  ec99905_771_1_72 ec99905_771_1_26

@[reducible] noncomputable def ec99905_771_1_136 :
    Nat :=
  ec99905_771_1_2 ec99905_771_1_130

@[reducible] noncomputable def ec99905_771_1_138 :
    Nat :=
  Nat.mul (nat_lit 65536) ec99905_771_1_134

@[reducible] noncomputable def ec99905_771_1_139 :
    Real :=
  Real.exp ec99905_771_1_137

@[reducible] noncomputable def ec99905_771_1_142 :
    Nat :=
  Nat.add ec99905_771_1_80 ec99905_771_1_56

@[reducible] noncomputable def ec99905_771_1_145 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_771_1_139

@[reducible] noncomputable def ec99905_771_1_149 :
    Nat :=
  Nat.add ec99905_771_1_79 ec99905_771_1_88

@[reducible] noncomputable def ec99905_771_1_151 :
    Nat :=
  Nat.add ec99905_771_1_97 ec99905_771_1_92

@[reducible] noncomputable def ec99905_771_1_158 :
    Nat :=
  Nat.add ec99905_771_1_117 ec99905_771_1_82

@[reducible] noncomputable def ec99905_771_1_159 :
    Nat :=
  Nat.add ec99905_771_1_120 ec99905_771_1_89

@[reducible] noncomputable def ec99905_771_1_160 :
    Nat :=
  Nat.add ec99905_771_1_91 ec99905_771_1_111

@[reducible] noncomputable def ec99905_771_1_161 :
    Nat :=
  Nat.add ec99905_771_1_118 ec99905_771_1_84

@[reducible] noncomputable def ec99905_771_1_163 :
    Nat :=
  Nat.add ec99905_771_1_123 ec99905_771_1_94

@[reducible] noncomputable def ec99905_771_1_165 :
    Nat :=
  Nat.add ec99905_771_1_106 ec99905_771_1_99

@[reducible] noncomputable def ec99905_771_1_166 :
    Nat :=
  Nat.add ec99905_771_1_81 ec99905_771_1_112

@[reducible] noncomputable def ec99905_771_1_168 :
    Nat :=
  ec99905_771_1_2 ec99905_771_1_151

@[reducible] noncomputable def ec99905_771_1_169 :
    Nat :=
  Nat.add ec99905_771_1_127 ec99905_771_1_98

@[reducible] noncomputable def ec99905_771_1_170 :
    Nat :=
  Nat.add ec99905_771_1_121 ec99905_771_1_115

@[reducible] noncomputable def ec99905_771_1_172 :
    Nat :=
  Nat.add ec99905_771_1_126 ec99905_771_1_100

@[reducible] noncomputable def ec99905_771_1_173 :
    Nat :=
  ec99905_771_1_2 ec99905_771_1_158

@[reducible] noncomputable def ec99905_771_1_174 :
    Nat :=
  ec99905_771_1_0 ec99905_771_1_160

@[reducible] noncomputable def ec99905_771_1_175 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999)) ec99905_771_1_166

@[reducible] noncomputable def ec99905_771_1_176 :
    Nat :=
  ec99905_771_1_0 ec99905_771_1_161

@[reducible] noncomputable def ec99905_771_1_177 :
    Nat :=
  Nat.add ec99905_771_1_107 ec99905_771_1_131

@[reducible] noncomputable def ec99905_771_1_178 :
    Nat :=
  ec99905_771_1_2 ec99905_771_1_170

@[reducible] noncomputable def ec99905_771_1_180 :
    Nat :=
  Nat.add ec99905_771_1_138 ec99905_771_1_114

@[reducible] noncomputable def ec99905_771_1_185 :
    Nat :=
  Nat.add ec99905_771_1_128 ec99905_771_1_149

@[reducible] noncomputable def ec99905_771_1_187 :
    Nat :=
  Nat.add ec99905_771_1_122 ec99905_771_1_159

@[reducible] noncomputable def ec99905_771_1_191 :
    Nat :=
  Nat.add ec99905_771_1_124 ec99905_771_1_176

@[reducible] noncomputable def ec99905_771_1_193 :
    Nat :=
  Nat.add ec99905_771_1_177 ec99905_771_1_135

@[reducible] noncomputable def ec99905_771_1_195 :
    Nat :=
  ec99905_771_1_2 ec99905_771_1_193

@[reducible] noncomputable def ec99905_771_1_199 :
    Nat :=
  Nat.add ec99905_771_1_163 ec99905_771_1_174

@[reducible] noncomputable def ec99905_771_1_234 :
    Nat :=
  Nat.add ec99905_771_1_180 ec99905_771_1_195

@[reducible] noncomputable def ec99905_1511_1_59 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec99905_1511_1_40

@[reducible] noncomputable def ec99905_1511_1_60 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec99905_1511_1_40

@[reducible] noncomputable def ec99905_1511_1_63 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_1511_1_40

@[reducible] noncomputable def ec99905_1511_1_66 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100000) ec99905_1511_1_40

@[reducible] noncomputable def ec99905_1511_1_67 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec99905_1511_1_40

@[reducible] noncomputable def ec99905_1511_1_73 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec99905_1511_1_40

@[reducible] noncomputable def ec99905_1511_1_74 :
    Real :=
  ec99905_1511_1_14 ec99905_1511_1_36

@[reducible] noncomputable def ec99905_1511_1_179 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec99905_1511_1_182 :
    Real :=
  Real.exp ec99905_1511_1_179

@[reducible] noncomputable def ec99905_1511_1_200 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_1511_1_182

@[reducible] noncomputable def ec99905_1801_1_37 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec99905_1801_1_25

@[reducible] noncomputable def ec99905_1801_1_39 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) ec99905_1801_1_25

@[reducible] noncomputable def ec99905_1801_1_41 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_1801_1_25

@[reducible] noncomputable def ec99905_1801_1_42 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec99905_1801_1_25

@[reducible] noncomputable def ec99905_1801_1_46 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec99905_1801_1_25

@[reducible] noncomputable def ec99905_1892_1_39 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec99905_1892_1_41 :
    Real :=
  Real.exp ec99905_1892_1_39

@[reducible] noncomputable def ec99905_1892_1_48 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_1892_1_41

@[reducible] noncomputable def ec99905_2041_1_133 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4611686018427397865472) ec99905_2041_1_88

@[reducible] noncomputable def ec99905_2041_1_134 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 184467440737095516160) ec99905_2041_1_88

@[reducible] noncomputable def ec99905_2041_1_135 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 833) ec99905_2041_1_88

@[reducible] noncomputable def ec99905_2041_1_142 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4722366482869650313939879) ec99905_2041_1_88

@[reducible] noncomputable def ec99905_2041_1_145 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 9223372036854785769472) ec99905_2041_1_88

@[reducible] noncomputable def ec99905_2041_1_146 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 9961472) ec99905_2041_1_88

@[reducible] noncomputable def ec99905_2041_1_148 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 11) ec99905_2041_1_88

@[reducible] noncomputable def ec99905_2041_1_149 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec99905_2041_1_88

@[reducible] noncomputable def ec99905_2041_1_150 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5957) ec99905_2041_1_88

@[reducible] noncomputable def ec99905_2041_1_156 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec99905_2041_1_88

@[reducible] noncomputable def ec99905_2041_1_159 :
    Real :=
  ec99905_2041_1_17 ec99905_2041_1_77

@[reducible] noncomputable def ec99905_2041_1_160 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 552) ec99905_2041_1_88

@[reducible] noncomputable def ec99905_2041_1_161 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec99905_2041_1_88

@[reducible] noncomputable def ec99905_2041_1_163 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6552551424) ec99905_2041_1_88

@[reducible] noncomputable def ec99905_2041_1_166 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec99905_2041_1_88

@[reducible] noncomputable def ec99905_2041_1_167 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_2041_1_88

@[reducible] noncomputable def ec99905_2041_1_169 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100000) ec99905_2041_1_88

@[reducible] noncomputable def ec99905_2041_1_170 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec99905_2041_1_88

@[reducible] noncomputable def ec99905_2041_1_171 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4722366482869650313930919) ec99905_2041_1_88

@[reducible] noncomputable def ec99905_2041_1_504 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec99905_2041_1_514 :
    Real :=
  Real.exp ec99905_2041_1_504

@[reducible] noncomputable def ec99905_2041_1_532 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_2041_1_514

@[reducible] noncomputable def ec99905_2545_1_11 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 25) (nat_lit 1)

@[reducible] noncomputable def ec99905_2545_1_12 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec99905_2545_1_13 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec99905_2545_1_14 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 200) (nat_lit 1)

@[reducible] noncomputable def ec99905_2545_1_27 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec99905_2545_1_12

@[reducible] noncomputable def ec99905_2545_1_80 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec99905_2545_1_83 :
    Real :=
  Real.exp ec99905_2545_1_80

@[reducible] noncomputable def ec99905_2545_1_92 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_2545_1_83

@[reducible] noncomputable def ec99905_2639_1_53 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2639_1_26 m)

@[reducible] noncomputable def ec99905_2639_1_85 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec99905_2639_1_49

@[reducible] noncomputable def ec99905_2639_1_87 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2993) ec99905_2639_1_49

@[reducible] noncomputable def ec99905_2639_1_91 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 92831744) ec99905_2639_1_49

@[reducible] noncomputable def ec99905_2639_1_92 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec99905_2639_1_49

@[reducible] noncomputable def ec99905_2639_1_98 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_2639_1_49

@[reducible] noncomputable def ec99905_2639_1_100 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) ec99905_2639_1_49

@[reducible] noncomputable def ec99905_2639_1_104 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec99905_2639_1_49

@[reducible] noncomputable def ec99905_2639_1_105 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6083815931904) ec99905_2639_1_49

@[reducible] noncomputable def ec99905_2639_1_128 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_2639_1_104

@[reducible] noncomputable def ec99905_2639_1_242 :
    Real :=
  Real.exp ec99905_2639_1_232

@[reducible] noncomputable def ec99905_2639_1_257 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_2639_1_242

@[reducible] noncomputable def ec99905_3645_1_28 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec99905_3645_1_93 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec99905_3645_1_55

@[reducible] noncomputable def ec99905_3645_1_96 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec99905_3645_1_55

@[reducible] noncomputable def ec99905_3645_1_101 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5505024) ec99905_3645_1_55

@[reducible] noncomputable def ec99905_3645_1_104 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_3645_1_55

@[reducible] noncomputable def ec99905_3645_1_107 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 27525120) ec99905_3645_1_55

@[reducible] noncomputable def ec99905_3645_1_108 :
    Real :=
  ec99905_3645_1_19 ec99905_3645_1_30

@[reducible] noncomputable def ec99905_3645_1_109 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec99905_3645_1_55

@[reducible] noncomputable def ec99905_3645_1_113 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1803885215744) ec99905_3645_1_55

@[reducible] noncomputable def ec99905_3645_1_118 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec99905_3645_1_55

@[reducible] noncomputable def ec99905_5177_1_62 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec99905_5177_1_45

@[reducible] noncomputable def ec99905_5177_1_66 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_5177_1_45

@[reducible] noncomputable def ec99905_5177_1_71 :
    Real :=
  ec99905_5177_1_13 ec99905_5177_1_32

@[reducible] noncomputable def ec99905_5177_1_72 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec99905_5177_1_45

@[reducible] noncomputable def ec99905_5177_1_74 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100000) ec99905_5177_1_45

@[reducible] noncomputable def ec99905_5177_1_76 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec99905_5177_1_45

@[reducible] noncomputable def ec99905_5177_1_77 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec99905_5177_1_45

@[reducible] noncomputable def ec99905_5177_1_173 :
    Real :=
  Real.exp ec99905_5177_1_164

@[reducible] noncomputable def ec99905_5177_1_188 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_5177_1_173

@[reducible] noncomputable def ec99905_5981_1_38 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec99905_5981_1_25

@[reducible] noncomputable def ec99905_5981_1_41 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100000) ec99905_5981_1_25

@[reducible] noncomputable def ec99905_5981_1_42 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_5981_1_25

@[reducible] noncomputable def ec99905_5981_1_44 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec99905_5981_1_25

@[reducible] noncomputable def ec99905_5981_1_100 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec99905_5981_1_104 :
    Real :=
  Real.exp ec99905_5981_1_100

@[reducible] noncomputable def ec99905_5981_1_109 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_5981_1_104

@[reducible] noncomputable def ec99905_6225_1_80 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_6225_1_54

@[reducible] noncomputable def ec99905_6225_1_82 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100000) ec99905_6225_1_54

@[reducible] noncomputable def ec99905_6225_1_83 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec99905_6225_1_54

@[reducible] noncomputable def ec99905_6225_1_84 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec99905_6225_1_54

@[reducible] noncomputable def ec99905_6225_1_85 :
    (X : Type) → Fintype X → Real :=
  fun (X : Type) (ec_h1 : Fintype X) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_6225_1_44 X ec_h1)

@[reducible] noncomputable def ec99905_6225_1_86 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec99905_6225_1_54

@[reducible] noncomputable def ec99905_6225_1_87 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec99905_6225_1_54

@[reducible] noncomputable def ec99905_6225_1_199 :
    Real :=
  Real.exp ec99905_6225_1_192

@[reducible] noncomputable def ec99905_6225_1_211 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_6225_1_199

@[reducible] noncomputable def ec99905_7019_1_44 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_7019_1_32

@[reducible] noncomputable def ec99905_7019_1_45 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec99905_7019_1_32

@[reducible] noncomputable def ec99905_7019_1_49 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec99905_7019_1_32

@[reducible] noncomputable def ec99905_7019_1_54 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100000) ec99905_7019_1_32

@[reducible] noncomputable def ec99905_7019_1_57 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec99905_7019_1_32

@[reducible] noncomputable def ec99905_7019_1_58 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec99905_7019_1_32

@[reducible] noncomputable def ec99905_7019_1_119 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec99905_7019_1_121 :
    Real :=
  Real.exp ec99905_7019_1_119

@[reducible] noncomputable def ec99905_7019_1_126 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_7019_1_121

/-! ## Rank losses -/

@[reducible] noncomputable def ec99905_8209_1_46 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 3) (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_47 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 4) (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_48 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 6) (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_49 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_50 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_72 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_8209_1_49

@[reducible] noncomputable def ec99905_8209_1_88 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec99905_8209_1_50

@[reducible] noncomputable def ec99905_8209_1_148 :
    Real :=
  ec99905_8209_1_20 ec99905_8209_1_78

@[reducible] noncomputable def ec99905_8209_1_154 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec99905_8209_1_86

@[reducible] noncomputable def ec99905_8209_1_156 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec99905_8209_1_86

@[reducible] noncomputable def ec99905_8209_1_158 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1580546916352) ec99905_8209_1_86

@[reducible] noncomputable def ec99905_8209_1_160 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec99905_8209_1_86

@[reducible] noncomputable def ec99905_8209_1_161 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) ec99905_8209_1_86

@[reducible] noncomputable def ec99905_8209_1_162 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_8209_1_86

@[reducible] noncomputable def ec99905_8209_1_163 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec99905_8209_1_86

@[reducible] noncomputable def ec99905_8209_1_165 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec99905_8209_1_86

@[reducible] noncomputable def ec99905_8209_1_169 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 24117248) ec99905_8209_1_86

@[reducible] noncomputable def ec99905_8209_1_174 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec99905_8209_1_86

@[reducible] noncomputable def ec99905_8209_1_175 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) ec99905_8209_1_86

@[reducible] noncomputable def ec99905_8209_1_177 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12058624) ec99905_8209_1_86

@[reducible] noncomputable def ec99905_8209_1_439 :
    Real :=
  Real.exp ec99905_8209_1_424

@[reducible] noncomputable def ec99905_8209_1_478 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_8209_1_439

/-! ## Precision costs at the sample scale -/

@[reducible] noncomputable def ec99905_8566_1_18 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec99905_8566_1_14

@[reducible] noncomputable def ec99905_8828_1_31 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 25) (nat_lit 1)

@[reducible] noncomputable def ec99905_8828_1_34 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 200) (nat_lit 1)

@[reducible] noncomputable def ec99905_8828_1_35 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1) (nat_lit 10)

@[reducible] noncomputable def ec99905_8828_1_37 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec99905_8828_1_39 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10) (nat_lit 1)

@[reducible] noncomputable def ec99905_8828_1_49 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_8828_1_39

@[reducible] noncomputable def ec99905_8828_1_68 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec99905_8828_1_37

@[reducible] noncomputable def ec99905_8828_1_69 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec99905_8828_1_37

@[reducible] noncomputable def ec99905_8828_1_90 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec99905_8828_1_61

@[reducible] noncomputable def ec99905_8828_1_92 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec99905_8828_1_61

@[reducible] noncomputable def ec99905_8828_1_94 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18) ec99905_8828_1_61

@[reducible] noncomputable def ec99905_8828_1_98 :
    Real :=
  ec99905_8828_1_12 ec99905_8828_1_59

@[reducible] noncomputable def ec99905_8828_1_101 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec99905_8828_1_61

@[reducible] noncomputable def ec99905_8828_1_103 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec99905_8828_1_61

@[reducible] noncomputable def ec99905_8828_1_105 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_8828_1_61

@[reducible] noncomputable def ec99905_8828_1_106 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec99905_8828_1_61

@[reducible] noncomputable def ec99905_8828_1_107 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100000) ec99905_8828_1_61

@[reducible] noncomputable def ec99905_8828_1_153 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_8828_1_68 ec99905_8828_1_31

@[reducible] noncomputable def ec99905_8828_1_222 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec99905_8828_1_232 :
    Real :=
  Real.exp ec99905_8828_1_222

@[reducible] noncomputable def ec99905_8828_1_245 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_8828_1_232

@[reducible] noncomputable def ec99905_9030_1_10 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10) (nat_lit 1)

@[reducible] noncomputable def ec99905_9030_1_11 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1) (nat_lit 10)

@[reducible] noncomputable def ec99905_9030_1_13 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec99905_9030_1_23 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec99905_9030_1_13

@[reducible] noncomputable def ec99905_9030_1_30 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec99905_9030_1_22

@[reducible] noncomputable def ec99905_9176_1_22 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec99905_9176_1_23 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 25) (nat_lit 1)

@[reducible] noncomputable def ec99905_9176_1_24 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec99905_9176_1_26 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 200) (nat_lit 1)

@[reducible] noncomputable def ec99905_9176_1_51 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec99905_9176_1_22

@[reducible] noncomputable def ec99905_9176_1_73 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec99905_9176_1_52

@[reducible] noncomputable def ec99905_9176_1_76 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1288284029321216) ec99905_9176_1_52

@[reducible] noncomputable def ec99905_9176_1_77 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec99905_9176_1_52

@[reducible] noncomputable def ec99905_9176_1_78 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100000) ec99905_9176_1_52

@[reducible] noncomputable def ec99905_9176_1_80 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6552551424) ec99905_9176_1_52

@[reducible] noncomputable def ec99905_9176_1_83 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec99905_9176_1_52

@[reducible] noncomputable def ec99905_9176_1_84 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec99905_9176_1_52

@[reducible] noncomputable def ec99905_9176_1_85 :
    Real :=
  ec99905_9176_1_15 ec99905_9176_1_40

@[reducible] noncomputable def ec99905_9176_1_86 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_9176_1_52

@[reducible] noncomputable def ec99905_9176_1_92 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec99905_9176_1_52

@[reducible] noncomputable def ec99905_9176_1_98 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 19657654272) ec99905_9176_1_52

@[reducible] noncomputable def ec99905_9176_1_214 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec99905_9176_1_215 :
    Real :=
  @OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc ec99905_9176_1_49)))

@[reducible] noncomputable def ec99905_9176_1_219 :
    Real :=
  Real.exp ec99905_9176_1_214

@[reducible] noncomputable def ec99905_9176_1_226 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_9176_1_219

@[reducible] noncomputable def ec99905_9416_1_97 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20069) ec99905_9416_1_63

@[reducible] noncomputable def ec99905_9416_1_99 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_9416_1_63

@[reducible] noncomputable def ec99905_9416_1_100 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec99905_9416_1_63

@[reducible] noncomputable def ec99905_9416_1_101 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec99905_9416_1_63

@[reducible] noncomputable def ec99905_9416_1_105 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec99905_9416_1_63

@[reducible] noncomputable def ec99905_9416_1_106 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec99905_9416_1_63

@[reducible] noncomputable def ec99905_9416_1_107 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) ec99905_9416_1_63

@[reducible] noncomputable def ec99905_9416_1_108 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec99905_9416_1_63

@[reducible] noncomputable def ec99905_9416_1_256 :
    Real :=
  Real.exp ec99905_9416_1_249

@[reducible] noncomputable def ec99905_9416_1_268 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_9416_1_256

@[reducible] noncomputable def ec99905_9642_1_16 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec99905_9642_1_13

@[reducible] noncomputable def ec99905_9642_1_26 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec99905_9642_1_28 :
    Real :=
  Real.exp ec99905_9642_1_26

@[reducible] noncomputable def ec99905_9642_1_31 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_9642_1_28

@[reducible] noncomputable def ec99905_9724_1_9 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10) (nat_lit 1)

@[reducible] noncomputable def ec99905_9724_1_10 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec99905_9724_1_12 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec99905_9724_1_19 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec99905_9724_1_10

@[reducible] noncomputable def ec99905_9724_1_31 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec99905_9724_1_20

@[reducible] noncomputable def ec99905_9724_1_56 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec99905_9724_1_58 :
    Real :=
  Real.exp ec99905_9724_1_56

@[reducible] noncomputable def ec99905_9724_1_65 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_9724_1_58

@[reducible] noncomputable def ec99905_9818_1_19 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec99905_9818_1_13

/-! ## Terminal compilation -/

@[reducible] noncomputable def ec99905_10398_1_45 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 3) (nat_lit 1)

@[reducible] noncomputable def ec99905_10398_1_46 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 6) (nat_lit 1)

@[reducible] noncomputable def ec99905_10398_1_47 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec99905_10398_1_82 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec99905_10398_1_45

@[reducible] noncomputable def ec99905_10398_1_90 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec99905_10398_1_47

@[reducible] noncomputable def ec99905_10398_1_134 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec99905_10398_1_86

@[reducible] noncomputable def ec99905_10398_1_140 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec99905_10398_1_86

@[reducible] noncomputable def ec99905_10398_1_144 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 25000) ec99905_10398_1_86

@[reducible] noncomputable def ec99905_10398_1_146 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_10398_1_86

@[reducible] noncomputable def ec99905_10398_1_147 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) ec99905_10398_1_86

@[reducible] noncomputable def ec99905_10398_1_150 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100000) ec99905_10398_1_86

@[reducible] noncomputable def ec99905_10398_1_152 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec99905_10398_1_86

@[reducible] noncomputable def ec99905_10398_1_153 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec99905_10398_1_86

@[reducible] noncomputable def ec99905_10398_1_157 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec99905_10398_1_86

@[reducible] noncomputable def ec99905_10398_1_158 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1637351424) ec99905_10398_1_86

@[reducible] noncomputable def ec99905_10398_1_160 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec99905_10398_1_86

@[reducible] noncomputable def ec99905_10398_1_166 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20000) ec99905_10398_1_86

@[reducible] noncomputable def ec99905_10398_1_167 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec99905_10398_1_86

@[reducible] noncomputable def ec99905_10398_1_169 :
    Real :=
  ec99905_10398_1_17 ec99905_10398_1_56

@[reducible] noncomputable def ec99905_10398_1_191 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_10398_1_158

@[reducible] noncomputable def ec99905_10398_1_294 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_10398_1_90 ec99905_10398_1_45

@[reducible] noncomputable def ec99905_10398_1_351 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_10398_1_172 ec99905_10398_1_86

@[reducible] noncomputable def ec99905_10398_1_410 :
    Real :=
  Real.exp ec99905_10398_1_392

@[reducible] noncomputable def ec99905_10398_1_433 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_10398_1_410

@[reducible] noncomputable def ec99905_10578_1_19 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec99905_10578_1_20 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 200) (nat_lit 1)

@[reducible] noncomputable def ec99905_10578_1_21 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 25) (nat_lit 1)

@[reducible] noncomputable def ec99905_10578_1_22 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 6) (nat_lit 1)

@[reducible] noncomputable def ec99905_10578_1_23 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec99905_10578_1_24 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 3) (nat_lit 1)

@[reducible] noncomputable def ec99905_10578_1_46 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec99905_10578_1_19

@[reducible] noncomputable def ec99905_10578_1_52 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec99905_10578_1_19

@[reducible] noncomputable def ec99905_10578_1_72 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec99905_10578_1_50

@[reducible] noncomputable def ec99905_10578_1_76 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec99905_10578_1_50

@[reducible] noncomputable def ec99905_10578_1_79 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec99905_10578_1_50

@[reducible] noncomputable def ec99905_10578_1_84 :
    Real :=
  ec99905_10578_1_12 ec99905_10578_1_41

@[reducible] noncomputable def ec99905_10578_1_85 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec99905_10578_1_50

@[reducible] noncomputable def ec99905_10578_1_86 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) ec99905_10578_1_50

@[reducible] noncomputable def ec99905_10578_1_88 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec99905_10578_1_50

@[reducible] noncomputable def ec99905_10578_1_89 :
    Real :=
  ec99905_10578_1_12 ec99905_10578_1_36

@[reducible] noncomputable def ec99905_10578_1_93 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_10578_1_50

@[reducible] noncomputable def ec99905_10578_1_95 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec99905_10578_1_50

@[reducible] noncomputable def ec99905_10578_1_196 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec99905_10578_1_203 :
    Real :=
  Real.exp ec99905_10578_1_196

@[reducible] noncomputable def ec99905_10578_1_211 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_10578_1_203

@[reducible] noncomputable def ec99905_11045_1_40 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_11045_1_36

@[reducible] noncomputable def ec99905_11045_1_44 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec99905_11045_1_49 :
    Real :=
  Real.exp ec99905_11045_1_44

@[reducible] noncomputable def ec99905_11045_1_58 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_11045_1_49

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Mobile_Good
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The good execution

At a good specialization the gate implements (possibly after changes
of basis, rank and small errors, and using a subset of the samples) a
well-conditioned demonstration, so is not down.

In the amplified variant the sample grid need not be well-conditioned
enough relative to the *ideal execution* precision. Instead we go
through the *localized* machine at much higher precision to clean the
labels and change the grid. Only then do we use the ideal execution,
at the new samples.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open MatrixApprox Compiler
open Real (exp log)

section Demo

@[reducible] noncomputable def ec12990_1786_1_34 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 20) (nat_lit 1)

@[reducible] noncomputable def ec12990_1786_1_35 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec12990_1786_1_36 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec12990_1786_1_74 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec12990_1786_1_35

@[reducible] noncomputable def ec12990_1786_1_78 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec12990_1786_1_36

@[reducible] noncomputable def ec12990_1786_1_102 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec12990_1786_1_65

@[reducible] noncomputable def ec12990_1786_1_103 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec12990_1786_1_65

@[reducible] noncomputable def ec12990_1786_1_104 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec12990_1786_1_65

@[reducible] noncomputable def ec12990_1786_1_109 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec12990_1786_1_65

@[reducible] noncomputable def ec12990_1786_1_115 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec12990_1786_1_65

@[reducible] noncomputable def ec12990_1786_1_116 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) ec12990_1786_1_65

@[reducible] noncomputable def ec12990_1786_1_118 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec12990_1786_1_65

@[reducible] noncomputable def ec12990_1786_1_121 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec12990_1786_1_65

@[reducible] noncomputable def ec12990_1786_1_172 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec12990_1786_1_78 ec12990_1786_1_35

@[reducible] noncomputable def ec12990_1786_1_251 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec12990_1786_1_263 :
    Real :=
  Real.exp ec12990_1786_1_251

@[reducible] noncomputable def ec12990_1786_1_274 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec12990_1786_1_263

@[reducible] noncomputable def ec12990_2713_1_24 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec12990_2713_1_25 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1) (nat_lit 4)

@[reducible] noncomputable def ec12990_2713_1_28 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 4) (nat_lit 1)

@[reducible] noncomputable def ec12990_2713_1_31 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_2713_1_28

@[reducible] noncomputable def ec12990_2713_1_54 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec12990_2713_1_24

@[reducible] noncomputable def ec12990_2713_1_68 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec12990_2713_1_45

@[reducible] noncomputable def ec12990_2713_1_69 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec12990_2713_1_45

@[reducible] noncomputable def ec12990_2713_1_72 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec12990_2713_1_45

@[reducible] noncomputable def ec12990_2713_1_73 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec12990_2713_1_45

@[reducible] noncomputable def ec12990_2713_1_74 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100000) ec12990_2713_1_45

@[reducible] noncomputable def ec12990_2713_1_75 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec12990_2713_1_45

@[reducible] noncomputable def ec12990_2713_1_77 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec12990_2713_1_45

@[reducible] noncomputable def ec12990_2713_1_158 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec12990_2713_1_167 :
    Real :=
  Real.exp ec12990_2713_1_158

@[reducible] noncomputable def ec12990_2713_1_178 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec12990_2713_1_167

@[reducible] noncomputable def ec12990_2926_1_41 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec12990_2926_1_27

@[reducible] noncomputable def ec12990_2926_1_44 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec12990_2926_1_27

@[reducible] noncomputable def ec12990_2926_1_45 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec12990_2926_1_27

@[reducible] noncomputable def ec12990_2926_1_46 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100000) ec12990_2926_1_27

@[reducible] noncomputable def ec12990_2926_1_47 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec12990_2926_1_27

@[reducible] noncomputable def ec12990_2926_1_50 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec12990_2926_1_27

@[reducible] noncomputable def ec12990_2926_1_127 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec12990_2926_1_130 :
    Real :=
  Real.exp ec12990_2926_1_127

@[reducible] noncomputable def ec12990_2926_1_143 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec12990_2926_1_130

@[reducible] noncomputable def ec12990_3722_1_33 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 262169) ec12990_3722_1_22

@[reducible] noncomputable def ec12990_3722_1_35 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec12990_3722_1_22

@[reducible] noncomputable def ec12990_3722_1_39 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec12990_3722_1_22

@[reducible] noncomputable def ec12990_3722_1_40 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6552551424) ec12990_3722_1_22

@[reducible] noncomputable def ec12990_3722_1_46 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec12990_3722_1_22

@[reducible] noncomputable def ec12990_3722_1_47 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100000) ec12990_3722_1_22

@[reducible] noncomputable def ec12990_3722_1_116 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec12990_3722_1_118 :
    Real :=
  Real.exp ec12990_3722_1_116

@[reducible] noncomputable def ec12990_3722_1_120 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec12990_3722_1_118

@[reducible] noncomputable def ec12990_3847_1_10 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 4) (nat_lit 1)

@[reducible] noncomputable def ec12990_3847_1_11 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec12990_3847_1_12 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1) (nat_lit 4)

@[reducible] noncomputable def ec12990_3847_1_31 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec12990_3847_1_22

@[reducible] noncomputable def ec12990_3847_1_49 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec12990_3847_1_55 :
    Real :=
  Real.exp ec12990_3847_1_49

@[reducible] noncomputable def ec12990_3847_1_58 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec12990_3847_1_55

end Demo

/-! ## Amplification -/

variable {F U : ℝ}

@[reducible] noncomputable def ec12990_5829_1_20 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec12990_5829_1_22 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10) (nat_lit 1)

@[reducible] noncomputable def ec12990_5829_1_23 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec12990_5829_1_34 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec12990_5829_1_23

@[reducible] noncomputable def ec12990_5829_1_52 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec12990_5829_1_38

@[reducible] noncomputable def ec12990_5829_1_53 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec12990_5829_1_38

@[reducible] noncomputable def ec12990_5829_1_54 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100000) ec12990_5829_1_38

@[reducible] noncomputable def ec12990_5829_1_55 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec12990_5829_1_38

@[reducible] noncomputable def ec12990_5829_1_59 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec12990_5829_1_38

@[reducible] noncomputable def ec12990_5829_1_63 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec12990_5829_1_38

@[reducible] noncomputable def ec12990_5829_1_64 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec12990_5829_1_38

@[reducible] noncomputable def ec12990_5829_1_127 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec12990_5829_1_133 :
    Real :=
  Real.exp ec12990_5829_1_127

@[reducible] noncomputable def ec12990_5829_1_140 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec12990_5829_1_133

@[reducible] noncomputable def ec12990_6413_1_16 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec12990_6413_1_13

@[reducible] noncomputable def ec12990_6413_1_27 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec12990_6413_1_29 :
    Real :=
  Real.exp ec12990_6413_1_27

@[reducible] noncomputable def ec12990_6413_1_31 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec12990_6413_1_29

@[reducible] noncomputable def ec12990_6584_1_0 :
    Real → Real :=
  fun (F : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false F

@[reducible] noncomputable def ec12990_6584_1_26 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec12990_6584_1_27 :
    Real :=
  Real.exp ec12990_6584_1_26

@[reducible] noncomputable def ec12990_6584_1_33 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec12990_6584_1_27

@[reducible] noncomputable def ec12990_6844_1_9 :
    Real → Real :=
  fun (U : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false U

@[reducible] noncomputable def ec12990_6844_1_42 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec12990_6844_1_32

@[reducible] noncomputable def ec12990_6844_1_43 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100000) ec12990_6844_1_32

@[reducible] noncomputable def ec12990_6844_1_44 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec12990_6844_1_32

@[reducible] noncomputable def ec12990_6844_1_46 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec12990_6844_1_32

@[reducible] noncomputable def ec12990_6844_1_49 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec12990_6844_1_32

@[reducible] noncomputable def ec12990_6844_1_50 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec12990_6844_1_32

@[reducible] noncomputable def ec12990_6844_1_53 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec12990_6844_1_32

@[reducible] noncomputable def ec12990_6844_1_123 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec12990_6844_1_125 :
    Real :=
  Real.exp ec12990_6844_1_123

@[reducible] noncomputable def ec12990_6844_1_134 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec12990_6844_1_125

@[reducible] noncomputable def ec12990_7183_1_1 :
    Real → Real :=
  fun (F : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false F

@[reducible] noncomputable def ec12990_7183_1_27 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec12990_7183_1_29 :
    Real :=
  Real.exp ec12990_7183_1_27

@[reducible] noncomputable def ec12990_7183_1_35 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec12990_7183_1_29

@[reducible] noncomputable def ec12990_7330_1_6 :
    Real → Real :=
  fun (U : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false U

@[reducible] noncomputable def ec12990_7330_1_47 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec12990_7330_1_35

@[reducible] noncomputable def ec12990_7330_1_48 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec12990_7330_1_35

@[reducible] noncomputable def ec12990_7330_1_49 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec12990_7330_1_35

@[reducible] noncomputable def ec12990_7330_1_51 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 72535549176877750481321984) ec12990_7330_1_35

@[reducible] noncomputable def ec12990_7330_1_53 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec12990_7330_1_35

@[reducible] noncomputable def ec12990_7330_1_57 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec12990_7330_1_35

@[reducible] noncomputable def ec12990_7330_1_62 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100000) ec12990_7330_1_35

@[reducible] noncomputable def ec12990_7330_1_65 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec12990_7330_1_35

@[reducible] noncomputable def ec12990_7330_1_66 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1106804644422573096960) ec12990_7330_1_35

@[reducible] noncomputable def ec12990_7330_1_151 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec12990_7330_1_154 :
    Real :=
  Real.exp ec12990_7330_1_151

@[reducible] noncomputable def ec12990_7330_1_161 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec12990_7330_1_154

@[reducible] noncomputable def ec12990_7543_1_11 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 25) (nat_lit 1)

@[reducible] noncomputable def ec12990_7543_1_13 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec12990_7543_1_14 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec12990_7543_1_15 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 200) (nat_lit 1)

@[reducible] noncomputable def ec12990_7543_1_28 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec12990_7543_1_14

@[reducible] noncomputable def ec12990_7543_1_39 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec12990_7543_1_24

@[reducible] noncomputable def ec12990_7543_1_64 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec12990_7543_1_67 :
    Real :=
  Real.exp ec12990_7543_1_64

@[reducible] noncomputable def ec12990_7543_1_80 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec12990_7543_1_67

@[reducible] noncomputable def ec12990_7844_1_17 :
    Real → Real :=
  fun (U : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false U

@[reducible] noncomputable def ec12990_7844_1_33 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 25) (nat_lit 1)

@[reducible] noncomputable def ec12990_7844_1_36 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 200) (nat_lit 1)

@[reducible] noncomputable def ec12990_7844_1_37 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec12990_7844_1_38 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec12990_7844_1_60 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec12990_7844_1_38

@[reducible] noncomputable def ec12990_7844_1_86 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec12990_7844_1_64

@[reducible] noncomputable def ec12990_7844_1_87 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec12990_7844_1_64

@[reducible] noncomputable def ec12990_7844_1_88 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100000) ec12990_7844_1_64

@[reducible] noncomputable def ec12990_7844_1_90 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec12990_7844_1_64

@[reducible] noncomputable def ec12990_7844_1_94 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec12990_7844_1_64

@[reducible] noncomputable def ec12990_7844_1_96 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec12990_7844_1_64

@[reducible] noncomputable def ec12990_7844_1_97 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec12990_7844_1_64

@[reducible] noncomputable def ec12990_7844_1_184 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec12990_7844_1_197 :
    Real :=
  Real.exp ec12990_7844_1_184

@[reducible] noncomputable def ec12990_7844_1_212 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec12990_7844_1_197

@[reducible] noncomputable def ec12990_8035_1_2 :
    Real → Real :=
  fun (U : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false U

@[reducible] noncomputable def ec12990_8035_1_16 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec12990_8035_1_12

@[reducible] noncomputable def ec12990_8035_1_27 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec12990_8035_1_30 :
    Real :=
  Real.exp ec12990_8035_1_27

@[reducible] noncomputable def ec12990_8035_1_32 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec12990_8035_1_30

@[reducible] noncomputable def ec12990_8766_1_16 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec12990_8766_1_13

@[reducible] noncomputable def ec12990_8766_1_26 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec12990_8766_1_28 :
    Real :=
  Real.exp ec12990_8766_1_26

@[reducible] noncomputable def ec12990_8766_1_31 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec12990_8766_1_28

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Mobile_Steps
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The three local collapse steps

We start with a machine for a unit specialization of the source. The
de Rham vectors are also assumed reasonably small. There is a trail
(with controlled rank and precision costs) to a down gate:

* Bridge: exact gauge change, then perturb.
* Terminal: remark exactly, localize, invoke the terminal criterion.
* Archimedean: remark exactly, localize, nudge via clock gauge, undo
  the localization, and perturb samples.

No boundedness of any intermediate machine is needed.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open MatrixApprox Compiler
open Real (exp log)
open Arith

variable {t r : ℝ}
  {K : Type}
  [NormedField K]
  [CharZero K]

@[reducible] noncomputable def ec48820_1754_1_4 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 100) (nat_lit 1)

@[reducible] noncomputable def ec48820_1754_1_6 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec48820_1754_1_7 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 25) (nat_lit 1)

@[reducible] noncomputable def ec48820_1754_1_8 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec48820_1754_1_14 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec48820_1754_1_6

@[reducible] noncomputable def ec48820_1754_1_17 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec48820_1754_1_12

@[reducible] noncomputable def ec48820_1754_1_31 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec48820_1754_1_33 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec48820_1754_1_30

@[reducible] noncomputable def ec48820_2358_1_47 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec48820_2358_1_35

@[reducible] noncomputable def ec48820_2358_1_50 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec48820_2358_1_35

@[reducible] noncomputable def ec48820_2358_1_51 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec48820_2358_1_35

@[reducible] noncomputable def ec48820_2358_1_52 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100000) ec48820_2358_1_35

@[reducible] noncomputable def ec48820_2358_1_54 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec48820_2358_1_35

@[reducible] noncomputable def ec48820_2358_1_57 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec48820_2358_1_35

@[reducible] noncomputable def ec48820_2358_1_147 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec48820_2358_1_150 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec48820_2358_1_140

@[reducible] noncomputable def ec48820_2358_1_152 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec48820_2358_1_147

@[reducible] noncomputable def ec48820_2358_1_156 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec48820_2358_1_147

@[reducible] noncomputable def ec48820_2358_1_158 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec48820_2358_1_147

@[reducible] noncomputable def ec48820_2358_1_161 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec48820_2358_1_147

@[reducible] noncomputable def ec48820_2358_1_208 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48820_2358_1_54 ec48820_2358_1_156

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Mobile_Transfer
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Height, transfer, and paying for all collapse steps

Charge the unit specializations by a single normalized weight: 1 at
archimedean places, plus the height charges of moves and samples
divided by their respective bounds. Places of very high weight
can be thrown out. This is useful because in estimating a trail's
total precision we charge only for the instruction sizes in the
*first* machine.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open MatrixApprox Compiler
open Real (exp log)
open Arith Emb

variable {t r : ℝ}

@[reducible] noncomputable def ec23643_5585_1_20 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec23643_5585_1_22 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 3) (nat_lit 1)

@[reducible] noncomputable def ec23643_5585_1_23 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 6) (nat_lit 1)

@[reducible] noncomputable def ec23643_5585_1_42 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec23643_5585_1_20

@[reducible] noncomputable def ec23643_5585_1_47 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec23643_5585_1_20

@[reducible] noncomputable def ec23643_5585_1_70 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec23643_5585_1_50

@[reducible] noncomputable def ec23643_5585_1_71 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1993) ec23643_5585_1_50

@[reducible] noncomputable def ec23643_5585_1_73 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec23643_5585_1_50

@[reducible] noncomputable def ec23643_5585_1_75 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) ec23643_5585_1_50

@[reducible] noncomputable def ec23643_5585_1_78 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec23643_5585_1_50

@[reducible] noncomputable def ec23643_5585_1_83 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec23643_5585_1_50

@[reducible] noncomputable def ec23643_5585_1_84 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 60063724) ec23643_5585_1_50

@[reducible] noncomputable def ec23643_5585_1_86 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec23643_5585_1_50

@[reducible] noncomputable def ec23643_5585_1_89 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 60063744) ec23643_5585_1_50

@[reducible] noncomputable def ec23643_5585_1_209 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec23643_5585_1_200

@[reducible] noncomputable def ec23643_5955_1_3 :
    Real → Real :=
  fun (d : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false d

@[reducible] noncomputable def ec23643_5955_1_65 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec23643_5955_1_58

@[reducible] noncomputable def ec23643_6442_1_17 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec23643_6442_1_13

@[reducible] noncomputable def ec23643_6442_1_37 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec23643_6442_1_34

@[reducible] noncomputable def ec23643_6659_1_36 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec23643_6659_1_25

@[reducible] noncomputable def ec23643_6659_1_37 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec23643_6659_1_25

@[reducible] noncomputable def ec23643_6659_1_38 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec23643_6659_1_25

@[reducible] noncomputable def ec23643_6659_1_39 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) ec23643_6659_1_25

@[reducible] noncomputable def ec23643_6659_1_42 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec23643_6659_1_25

@[reducible] noncomputable def ec23643_6659_1_43 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec23643_6659_1_25

@[reducible] noncomputable def ec23643_6659_1_45 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec23643_6659_1_25

@[reducible] noncomputable def ec23643_6659_1_134 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec23643_6659_1_124

@[reducible] noncomputable def ec23643_6659_1_142 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec23643_6659_1_128

@[reducible] noncomputable def ec23643_6659_1_144 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec23643_6659_1_134

@[reducible] noncomputable def ec23643_6659_1_149 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec23643_6659_1_134

@[reducible] noncomputable def ec23643_6659_1_153 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec23643_6659_1_134

@[reducible] noncomputable def ec23643_6659_1_155 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec23643_6659_1_134

@[reducible] noncomputable def ec23643_6659_1_187 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec23643_6659_1_42 ec23643_6659_1_155

@[reducible] noncomputable def ec23643_7481_1_5 :
    Nat → Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1)

@[reducible] noncomputable def ec23643_7481_1_21 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 4) (nat_lit 1)

@[reducible] noncomputable def ec23643_7481_1_22 :
    Real :=
  ec23643_7481_1_5 (nat_lit 4)

@[reducible] noncomputable def ec23643_7481_1_23 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec23643_7481_1_24 :
    Real :=
  ec23643_7481_1_5 (nat_lit 2)

@[reducible] noncomputable def ec23643_7481_1_66 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec23643_7481_1_50

@[reducible] noncomputable def ec23643_7481_1_67 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec23643_7481_1_50

@[reducible] noncomputable def ec23643_7481_1_69 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) ec23643_7481_1_50

@[reducible] noncomputable def ec23643_7481_1_72 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec23643_7481_1_50

@[reducible] noncomputable def ec23643_7481_1_74 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec23643_7481_1_50

@[reducible] noncomputable def ec23643_7481_1_75 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec23643_7481_1_50

@[reducible] noncomputable def ec23643_7481_1_78 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec23643_7481_1_50

@[reducible] noncomputable def ec23643_7481_1_188 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec23643_7481_1_179

@[reducible] noncomputable def ec23643_7481_1_199 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec23643_7481_1_183

@[reducible] noncomputable def ec23643_7481_1_203 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec23643_7481_1_188

@[reducible] noncomputable def ec23643_7481_1_214 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec23643_7481_1_188

@[reducible] noncomputable def ec23643_7481_1_215 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec23643_7481_1_188

@[reducible] noncomputable def ec23643_7481_1_217 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec23643_7481_1_188

@[reducible] noncomputable def ec23643_7481_1_261 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec23643_7481_1_78 ec23643_7481_1_217

@[reducible] noncomputable def ec23643_8471_1_22 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 3) (nat_lit 1)

@[reducible] noncomputable def ec23643_8471_1_23 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1) (nat_lit 2)

@[reducible] noncomputable def ec23643_8471_1_24 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec23643_8471_1_46 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec23643_8471_1_23

@[reducible] noncomputable def ec23643_8471_1_51 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1280) ec23643_8471_1_22

@[reducible] noncomputable def ec23643_8471_1_53 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec23643_8471_1_24

@[reducible] noncomputable def ec23643_8471_1_77 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 23823644403) ec23643_8471_1_49

@[reducible] noncomputable def ec23643_8471_1_78 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec23643_8471_1_49

@[reducible] noncomputable def ec23643_8471_1_80 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1421) ec23643_8471_1_49

@[reducible] noncomputable def ec23643_8471_1_81 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2317) ec23643_8471_1_49

@[reducible] noncomputable def ec23643_8471_1_83 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec23643_8471_1_49

@[reducible] noncomputable def ec23643_8471_1_85 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) ec23643_8471_1_49

@[reducible] noncomputable def ec23643_8471_1_86 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec23643_8471_1_49

@[reducible] noncomputable def ec23643_8471_1_92 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18612224) ec23643_8471_1_49

@[reducible] noncomputable def ec23643_8471_1_93 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec23643_8471_1_49

@[reducible] noncomputable def ec23643_8471_1_98 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) ec23643_8471_1_49

@[reducible] noncomputable def ec23643_8471_1_99 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec23643_8471_1_49

@[reducible] noncomputable def ec23643_8471_1_102 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec23643_8471_1_49

@[reducible] noncomputable def ec23643_8471_1_129 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec23643_8471_1_83

@[reducible] noncomputable def ec23643_8471_1_137 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec23643_8471_1_77

@[reducible] noncomputable def ec23643_8471_1_292 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec23643_8471_1_276

@[reducible] noncomputable def ec23643_8471_1_293 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec23643_8471_1_275

@[reducible] noncomputable def ec23643_8471_1_299 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec23643_8471_1_284

@[reducible] noncomputable def ec23643_8471_1_302 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec23643_8471_1_293

@[reducible] noncomputable def ec23643_8471_1_305 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec23643_8471_1_293

@[reducible] noncomputable def ec23643_8471_1_311 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec23643_8471_1_293

@[reducible] noncomputable def ec23643_8471_1_312 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1280) ec23643_8471_1_292

@[reducible] noncomputable def ec23643_8471_1_313 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec23643_8471_1_293

@[reducible] noncomputable def ec23643_8471_1_387 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec23643_8471_1_99 ec23643_8471_1_313

/-! ## The mobile obstruction -/

@[reducible] noncomputable def ec23643_11235_1_28 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec23643_11235_1_57 :
    Nat → Real :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_11235_1_29 d)

@[reducible] noncomputable def ec23643_11235_1_92 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) ec23643_11235_1_63

@[reducible] noncomputable def ec23643_11235_1_95 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec23643_11235_1_63

@[reducible] noncomputable def ec23643_11235_1_98 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec23643_11235_1_63

@[reducible] noncomputable def ec23643_11235_1_99 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) ec23643_11235_1_63

@[reducible] noncomputable def ec23643_11235_1_101 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec23643_11235_1_63

@[reducible] noncomputable def ec23643_11235_1_102 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec23643_11235_1_63

@[reducible] noncomputable def ec23643_11235_1_106 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18612224) ec23643_11235_1_63

@[reducible] noncomputable def ec23643_11235_1_108 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec23643_11235_1_63

@[reducible] noncomputable def ec23643_11235_1_110 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551615) ec23643_11235_1_63

@[reducible] noncomputable def ec23643_11235_1_112 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec23643_11235_1_63

@[reducible] noncomputable def ec23643_11235_1_116 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec23643_11235_1_106

@[reducible] noncomputable def ec23643_11235_1_184 :
    Nat → Real :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_11235_1_29 d) ec23643_11235_1_63

@[reducible] noncomputable def ec23643_11235_1_306 :
    Nat → Real :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_11235_1_291 d)

@[reducible] noncomputable def ec23643_11235_1_318 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@ec23643_11235_1_2 (@ec23643_11235_1_27 (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec23643_11235_1_329 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec23643_11235_1_314

@[reducible] noncomputable def ec23643_11235_1_330 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec23643_11235_1_314

@[reducible] noncomputable def ec23643_11235_1_342 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec23643_11235_1_318

@[reducible] noncomputable def ec23643_11235_1_343 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec23643_11235_1_318

@[reducible] noncomputable def ec23643_11235_1_344 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec23643_11235_1_318

@[reducible] noncomputable def ec23643_11235_1_345 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) ec23643_11235_1_318

@[reducible] noncomputable def ec23643_11235_1_346 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec23643_11235_1_318

@[reducible] noncomputable def ec23643_11235_1_429 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec23643_11235_1_101 ec23643_11235_1_342

@[reducible] noncomputable def ec23643_11235_1_501 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec23643_11235_1_330 ec23643_11235_1_345

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Shared_Batcher
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bitonic sorting

Modified port of parts of OAI/Computability/VPVNP/RAMSort*.lean from
OpenAI's November release under Apache License 2.0 (see LICENSE).
Corresponding files identified by section names
(e.g. section Network is from RAMSortNetwork.lean).
Changes include module mode, namespace, and combining files.
We also include an explicit layer API at the end.
-/

section

namespace OAI.NumberTheory.Transcendence.Batcher

/-!
# Batcher's bitonic sorting network

Lemma 10.1 of *VP and VNP differ over every field* sorts records by phases.
A phase on a block of size `2^(b+1)` compares its two halves at stride
`2^b`, then continues the merge in parallel in the two halves. The phase
begins with an ascending left half and a descending right half.
-/

/-!
# Record multiplicities in the bitonic network

Each comparator outputs its two inputs in one of the two orders. Consequently the
list of records in a whole block is permuted by the network, including repeated records.
-/

/-!
# Boolean bitonic sequences

A cyclic block of consecutive ones describes the thresholded input to a
bitonic merge. Comparing opposite positions splits the block into two
shorter blocks, independently of its starting position.
-/

/-!
# Correctness of the bitonic record sort

At any threshold a bitonic block has one cyclic interval of ones. Opposite
comparisons produce a smaller and a larger pulse. Recursing sorts these into
the two halves of the correct output, whose one counts are determined by
truncating the old one count at half the block size. Thresholding then lifts
the Boolean result to any linearly ordered record type.
-/

section Correct

def pulseBlock (b s k : ℕ) : Wires b Bool := fun i ↦ pulse (2 ^ b) s k i

end Correct

/-!
# Routing comparator layers between sites

In Lemma 10.1 of *VP and VNP differ over every field*, every site holds a block of
`2^h = 4H` consecutive positions. A comparator at stride `2^j` pairs positions whose
indices differ in bit `j`. When `j < h` this changes only the offset inside the block.
Otherwise every record in the block goes to the same other site with its offset preserved.
-/

/-!
# Addressed layers of the bitonic sorting network

Lemma 10.1 uses one XOR mask at every site of a layer. The layer definitions
below act on records indexed by natural numbers. Their restrictions to aligned
finite blocks agree with the recursive bitonic network. In particular the
result at each index of a finite array is independent of all records outside it.
-/

/-! ## Explicit-layer API -/

end OAI.NumberTheory.Transcendence.Batcher
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Shared_SpectralBooks_Fermion
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # State labels, fields, channel dimensions and the Pascal inverse

Part of the shifted crossing proof.
-/

section

namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks

section -- Fermion/FermionFactor

/-!
# Factoring the coefficients of the integral crossing identity

The two orders of the field product factor through different energy cutoffs.
A shared index records the cardinality and doubled energy of the second block,
the multiplier monomial, and the intermediate state. This gives an explicit
cubic polynomial overhead.
-/

noncomputable section
namespace Fermion

open Finset
open scoped BigOperators Classical

def tag {H : ℕ} (j : Label H) : BlockTag H :=
  (⟨j.val.card, Nat.lt_succ_of_le ((card_le_weight j.val).trans (label_weight_le j))⟩,
   ⟨weight j.val, Nat.lt_succ_of_le (label_weight_le j)⟩)

def split (Y : ModeMatrix) (H E : ℕ) (s : ℤ) :
    Factors (Label H) ↥(states (E : ℤ))
      (Channel H (PlusStates H E s)) (Channel H (MinusStates H E s)) where
  plusLeft i α k :=
    let L := order (weight i.val) k.1.2.val
    if i.val.card = k.1.1.val then
      multiplier L k.2.1 * Y i.val (-s-1-L+k.2.1) α.val k.2.2.val else 0
  plusRight j β k :=
    if k.1 = tag j then Y j.val (s-k.2.1) k.2.2.val β.val else 0
  minusLeft i β k :=
    let L := order (weight i.val) k.1.2.val
    if i.val.card = k.1.1.val then
      -multiplier L k.2.1 * (-1)^(i.val.card*k.1.1.val) *
        Y i.val (-s-1-L+k.2.1) k.2.2.val β.val else 0
  minusRight j α k :=
    if k.1 = tag j then Y j.val (s-k.2.1) α.val k.2.2.val else 0

end Fermion

end

end

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Shared_SpectralBooks_Energy
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Asymptotic state counts and dimensions

Part of the shifted crossing proof.
-/

section

namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks


section -- Fermion/FermionScales

/-! # Logarithmic dimensions of the shifted fermionic crossing

At quadratic cutoffs the state-count asymptotic gives linear logarithmic
dimensions. Rounding the cutoffs and shifting the two intermediate energies
gives the two different square-root rates.
-/

noncomputable section

namespace Fermion

open Filter Real
open scoped Topology

abbrev countCoefficient : ℝ := 2 * √fermionFreeEnergy / log 2

def scaledCutoff (x : ℝ) (n : ℕ) : ℕ :=
  ⌊(2 * x ^ 2 / countCoefficient ^ 2) * (n : ℝ) ^ 2⌋₊

def scaledShift (δ : ℝ) (n : ℕ) : ℤ :=
  ⌊(δ / countCoefficient ^ 2) * (n : ℝ) ^ 2⌋

end Fermion

end

end

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Shared_SpectralBooks_Kernel
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The two tails of the Wick kernel

Part of the shifted crossing proof.
-/

section

namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks


section -- Fermion/WickApproximation

/-! # Stabilization of products of truncated fermionic kernels

The forward expansion is an ordinary polynomial approximation at zero. The
reverse expansion uses the reciprocal polynomial variable with the sign and
degree shift determined by the pole order. Truncated kernels multiply in
these two presentations, and their coefficients stabilize in each degree.
-/

noncomputable section
namespace Fermion
open Filter PowerSeries LaurentPolynomial
open scoped Polynomial PowerSeries BigOperators

def approxPoly (k : ℕ) (c : ℤ) (n : ℕ) : Polynomial ℤ :=
  ∑ t ∈ Finset.range n, Polynomial.monomial t (c*forwardKernel k t)

end Fermion

end

end

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Diagonal_DSLRealize
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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
variable {S : Signals σ} {w k l m : ℕ}

variable {J : Type}

open WirePlan (Ref read)

namespace WirePlan

def fromIn (k : ℕ) : Bool ⊕ I → Ref I k := Sum.map id Sum.inl

def shift : Ref (Option I) k → Ref I (k+1)
  | .inl b => .inl b
  | .inr (.inl none) => .inr (.inr 0)
  | .inr (.inl (some i)) => .inr (.inl i)
  | .inr (.inr g) => .inr (.inr g.succ)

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

variable (P : WirePlan I (Option (Fin 2 ⊕ Fin b)) w (m+1))

def query (j : Fin (m+1)) : Slot w → Ref I (m+1)
  | none => P.out none
  | some (.inl i) => P.out (some (.inl i))
  | some (.inr (.inl _)) =>
      if h : j.val < b then P.out (some (.inr ⟨j,h⟩)) else .inl false
  | some (.inr (.inr (.inl _))) => .inr (.inr j)
  | some (.inr (.inr (.inr k))) => P.arg j k

def rows (u : I → Bool) : Ref I (m+1) → Bool := read u (P.trace u)
def cols (u : I → Bool) (j : Fin (m+1)) : Word w :=
  fun s => rows P u (query P j s)

def ok (i : Ref I (m+1)) (j : Fin (m+1)) (h : Bool) (v : Word w) : Prop :=
  (∀ d, i = .inl d → h = d) ∧
  (∀ s, i = query P j s → h = v s) ∧
  v none = true ∧ v rowQ = P.op j (v <| argQ ·)

end WirePlan

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Diagonal_DiskRouting
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

structure RowOk (c : I → Fin 3) (l : List I) {n : ℕ}
    (r : (Fin n → ℚ) →ₗ[ℚ] (I → Plane)) : Prop where
  green t j : c j ≠ 1 → (r t j).1 = 0
  blue t j : c j ≠ 2 → (r t j).2 = 0
  outside t j : j ∉ l → r t j = 0
  diagonal t : (l.map (r t)).sum.1 = (l.map (r t)).sum.2
  area_sq t : area (l.map (r t)) = ∑ k, t k ^ 2


open Finset

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor
end
end
end


