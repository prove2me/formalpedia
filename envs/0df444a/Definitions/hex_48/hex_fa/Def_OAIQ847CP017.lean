-- Prove2me | Definitions.hex_48.hex_fa.Def_OAIQ847CP017
-- name    : OAIQ847CP017
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T22:24:01.771504+00:00
-- url     : https://prove2.me/theorems/48fae15c-391d-546a-8631-650885c79cc3
-- title:
--   Definitions bundle OAIQ847CP017 of the split of OpenAI, Curve-period approximation and subspace results (openai/math family 382, Lean-only)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.Transcendence.CurvePeriods.irrationality_exponent`, `OAI.NumberTheory.Transcendence.CurvePeriods.polynomial_approximation`, `OAI.NumberTheory.Transcendence.CurvePeriods.simultaneous_approximation`, `OAI.NumberTheory.Transcendence.CurvePeriods.projective_subspace`, `OAI.NumberTheory.Transcendence.CurvePeriods.integer_subspace`, `OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.polynomial_approximation` and `OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.simultaneous_approximation`, carved from OpenAI's openai/math development (OpenAI, *Curve-period approximation and subspace results (openai/math family 382, Lean-only)*, OpenAI Math Release, December 12, 2026, result family 382, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 3568 declarations of OpenAI's Lean: 3568 definitions. The definitions and types are `OAI.NumberTheory.Transcendence.Mobile.Layout.ec48820_1754_1_100`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec48820_1754_1_101`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec48820_1754_1_102`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec48820_1754_1_103`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec48820_1754_1_105`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec48820_1754_1_106`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec48820_1754_1_107`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec48820_1754_1_108`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec48820_1754_1_109`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec48820_1754_1_11`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec48820_1754_1_110`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec48820_1754_1_111`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec48820_1754_1_112`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec48820_1754_1_113`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec48820_1754_1_114`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec48820_1754_1_115`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec48820_1754_1_116`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec48820_1754_1_117`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec48820_1754_1_118`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec48820_1754_1_119`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec48820_1754_1_120`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec48820_1754_1_121`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec48820_1754_1_122`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec48820_1754_1_123`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec48820_1754_1_124`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec48820_1754_1_125`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec48820_1754_1_126`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec48820_1754_1_127`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec48820_1754_1_128`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec48820_1754_1_129`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec48820_1754_1_131`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec48820_1754_1_132`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec48820_1754_1_133`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec48820_1754_1_134`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec48820_1754_1_135`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec48820_1754_1_136`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec48820_1754_1_138`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec48820_1754_1_139`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec48820_1754_1_141`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec48820_1754_1_142` and 3528 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`Transcendence_Mobile_Scales`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Mobile/Scales.lean), [`Transcendence_Mobile_Steps`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Mobile/Steps.lean), [`Transcendence_Shared_SpectralBooks_Fermion`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Shared/SpectralBooks/Fermion.lean), [`Transcendence_Tensor_Diagonal_GrammarExpand`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarExpand.lean), [`Transcendence_Tensor_Diagonal_PhaseBProfile`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseBProfile.lean).
--
--   **Imports.** It imports the bundles `OAIQ847CP006`, `OAIQ847CP007`, `OAIQ847CP009` and `OAIQ847CP010` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ847CP021` and `OAIQ847CP022`; the proof of `OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseB.assembled_q847`.
-- source:
--   OpenAI, Curve-period approximation and subspace results (openai/math family 382, Lean-only), OpenAI Math Release, December 12, 2026, https://github.com/openai/math (result family 382; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/382.md; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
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
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Nat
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
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.Sym.Card
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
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
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Hom.Set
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
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Instances.Matrix
import Definitions.hex_05.hex_f0.Def_OAIQ847CP006
import Definitions.hex_f3.hex_26.Def_OAIQ847CP007
import Definitions.hex_af.hex_cf.Def_OAIQ847CP009
import Definitions.hex_24.hex_9d.Def_OAIQ847CP010

section
-- module Solutions.OAIQ847CP.Transcendence_Mobile_Scales
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Scale comparisons, format estimates and terminal compilation -/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open PolyAction MatrixApprox Compiler
open Real (exp log)

@[reducible] noncomputable def ec99905_6225_1_45 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec99905_6225_1_26

@[reducible] noncomputable def ec99905_6761_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) (nat_lit 1)

@[reducible] noncomputable def ec99905_6761_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 360) (nat_lit 1)

@[reducible] noncomputable def ec99905_6761_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) ec99905_6761_1_0

@[reducible] noncomputable def ec99905_6761_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 360) ec99905_6761_1_2

@[reducible] noncomputable def ec99905_6761_1_13 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_6761_1_10

@[reducible] noncomputable def ec99905_6761_1_15 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_6761_1_10

@[reducible] noncomputable def ec99905_6761_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 360) ec99905_6761_1_12

@[reducible] noncomputable def ec99905_6761_1_22 :
    Nat :=
  ec99905_6761_1_15 (nat_lit 1)

@[reducible] noncomputable def ec99905_6761_1_25 :
    Nat :=
  ec99905_6761_1_13 (nat_lit 1)

@[reducible] noncomputable def ec99905_6761_1_31 :
    Nat :=
  ec99905_6761_1_13 ec99905_6761_1_0

@[reducible] noncomputable def ec99905_6761_1_32 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_6761_1_25

@[reducible] noncomputable def ec99905_6761_1_33 :
    Nat :=
  Nat.mul (nat_lit 20) ec99905_6761_1_22

@[reducible] noncomputable def ec99905_6761_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 360) ec99905_6761_1_20

@[reducible] noncomputable def ec99905_6761_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 360) ec99905_6761_1_34

@[reducible] noncomputable def ec99905_6761_1_37 :
    Nat :=
  ec99905_6761_1_1 ec99905_6761_1_32

@[reducible] noncomputable def ec99905_6761_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 360) ec99905_6761_1_36

@[reducible] noncomputable def ec99905_6761_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 360) ec99905_6761_1_41

@[reducible] noncomputable def ec99905_6761_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 360) ec99905_6761_1_42

@[reducible] noncomputable def ec99905_6761_1_46 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_6761_1_44

@[reducible] noncomputable def ec99905_6761_1_47 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_6761_1_44

@[reducible] noncomputable def ec99905_6761_1_48 :
    Nat :=
  ec99905_6761_1_46 (nat_lit 1)

@[reducible] noncomputable def ec99905_6761_1_49 :
    Nat :=
  Nat.add ec99905_6761_1_33 ec99905_6761_1_31

@[reducible] noncomputable def ec99905_6761_1_50 :
    Nat :=
  ec99905_6761_1_47 (nat_lit 1)

@[reducible] noncomputable def ec99905_6761_1_54 :
    Nat :=
  ec99905_6761_1_46 ec99905_6761_1_2

@[reducible] noncomputable def ec99905_6761_1_56 :
    Nat :=
  ec99905_6761_1_47 ec99905_6761_1_2

@[reducible] noncomputable def ec99905_6761_1_60 :
    Nat :=
  ec99905_6761_1_47 ec99905_6761_1_12

@[reducible] noncomputable def ec99905_6761_1_61 :
    Nat :=
  ec99905_6761_1_46 ec99905_6761_1_12

@[reducible] noncomputable def ec99905_6761_1_64 :
    Nat :=
  Nat.mul (nat_lit 20) ec99905_6761_1_61

@[reducible] noncomputable def ec99905_6761_1_65 :
    Nat :=
  ec99905_6761_1_47 ec99905_6761_1_20

@[reducible] noncomputable def ec99905_6761_1_66 :
    Nat :=
  ec99905_6761_1_46 ec99905_6761_1_20

@[reducible] noncomputable def ec99905_6761_1_67 :
    Nat :=
  ec99905_6761_1_46 ec99905_6761_1_34

@[reducible] noncomputable def ec99905_6761_1_69 :
    Nat :=
  ec99905_6761_1_47 ec99905_6761_1_34

@[reducible] noncomputable def ec99905_6761_1_72 :
    Nat :=
  ec99905_6761_1_46 ec99905_6761_1_36

@[reducible] noncomputable def ec99905_6761_1_73 :
    Nat :=
  ec99905_6761_1_47 ec99905_6761_1_36

@[reducible] noncomputable def ec99905_6761_1_74 :
    Nat :=
  Nat.mul (nat_lit 4) ec99905_6761_1_69

@[reducible] noncomputable def ec99905_6761_1_76 :
    Nat :=
  ec99905_6761_1_46 ec99905_6761_1_41

@[reducible] noncomputable def ec99905_6761_1_77 :
    Nat :=
  ec99905_6761_1_47 ec99905_6761_1_41

@[reducible] noncomputable def ec99905_6761_1_79 :
    Nat :=
  ec99905_6761_1_47 ec99905_6761_1_42

@[reducible] noncomputable def ec99905_6761_1_83 :
    Nat :=
  ec99905_6761_1_46 ec99905_6761_1_42

@[reducible] noncomputable def ec99905_6761_1_86 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_6761_1_79

@[reducible] noncomputable def ec99905_6761_1_91 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2)) ec99905_6761_1_86

@[reducible] noncomputable def ec99905_6761_1_99 :
    Nat :=
  Nat.add ec99905_6761_1_66 ec99905_6761_1_50

@[reducible] noncomputable def ec99905_6761_1_101 :
    Nat :=
  Nat.add ec99905_6761_1_60 ec99905_6761_1_60

@[reducible] noncomputable def ec99905_6761_1_105 :
    Nat :=
  ec99905_6761_1_4 ec99905_6761_1_99

@[reducible] noncomputable def ec99905_6761_1_108 :
    Nat :=
  Nat.add ec99905_6761_1_48 ec99905_6761_1_74

@[reducible] noncomputable def ec99905_6761_1_110 :
    Nat :=
  Nat.add ec99905_6761_1_54 ec99905_6761_1_73

@[reducible] noncomputable def ec99905_6761_1_111 :
    Nat :=
  ec99905_6761_1_4 ec99905_6761_1_108

@[reducible] noncomputable def ec99905_6761_1_113 :
    Nat :=
  ec99905_6761_1_4 ec99905_6761_1_110

@[reducible] noncomputable def ec99905_6761_1_114 :
    Nat :=
  Nat.add ec99905_6761_1_83 ec99905_6761_1_56

@[reducible] noncomputable def ec99905_6761_1_115 :
    Nat :=
  Nat.add ec99905_6761_1_76 ec99905_6761_1_65

@[reducible] noncomputable def ec99905_6761_1_117 :
    Nat :=
  ec99905_6761_1_4 ec99905_6761_1_114

@[reducible] noncomputable def ec99905_6761_1_118 :
    Nat :=
  Nat.add ec99905_6761_1_64 ec99905_6761_1_79

@[reducible] noncomputable def ec99905_6761_1_119 :
    Nat :=
  ec99905_6761_1_4 ec99905_6761_1_115

@[reducible] noncomputable def ec99905_6761_1_120 :
    Nat :=
  Nat.add ec99905_6761_1_72 ec99905_6761_1_77

@[reducible] noncomputable def ec99905_6761_1_122 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1)) ec99905_6761_1_118

@[reducible] noncomputable def ec99905_6761_1_123 :
    Nat :=
  ec99905_6761_1_4 ec99905_6761_1_120

@[reducible] noncomputable def ec99905_6761_1_124 :
    Nat :=
  Nat.add ec99905_6761_1_67 ec99905_6761_1_101

@[reducible] noncomputable def ec99905_6761_1_125 :
    Nat :=
  ec99905_6761_1_1 ec99905_6761_1_124

@[reducible] noncomputable def ec99905_6761_1_126 :
    Nat :=
  Nat.add ec99905_6761_1_111 ec99905_6761_1_91

@[reducible] noncomputable def ec99905_6761_1_128 :
    Nat :=
  Nat.add ec99905_6761_1_117 ec99905_6761_1_105

@[reducible] noncomputable def ec99905_6761_1_129 :
    Nat :=
  Nat.add ec99905_6761_1_113 ec99905_6761_1_119

@[reducible] noncomputable def ec99905_6761_1_132 :
    Nat :=
  Nat.add ec99905_6761_1_125 ec99905_6761_1_123

@[reducible] noncomputable def ec99905_6761_1_133 :
    Nat :=
  Nat.add ec99905_6761_1_122 ec99905_6761_1_126

@[reducible] noncomputable def ec99905_6761_1_136 :
    Nat :=
  Nat.add ec99905_6761_1_132 ec99905_6761_1_129

@[reducible] noncomputable def ec99905_6761_1_138 :
    Nat :=
  Nat.add ec99905_6761_1_128 ec99905_6761_1_133

@[reducible] noncomputable def ec99905_7019_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec99905_7019_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def ec99905_7019_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) (nat_lit 1)

@[reducible] noncomputable def ec99905_7019_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835680921004699472739696640) (nat_lit 1)

@[reducible] noncomputable def ec99905_7019_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec99905_7019_1_1

@[reducible] noncomputable def ec99905_7019_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec99905_7019_1_5

@[reducible] noncomputable def ec99905_7019_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835680921004699472739696640) ec99905_7019_1_8

@[reducible] noncomputable def ec99905_7019_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec99905_7019_1_6

@[reducible] noncomputable def ec99905_7019_1_28 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_7019_1_20

@[reducible] noncomputable def ec99905_7019_1_29 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_7019_1_16

@[reducible] noncomputable def ec99905_7019_1_33 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_7019_1_16

@[reducible] noncomputable def ec99905_7019_1_34 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_7019_1_20

@[reducible] noncomputable def ec99905_7019_1_35 :
    Nat :=
  ec99905_7019_1_29 (nat_lit 1)

@[reducible] noncomputable def ec99905_7019_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835680921004699472739696640) ec99905_7019_1_24

@[reducible] noncomputable def ec99905_7019_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec99905_7019_1_22

@[reducible] noncomputable def ec99905_7019_1_39 :
    Nat :=
  ec99905_7019_1_34 (nat_lit 1)

@[reducible] noncomputable def ec99905_7019_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec99905_7019_1_25

@[reducible] noncomputable def ec99905_7019_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_7019_1_17

@[reducible] noncomputable def ec99905_7019_1_43 :
    Nat :=
  ec99905_7019_1_33 (nat_lit 1)

@[reducible] noncomputable def ec99905_7019_1_48 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_7019_1_40

@[reducible] noncomputable def ec99905_7019_1_53 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_7019_1_38

@[reducible] noncomputable def ec99905_7019_1_55 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_7019_1_38

@[reducible] noncomputable def ec99905_7019_1_56 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_7019_1_40

@[reducible] noncomputable def ec99905_7019_1_59 :
    Nat :=
  ec99905_7019_1_55 (nat_lit 1)

@[reducible] noncomputable def ec99905_7019_1_60 :
    Nat :=
  ec99905_7019_1_34 ec99905_7019_1_1

@[reducible] noncomputable def ec99905_7019_1_61 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835680921004699472739696640) ec99905_7019_1_37

@[reducible] noncomputable def ec99905_7019_1_62 :
    Nat :=
  Nat.mul (nat_lit 70) ec99905_7019_1_43

@[reducible] noncomputable def ec99905_7019_1_63 :
    Nat :=
  ec99905_7019_1_56 (nat_lit 1)

@[reducible] noncomputable def ec99905_7019_1_64 :
    Nat :=
  ec99905_7019_1_48 (nat_lit 1)

@[reducible] noncomputable def ec99905_7019_1_66 :
    Nat :=
  ec99905_7019_1_28 ec99905_7019_1_1

@[reducible] noncomputable def ec99905_7019_1_67 :
    Nat :=
  ec99905_7019_1_29 ec99905_7019_1_4

@[reducible] noncomputable def ec99905_7019_1_68 :
    Nat :=
  ec99905_7019_1_53 (nat_lit 1)

@[reducible] noncomputable def ec99905_7019_1_69 :
    Nat :=
  ec99905_7019_1_33 ec99905_7019_1_4

@[reducible] noncomputable def ec99905_7019_1_70 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_7019_1_41

@[reducible] noncomputable def ec99905_7019_1_72 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_7019_1_70

@[reducible] noncomputable def ec99905_7019_1_73 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_7019_1_70

@[reducible] noncomputable def ec99905_7019_1_75 :
    Nat :=
  ec99905_7019_1_73 (nat_lit 1)

@[reducible] noncomputable def ec99905_7019_1_76 :
    Nat :=
  ec99905_7019_1_72 (nat_lit 1)

@[reducible] noncomputable def ec99905_7019_1_79 :
    Nat :=
  ec99905_7019_1_56 ec99905_7019_1_6

@[reducible] noncomputable def ec99905_7019_1_80 :
    Nat :=
  ec99905_7019_1_55 ec99905_7019_1_5

@[reducible] noncomputable def ec99905_7019_1_81 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_7019_1_60

@[reducible] noncomputable def ec99905_7019_1_83 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835680921004699472739696640) ec99905_7019_1_61

@[reducible] noncomputable def ec99905_7019_1_84 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_7019_1_64

@[reducible] noncomputable def ec99905_7019_1_85 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_7019_1_67

@[reducible] noncomputable def ec99905_7019_1_86 :
    Nat → Nat :=
  Nat.add ec99905_7019_1_81

@[reducible] noncomputable def ec99905_7019_1_88 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_7019_1_75

@[reducible] noncomputable def ec99905_7019_1_89 :
    Nat :=
  ec99905_7019_1_53 ec99905_7019_1_22

@[reducible] noncomputable def ec99905_7019_1_90 :
    Nat :=
  ec99905_7019_1_56 ec99905_7019_1_25

@[reducible] noncomputable def ec99905_7019_1_91 :
    Nat :=
  ec99905_7019_1_48 ec99905_7019_1_25

@[reducible] noncomputable def ec99905_7019_1_92 :
    Nat :=
  ec99905_7019_1_73 ec99905_7019_1_11

@[reducible] noncomputable def ec99905_7019_1_93 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835680921004699472739696640) ec99905_7019_1_83

@[reducible] noncomputable def ec99905_7019_1_94 :
    Nat :=
  ec99905_7019_1_72 ec99905_7019_1_11

@[reducible] noncomputable def ec99905_7019_1_95 :
    Nat :=
  Nat.mul (nat_lit 7) ec99905_7019_1_75

@[reducible] noncomputable def ec99905_7019_1_96 :
    Nat :=
  ec99905_7019_1_55 ec99905_7019_1_22

@[reducible] noncomputable def ec99905_7019_1_97 :
    Nat :=
  Nat.mul (nat_lit 100000) ec99905_7019_1_76

@[reducible] noncomputable def ec99905_7019_1_98 :
    Nat :=
  Nat.add ec99905_7019_1_94 (nat_lit 0)

@[reducible] noncomputable def ec99905_7019_1_99 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835680921004699472739696640) ec99905_7019_1_93

@[reducible] noncomputable def ec99905_7019_1_100 :
    Nat :=
  Nat.mul (nat_lit 1000) ec99905_7019_1_91

@[reducible] noncomputable def ec99905_7019_1_101 :
    Nat :=
  ec99905_7019_1_73 ec99905_7019_1_17

@[reducible] noncomputable def ec99905_7019_1_102 :
    Nat :=
  ec99905_7019_1_72 ec99905_7019_1_17

@[reducible] noncomputable def ec99905_7019_1_103 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999551)) ec99905_7019_1_88

@[reducible] noncomputable def ec99905_7019_1_108 :
    Nat :=
  Nat.mul (nat_lit 64) ec99905_7019_1_101

@[reducible] noncomputable def ec99905_7019_1_109 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835680921004699472739696640) ec99905_7019_1_99

@[reducible] noncomputable def ec99905_7019_1_110 :
    Nat :=
  ec99905_7019_1_73 ec99905_7019_1_41

@[reducible] noncomputable def ec99905_7019_1_111 :
    Nat :=
  Nat.mul (nat_lit 10) ec99905_7019_1_102

@[reducible] noncomputable def ec99905_7019_1_114 :
    Nat :=
  ec99905_7019_1_10 ec99905_7019_1_98

@[reducible] noncomputable def ec99905_7019_1_116 :
    Nat :=
  Nat.add ec99905_7019_1_66 ec99905_7019_1_66

@[reducible] noncomputable def ec99905_7019_1_117 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835680921004699472739696640) ec99905_7019_1_109

@[reducible] noncomputable def ec99905_7019_1_118 :
    Nat :=
  Nat.add ec99905_7019_1_68 ec99905_7019_1_68

@[reducible] noncomputable def ec99905_7019_1_125 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835680921004699472739696640) ec99905_7019_1_117

@[reducible] noncomputable def ec99905_7019_1_130 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec99905_7019_1_124

@[reducible] noncomputable def ec99905_7019_1_131 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835680921004699472739696640) ec99905_7019_1_125

@[reducible] noncomputable def ec99905_7019_1_132 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_7019_1_124

@[reducible] noncomputable def ec99905_7019_1_134 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec99905_7019_1_124

@[reducible] noncomputable def ec99905_7019_1_135 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec99905_7019_1_124

@[reducible] noncomputable def ec99905_7019_1_141 :
    Nat :=
  Nat.add ec99905_7019_1_84 ec99905_7019_1_90

@[reducible] noncomputable def ec99905_7019_1_143 :
    Nat :=
  Nat.add ec99905_7019_1_80 ec99905_7019_1_89

@[reducible] noncomputable def ec99905_7019_1_146 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835680921004699472739696640) ec99905_7019_1_131

@[reducible] noncomputable def ec99905_7019_1_148 :
    Nat :=
  Nat.add ec99905_7019_1_116 ec99905_7019_1_39

@[reducible] noncomputable def ec99905_7019_1_149 :
    Nat :=
  Nat.add ec99905_7019_1_100 ec99905_7019_1_79

@[reducible] noncomputable def ec99905_7019_1_150 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835680921004699472739696640) ec99905_7019_1_146

@[reducible] noncomputable def ec99905_7019_1_152 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999)) ec99905_7019_1_141

@[reducible] noncomputable def ec99905_7019_1_154 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835680921004699472739696640) ec99905_7019_1_150

@[reducible] noncomputable def ec99905_7019_1_157 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835680921004699472739696640) ec99905_7019_1_154

@[reducible] noncomputable def ec99905_7019_1_158 :
    Nat :=
  Nat.add ec99905_7019_1_111 ec99905_7019_1_95

@[reducible] noncomputable def ec99905_7019_1_159 :
    Nat :=
  Nat.add ec99905_7019_1_97 ec99905_7019_1_110

@[reducible] noncomputable def ec99905_7019_1_160 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_7019_1_47 ec99905_7019_1_135

@[reducible] noncomputable def ec99905_7019_1_161 :
    Nat :=
  Nat.add ec99905_7019_1_96 ec99905_7019_1_118

@[reducible] noncomputable def ec99905_7019_1_164 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835680921004699472739696640) ec99905_7019_1_157

@[reducible] noncomputable def ec99905_7019_1_165 :
    Nat :=
  ec99905_7019_1_10 ec99905_7019_1_159

@[reducible] noncomputable def ec99905_7019_1_166 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_7019_1_164

@[reducible] noncomputable def ec99905_7019_1_167 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_7019_1_164

@[reducible] noncomputable def ec99905_7019_1_168 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 63)) ec99905_7019_1_158

@[reducible] noncomputable def ec99905_7019_1_169 :
    Nat :=
  ec99905_7019_1_167 (nat_lit 1)

@[reducible] noncomputable def ec99905_7019_1_171 :
    Nat :=
  ec99905_7019_1_166 (nat_lit 1)

@[reducible] noncomputable def ec99905_7019_1_173 :
    Nat :=
  ec99905_7019_1_167 ec99905_7019_1_8

@[reducible] noncomputable def ec99905_7019_1_174 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec99905_7019_1_169

@[reducible] noncomputable def ec99905_7019_1_175 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_7019_1_169

@[reducible] noncomputable def ec99905_7019_1_176 :
    Nat :=
  Nat.mul (nat_lit 70) ec99905_7019_1_169

@[reducible] noncomputable def ec99905_7019_1_178 :
    Nat :=
  ec99905_7019_1_166 ec99905_7019_1_8

@[reducible] noncomputable def ec99905_7019_1_179 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec99905_7019_1_171

@[reducible] noncomputable def ec99905_7019_1_180 :
    Nat :=
  ec99905_7019_1_86 ec99905_7019_1_148

@[reducible] noncomputable def ec99905_7019_1_181 :
    Nat :=
  ec99905_7019_1_166 ec99905_7019_1_24

@[reducible] noncomputable def ec99905_7019_1_182 :
    Nat :=
  ec99905_7019_1_167 ec99905_7019_1_24

@[reducible] noncomputable def ec99905_7019_1_183 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1208920230251174840389730303)) ec99905_7019_1_175

@[reducible] noncomputable def ec99905_7019_1_185 :
    Nat :=
  ec99905_7019_1_166 ec99905_7019_1_37

@[reducible] noncomputable def ec99905_7019_1_186 :
    Nat :=
  ec99905_7019_1_167 ec99905_7019_1_37

@[reducible] noncomputable def ec99905_7019_1_189 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_7019_1_185

@[reducible] noncomputable def ec99905_7019_1_190 :
    Nat :=
  ec99905_7019_1_166 ec99905_7019_1_61

@[reducible] noncomputable def ec99905_7019_1_191 :
    Nat :=
  ec99905_7019_1_167 ec99905_7019_1_61

@[reducible] noncomputable def ec99905_7019_1_192 :
    Nat :=
  Nat.mul (nat_lit 1) ec99905_7019_1_186

@[reducible] noncomputable def ec99905_7019_1_199 :
    Nat :=
  ec99905_7019_1_166 ec99905_7019_1_83

@[reducible] noncomputable def ec99905_7019_1_200 :
    Nat :=
  ec99905_7019_1_167 ec99905_7019_1_83

@[reducible] noncomputable def ec99905_7019_1_201 :
    Nat :=
  ec99905_7019_1_166 ec99905_7019_1_93

@[reducible] noncomputable def ec99905_7019_1_202 :
    Nat :=
  ec99905_7019_1_167 ec99905_7019_1_93

@[reducible] noncomputable def ec99905_7019_1_203 :
    Nat :=
  ec99905_7019_1_166 ec99905_7019_1_99

@[reducible] noncomputable def ec99905_7019_1_204 :
    Nat :=
  ec99905_7019_1_167 ec99905_7019_1_99

@[reducible] noncomputable def ec99905_7019_1_205 :
    Nat :=
  ec99905_7019_1_166 ec99905_7019_1_109

@[reducible] noncomputable def ec99905_7019_1_206 :
    Nat :=
  ec99905_7019_1_167 ec99905_7019_1_109

@[reducible] noncomputable def ec99905_7019_1_208 :
    Nat :=
  Nat.add ec99905_7019_1_165 ec99905_7019_1_103

@[reducible] noncomputable def ec99905_7019_1_210 :
    Nat :=
  ec99905_7019_1_166 ec99905_7019_1_117

@[reducible] noncomputable def ec99905_7019_1_211 :
    Nat :=
  Nat.add ec99905_7019_1_114 ec99905_7019_1_168

@[reducible] noncomputable def ec99905_7019_1_212 :
    Nat :=
  ec99905_7019_1_167 ec99905_7019_1_117

@[reducible] noncomputable def ec99905_7019_1_213 :
    Nat :=
  ec99905_7019_1_167 ec99905_7019_1_125

@[reducible] noncomputable def ec99905_7019_1_214 :
    Nat :=
  ec99905_7019_1_166 ec99905_7019_1_125

@[reducible] noncomputable def ec99905_7019_1_217 :
    Nat :=
  ec99905_7019_1_166 ec99905_7019_1_131

@[reducible] noncomputable def ec99905_7019_1_218 :
    Nat :=
  ec99905_7019_1_167 ec99905_7019_1_131

@[reducible] noncomputable def ec99905_7019_1_219 :
    Nat :=
  Nat.mul (nat_lit 65536) ec99905_7019_1_217

@[reducible] noncomputable def ec99905_7019_1_221 :
    Nat :=
  ec99905_7019_1_167 ec99905_7019_1_146

@[reducible] noncomputable def ec99905_7019_1_222 :
    Nat :=
  ec99905_7019_1_166 ec99905_7019_1_146

@[reducible] noncomputable def ec99905_7019_1_225 :
    Nat :=
  ec99905_7019_1_166 ec99905_7019_1_150

@[reducible] noncomputable def ec99905_7019_1_226 :
    Nat :=
  Nat.mul (nat_lit 1000) ec99905_7019_1_222

@[reducible] noncomputable def ec99905_7019_1_227 :
    Nat :=
  Nat.mul (nat_lit 3) ec99905_7019_1_221

@[reducible] noncomputable def ec99905_7019_1_228 :
    Nat :=
  ec99905_7019_1_167 ec99905_7019_1_150

@[reducible] noncomputable def ec99905_7019_1_229 :
    Nat :=
  Nat.mul (nat_lit 20) ec99905_7019_1_225

@[reducible] noncomputable def ec99905_7019_1_230 :
    Nat :=
  ec99905_7019_1_167 ec99905_7019_1_154

@[reducible] noncomputable def ec99905_7019_1_231 :
    Nat :=
  ec99905_7019_1_166 ec99905_7019_1_154

@[reducible] noncomputable def ec99905_7019_1_232 :
    Nat :=
  Nat.mul (nat_lit 10) ec99905_7019_1_228

@[reducible] noncomputable def ec99905_7019_1_234 :
    Nat :=
  ec99905_7019_1_167 ec99905_7019_1_157

@[reducible] noncomputable def ec99905_7019_1_235 :
    Nat :=
  ec99905_7019_1_166 ec99905_7019_1_157

@[reducible] noncomputable def ec99905_7019_1_237 :
    Nat :=
  Nat.mul (nat_lit 101) ec99905_7019_1_230

@[reducible] noncomputable def ec99905_7019_1_244 :
    Nat :=
  Nat.mul (nat_lit 10) ec99905_7019_1_234

@[reducible] noncomputable def ec99905_7019_1_248 :
    Nat :=
  Nat.add ec99905_7019_1_189 ec99905_7019_1_176

@[reducible] noncomputable def ec99905_7019_1_250 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 65535)) ec99905_7019_1_248

@[reducible] noncomputable def ec99905_7019_1_251 :
    Nat :=
  Nat.add ec99905_7019_1_202 ec99905_7019_1_174

@[reducible] noncomputable def ec99905_7019_1_252 :
    Nat :=
  Nat.add ec99905_7019_1_179 ec99905_7019_1_202

@[reducible] noncomputable def ec99905_7019_1_254 :
    Nat :=
  Nat.add ec99905_7019_1_191 ec99905_7019_1_192

@[reducible] noncomputable def ec99905_7019_1_255 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 65535696)) ec99905_7019_1_252

@[reducible] noncomputable def ec99905_7019_1_257 :
    Nat :=
  Nat.add ec99905_7019_1_182 ec99905_7019_1_212

@[reducible] noncomputable def ec99905_7019_1_258 :
    Nat :=
  Nat.add ec99905_7019_1_201 ec99905_7019_1_200

@[reducible] noncomputable def ec99905_7019_1_259 :
    Nat :=
  Nat.add ec99905_7019_1_213 ec99905_7019_1_173

@[reducible] noncomputable def ec99905_7019_1_260 :
    Nat :=
  ec99905_7019_1_7 ec99905_7019_1_258

@[reducible] noncomputable def ec99905_7019_1_276 :
    Nat :=
  Nat.add ec99905_7019_1_181 ec99905_7019_1_232

@[reducible] noncomputable def ec99905_7019_1_277 :
    Nat :=
  Nat.add ec99905_7019_1_205 ec99905_7019_1_210

@[reducible] noncomputable def ec99905_7019_1_278 :
    Nat :=
  ec99905_7019_1_9 ec99905_7019_1_276

@[reducible] noncomputable def ec99905_7019_1_279 :
    Nat :=
  Nat.add ec99905_7019_1_199 ec99905_7019_1_228

@[reducible] noncomputable def ec99905_7019_1_280 :
    Nat :=
  ec99905_7019_1_7 ec99905_7019_1_279

@[reducible] noncomputable def ec99905_7019_1_282 :
    Nat :=
  Nat.add ec99905_7019_1_229 ec99905_7019_1_206

@[reducible] noncomputable def ec99905_7019_1_284 :
    Nat :=
  ec99905_7019_1_9 ec99905_7019_1_282

@[reducible] noncomputable def ec99905_7019_1_285 :
    Nat :=
  Nat.add ec99905_7019_1_226 ec99905_7019_1_218

@[reducible] noncomputable def ec99905_7019_1_286 :
    Nat :=
  Nat.add ec99905_7019_1_214 ec99905_7019_1_237

@[reducible] noncomputable def ec99905_7019_1_287 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 19857407)) ec99905_7019_1_285

@[reducible] noncomputable def ec99905_7019_1_295 :
    Nat :=
  ec99905_7019_1_9 ec99905_7019_1_286

@[reducible] noncomputable def ec99905_7019_1_296 :
    Nat :=
  Nat.add ec99905_7019_1_250 ec99905_7019_1_183

@[reducible] noncomputable def ec99905_7019_1_297 :
    Nat :=
  Nat.add ec99905_7019_1_235 ec99905_7019_1_227

@[reducible] noncomputable def ec99905_7019_1_298 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 6619135999)) ec99905_7019_1_297

@[reducible] noncomputable def ec99905_7019_1_299 :
    Nat :=
  Nat.add ec99905_7019_1_178 ec99905_7019_1_257

@[reducible] noncomputable def ec99905_7019_1_300 :
    Nat :=
  Nat.add ec99905_7019_1_231 ec99905_7019_1_244

@[reducible] noncomputable def ec99905_7019_1_301 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 661913599)) ec99905_7019_1_300

@[reducible] noncomputable def ec99905_7019_1_302 :
    Nat :=
  ec99905_7019_1_9 ec99905_7019_1_299

@[reducible] noncomputable def ec99905_7019_1_305 :
    Nat :=
  Nat.add ec99905_7019_1_203 ec99905_7019_1_254

@[reducible] noncomputable def ec99905_7019_1_306 :
    Nat :=
  Nat.add ec99905_7019_1_190 ec99905_7019_1_259

@[reducible] noncomputable def ec99905_7019_1_307 :
    Nat :=
  ec99905_7019_1_9 ec99905_7019_1_306

@[reducible] noncomputable def ec99905_7019_1_309 :
    Nat :=
  ec99905_7019_1_9 ec99905_7019_1_305

@[reducible] noncomputable def ec99905_7019_1_310 :
    Nat :=
  Nat.add ec99905_7019_1_219 ec99905_7019_1_251

@[reducible] noncomputable def ec99905_7019_1_311 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 302)) ec99905_7019_1_310

@[reducible] noncomputable def ec99905_7019_1_312 :
    Nat :=
  Nat.add ec99905_7019_1_277 ec99905_7019_1_204

@[reducible] noncomputable def ec99905_7019_1_313 :
    Nat :=
  ec99905_7019_1_9 ec99905_7019_1_312

@[reducible] noncomputable def ec99905_7019_1_316 :
    Nat :=
  Nat.add ec99905_7019_1_278 ec99905_7019_1_280

@[reducible] noncomputable def ec99905_7019_1_317 :
    Nat :=
  Nat.add ec99905_7019_1_260 ec99905_7019_1_287

@[reducible] noncomputable def ec99905_7019_1_319 :
    Nat :=
  Nat.add ec99905_7019_1_255 ec99905_7019_1_309

@[reducible] noncomputable def ec99905_7019_1_320 :
    Nat :=
  Nat.add ec99905_7019_1_284 ec99905_7019_1_295

@[reducible] noncomputable def ec99905_7019_1_322 :
    Nat :=
  Nat.add ec99905_7019_1_301 ec99905_7019_1_298

@[reducible] noncomputable def ec99905_7019_1_323 :
    Nat :=
  Nat.add ec99905_7019_1_302 ec99905_7019_1_307

@[reducible] noncomputable def ec99905_7019_1_333 :
    Nat :=
  Nat.add ec99905_7019_1_311 ec99905_7019_1_313

@[reducible] noncomputable def ec99905_7019_1_334 :
    Nat :=
  Nat.add ec99905_7019_1_296 ec99905_7019_1_317

@[reducible] noncomputable def ec99905_7019_1_342 :
    Nat :=
  Nat.add ec99905_7019_1_323 ec99905_7019_1_319

@[reducible] noncomputable def ec99905_7019_1_343 :
    Nat :=
  Nat.add ec99905_7019_1_320 ec99905_7019_1_322

@[reducible] noncomputable def ec99905_7019_1_344 :
    Nat :=
  Nat.add ec99905_7019_1_316 ec99905_7019_1_333

@[reducible] noncomputable def ec99905_7019_1_368 :
    Nat :=
  Nat.add ec99905_7019_1_334 ec99905_7019_1_343

@[reducible] noncomputable def ec99905_7019_1_370 :
    Nat :=
  Nat.add ec99905_7019_1_344 ec99905_7019_1_342

/-! ## Rank losses -/

@[reducible] noncomputable def ec99905_8209_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 485000) (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10640) (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52690948) (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6322192121860) (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 812) (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96469004) (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 495200) (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671406556917033398698040) (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 598000) (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1980400) (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_43 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611832414348226074400) (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6322192121860) ec99905_8209_1_6

@[reducible] noncomputable def ec99905_8209_1_53 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611832414348226074400) ec99905_8209_1_43

@[reducible] noncomputable def ec99905_8209_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec99905_8209_1_18

@[reducible] noncomputable def ec99905_8209_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10640) ec99905_8209_1_4

@[reducible] noncomputable def ec99905_8209_1_61 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_42

@[reducible] noncomputable def ec99905_8209_1_65 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 495200) ec99905_8209_1_16

@[reducible] noncomputable def ec99905_8209_1_66 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 812) ec99905_8209_1_7

@[reducible] noncomputable def ec99905_8209_1_67 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 485000) ec99905_8209_1_0

@[reducible] noncomputable def ec99905_8209_1_70 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671406556917033398698040) ec99905_8209_1_33

@[reducible] noncomputable def ec99905_8209_1_71 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec99905_8209_1_31

@[reducible] noncomputable def ec99905_8209_1_73 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) ec99905_8209_1_19

@[reducible] noncomputable def ec99905_8209_1_75 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1980400) ec99905_8209_1_41

@[reducible] noncomputable def ec99905_8209_1_76 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) ec99905_8209_1_40

@[reducible] noncomputable def ec99905_8209_1_79 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6322187665416) ec99905_8209_1_36

@[reducible] noncomputable def ec99905_8209_1_81 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 598000) ec99905_8209_1_34

@[reducible] noncomputable def ec99905_8209_1_83 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52690948) ec99905_8209_1_5

@[reducible] noncomputable def ec99905_8209_1_84 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96469004) ec99905_8209_1_12

@[reducible] noncomputable def ec99905_8209_1_89 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_74

@[reducible] noncomputable def ec99905_8209_1_90 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_54

@[reducible] noncomputable def ec99905_8209_1_91 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_54

@[reducible] noncomputable def ec99905_8209_1_92 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_77

@[reducible] noncomputable def ec99905_8209_1_93 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_56

@[reducible] noncomputable def ec99905_8209_1_94 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_56

@[reducible] noncomputable def ec99905_8209_1_95 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_69

@[reducible] noncomputable def ec99905_8209_1_96 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_74

@[reducible] noncomputable def ec99905_8209_1_97 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_69

@[reducible] noncomputable def ec99905_8209_1_100 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_77

@[reducible] noncomputable def ec99905_8209_1_102 :
    Nat :=
  ec99905_8209_1_91 (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_104 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec99905_8209_1_71

@[reducible] noncomputable def ec99905_8209_1_106 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) ec99905_8209_1_76

@[reducible] noncomputable def ec99905_8209_1_107 :
    Nat :=
  ec99905_8209_1_92 (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_109 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_61

@[reducible] noncomputable def ec99905_8209_1_110 :
    Nat :=
  ec99905_8209_1_90 (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_116 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10640) ec99905_8209_1_55

@[reducible] noncomputable def ec99905_8209_1_117 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 495200) ec99905_8209_1_65

@[reducible] noncomputable def ec99905_8209_1_118 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) ec99905_8209_1_62

@[reducible] noncomputable def ec99905_8209_1_119 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 485000) ec99905_8209_1_67

@[reducible] noncomputable def ec99905_8209_1_120 :
    Nat :=
  ec99905_8209_1_95 (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_121 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611832414348226074400) ec99905_8209_1_53

@[reducible] noncomputable def ec99905_8209_1_123 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 812) ec99905_8209_1_66

@[reducible] noncomputable def ec99905_8209_1_125 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6322192121860) ec99905_8209_1_52

@[reducible] noncomputable def ec99905_8209_1_127 :
    Nat :=
  ec99905_8209_1_97 (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_128 :
    Nat :=
  ec99905_8209_1_96 (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_129 :
    Nat :=
  ec99905_8209_1_93 (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_130 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) ec99905_8209_1_73

@[reducible] noncomputable def ec99905_8209_1_131 :
    Nat :=
  ec99905_8209_1_89 (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_132 :
    Nat :=
  ec99905_8209_1_100 (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_133 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 598000) ec99905_8209_1_81

@[reducible] noncomputable def ec99905_8209_1_135 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52690948) ec99905_8209_1_83

@[reducible] noncomputable def ec99905_8209_1_136 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec99905_8209_1_54

@[reducible] noncomputable def ec99905_8209_1_137 :
    Nat :=
  ec99905_8209_1_94 (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_139 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671406556917033398698040) ec99905_8209_1_70

@[reducible] noncomputable def ec99905_8209_1_141 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1980400) ec99905_8209_1_75

@[reducible] noncomputable def ec99905_8209_1_142 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96469004) ec99905_8209_1_84

@[reducible] noncomputable def ec99905_8209_1_143 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6322187665416) ec99905_8209_1_79

@[reducible] noncomputable def ec99905_8209_1_146 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_125

@[reducible] noncomputable def ec99905_8209_1_147 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_143

@[reducible] noncomputable def ec99905_8209_1_149 :
    Real :=
  @ec99905_8209_1_2 (@ec99905_8209_1_51 (⟨by decide⟩ : Nat.AtLeastTwo (1 + 1)))

@[reducible] noncomputable def ec99905_8209_1_150 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_142

@[reducible] noncomputable def ec99905_8209_1_153 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_140

@[reducible] noncomputable def ec99905_8209_1_155 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_123

@[reducible] noncomputable def ec99905_8209_1_157 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_143

@[reducible] noncomputable def ec99905_8209_1_159 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_142

@[reducible] noncomputable def ec99905_8209_1_164 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_135

@[reducible] noncomputable def ec99905_8209_1_166 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_104

@[reducible] noncomputable def ec99905_8209_1_167 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_135

@[reducible] noncomputable def ec99905_8209_1_170 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_140

@[reducible] noncomputable def ec99905_8209_1_172 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_104

@[reducible] noncomputable def ec99905_8209_1_173 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_125

@[reducible] noncomputable def ec99905_8209_1_176 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_123

@[reducible] noncomputable def ec99905_8209_1_178 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_106

@[reducible] noncomputable def ec99905_8209_1_179 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_106

@[reducible] noncomputable def ec99905_8209_1_180 :
    Nat :=
  ec99905_8209_1_94 ec99905_8209_1_22

@[reducible] noncomputable def ec99905_8209_1_181 :
    Nat :=
  ec99905_8209_1_166 (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_182 :
    Nat :=
  ec99905_8209_1_97 ec99905_8209_1_27

@[reducible] noncomputable def ec99905_8209_1_183 :
    Nat :=
  Nat.mul (nat_lit 6) ec99905_8209_1_102

@[reducible] noncomputable def ec99905_8209_1_184 :
    Nat :=
  ec99905_8209_1_92 ec99905_8209_1_10

@[reducible] noncomputable def ec99905_8209_1_186 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec99905_8209_1_136

@[reducible] noncomputable def ec99905_8209_1_187 :
    Nat :=
  Nat.add ec99905_8209_1_110 (nat_lit 0)

@[reducible] noncomputable def ec99905_8209_1_188 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671406556917033398698040) ec99905_8209_1_139

@[reducible] noncomputable def ec99905_8209_1_189 :
    Nat :=
  ec99905_8209_1_91 ec99905_8209_1_18

@[reducible] noncomputable def ec99905_8209_1_190 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_8209_1_137

@[reducible] noncomputable def ec99905_8209_1_191 :
    Nat :=
  ec99905_8209_1_89 ec99905_8209_1_45

@[reducible] noncomputable def ec99905_8209_1_192 :
    Nat :=
  ec99905_8209_1_167 (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_193 :
    Nat :=
  ec99905_8209_1_178 (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_194 :
    Nat :=
  ec99905_8209_1_157 (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_195 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) ec99905_8209_1_118

@[reducible] noncomputable def ec99905_8209_1_197 :
    Nat :=
  ec99905_8209_1_159 (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_198 :
    Nat :=
  Nat.mul (nat_lit 2) ec99905_8209_1_137

@[reducible] noncomputable def ec99905_8209_1_199 :
    Nat :=
  ec99905_8209_1_96 ec99905_8209_1_45

@[reducible] noncomputable def ec99905_8209_1_200 :
    Nat :=
  ec99905_8209_1_95 ec99905_8209_1_27

@[reducible] noncomputable def ec99905_8209_1_201 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 598000) ec99905_8209_1_133

@[reducible] noncomputable def ec99905_8209_1_202 :
    Nat :=
  Nat.mul (nat_lit 2) ec99905_8209_1_129

@[reducible] noncomputable def ec99905_8209_1_203 :
    Nat :=
  ec99905_8209_1_155 (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_204 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 495200) ec99905_8209_1_117

@[reducible] noncomputable def ec99905_8209_1_205 :
    Nat :=
  ec99905_8209_1_147 (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_207 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10640) ec99905_8209_1_116

@[reducible] noncomputable def ec99905_8209_1_209 :
    Nat :=
  ec99905_8209_1_170 (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_210 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_8209_1_107

@[reducible] noncomputable def ec99905_8209_1_211 :
    Nat :=
  ec99905_8209_1_93 ec99905_8209_1_22

@[reducible] noncomputable def ec99905_8209_1_212 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_8209_1_132

@[reducible] noncomputable def ec99905_8209_1_213 :
    Nat :=
  ec99905_8209_1_164 (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_214 :
    Nat :=
  ec99905_8209_1_173 (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_215 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) ec99905_8209_1_130

@[reducible] noncomputable def ec99905_8209_1_216 :
    Real → Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_8209_1_151

@[reducible] noncomputable def ec99905_8209_1_217 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_8209_1_127

@[reducible] noncomputable def ec99905_8209_1_218 :
    Nat :=
  ec99905_8209_1_90 ec99905_8209_1_18

@[reducible] noncomputable def ec99905_8209_1_219 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 485000) ec99905_8209_1_119

@[reducible] noncomputable def ec99905_8209_1_220 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_109

@[reducible] noncomputable def ec99905_8209_1_221 :
    Nat :=
  ec99905_8209_1_179 (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_222 :
    Nat :=
  ec99905_8209_1_146 (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_223 :
    Nat :=
  Nat.mul (nat_lit 70) ec99905_8209_1_131

@[reducible] noncomputable def ec99905_8209_1_226 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1980400) ec99905_8209_1_141

@[reducible] noncomputable def ec99905_8209_1_227 :
    Nat :=
  Nat.mul (nat_lit 4) ec99905_8209_1_120

@[reducible] noncomputable def ec99905_8209_1_228 :
    Nat :=
  ec99905_8209_1_150 (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_229 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611832414348226074400) ec99905_8209_1_121

@[reducible] noncomputable def ec99905_8209_1_230 :
    Nat :=
  ec99905_8209_1_153 (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_234 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_186

@[reducible] noncomputable def ec99905_8209_1_235 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_207

@[reducible] noncomputable def ec99905_8209_1_236 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_195

@[reducible] noncomputable def ec99905_8209_1_237 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_195

@[reducible] noncomputable def ec99905_8209_1_238 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_207

@[reducible] noncomputable def ec99905_8209_1_242 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_186

@[reducible] noncomputable def ec99905_8209_1_243 :
    Nat :=
  ec99905_8209_1_179 ec99905_8209_1_40

@[reducible] noncomputable def ec99905_8209_1_246 :
    Nat :=
  ec99905_8209_1_166 ec99905_8209_1_31

@[reducible] noncomputable def ec99905_8209_1_247 :
    Nat :=
  ec99905_8209_1_234 (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_248 :
    Nat :=
  ec99905_8209_1_238 (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_249 :
    Nat :=
  ec99905_8209_1_164 ec99905_8209_1_5

@[reducible] noncomputable def ec99905_8209_1_252 :
    Nat :=
  ec99905_8209_1_170 ec99905_8209_1_22

@[reducible] noncomputable def ec99905_8209_1_253 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611832414348226074400) ec99905_8209_1_229

@[reducible] noncomputable def ec99905_8209_1_255 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_8209_1_194

@[reducible] noncomputable def ec99905_8209_1_256 :
    Nat :=
  ec99905_8209_1_176 ec99905_8209_1_7

@[reducible] noncomputable def ec99905_8209_1_257 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_220

@[reducible] noncomputable def ec99905_8209_1_258 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1980400) ec99905_8209_1_226

@[reducible] noncomputable def ec99905_8209_1_259 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671406556917033398698040) ec99905_8209_1_188

@[reducible] noncomputable def ec99905_8209_1_260 :
    Nat :=
  ec99905_8209_1_167 ec99905_8209_1_5

@[reducible] noncomputable def ec99905_8209_1_261 :
    Nat :=
  Nat.mul (nat_lit 200) ec99905_8209_1_192

@[reducible] noncomputable def ec99905_8209_1_263 :
    Nat :=
  ec99905_8209_1_155 ec99905_8209_1_7

@[reducible] noncomputable def ec99905_8209_1_264 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec99905_8209_1_213

@[reducible] noncomputable def ec99905_8209_1_265 :
    Nat :=
  ec99905_8209_1_178 ec99905_8209_1_40

@[reducible] noncomputable def ec99905_8209_1_266 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_8209_1_199

@[reducible] noncomputable def ec99905_8209_1_270 :
    Nat :=
  Nat.mul (nat_lit 12058624) ec99905_8209_1_197

@[reducible] noncomputable def ec99905_8209_1_271 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec99905_8209_1_222

@[reducible] noncomputable def ec99905_8209_1_272 :
    Nat :=
  ec99905_8209_1_172 ec99905_8209_1_31

@[reducible] noncomputable def ec99905_8209_1_273 :
    Nat :=
  ec99905_8209_1_147 ec99905_8209_1_36

@[reducible] noncomputable def ec99905_8209_1_274 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_8209_1_221

@[reducible] noncomputable def ec99905_8209_1_275 :
    Nat :=
  Nat.mul (nat_lit 24117248) ec99905_8209_1_214

@[reducible] noncomputable def ec99905_8209_1_276 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_8209_1_230

@[reducible] noncomputable def ec99905_8209_1_277 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) ec99905_8209_1_215

@[reducible] noncomputable def ec99905_8209_1_278 :
    Nat :=
  ec99905_8209_1_237 (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_279 :
    Nat :=
  ec99905_8209_1_242 (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_281 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 495200) ec99905_8209_1_204

@[reducible] noncomputable def ec99905_8209_1_284 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 485000) ec99905_8209_1_219

@[reducible] noncomputable def ec99905_8209_1_285 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 598000) ec99905_8209_1_201

@[reducible] noncomputable def ec99905_8209_1_286 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_8209_1_189

@[reducible] noncomputable def ec99905_8209_1_287 :
    Nat :=
  ec99905_8209_1_153 ec99905_8209_1_22

@[reducible] noncomputable def ec99905_8209_1_290 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_8209_1_180

@[reducible] noncomputable def ec99905_8209_1_291 :
    Nat :=
  ec99905_8209_1_236 (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_293 :
    Nat :=
  Nat.mul (nat_lit 1580546916352) ec99905_8209_1_205

@[reducible] noncomputable def ec99905_8209_1_294 :
    Nat :=
  ec99905_8209_1_146 ec99905_8209_1_6

@[reducible] noncomputable def ec99905_8209_1_297 :
    Nat :=
  ec99905_8209_1_150 ec99905_8209_1_12

@[reducible] noncomputable def ec99905_8209_1_298 :
    Nat :=
  Nat.mul (nat_lit 2) ec99905_8209_1_194

@[reducible] noncomputable def ec99905_8209_1_299 :
    Nat :=
  ec99905_8209_1_28 ec99905_8209_1_217

@[reducible] noncomputable def ec99905_8209_1_300 :
    Nat :=
  ec99905_8209_1_32 ec99905_8209_1_190

@[reducible] noncomputable def ec99905_8209_1_301 :
    Nat :=
  ec99905_8209_1_35 ec99905_8209_1_187

@[reducible] noncomputable def ec99905_8209_1_303 :
    Nat :=
  ec99905_8209_1_9 ec99905_8209_1_210

@[reducible] noncomputable def ec99905_8209_1_305 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_8209_1_256

@[reducible] noncomputable def ec99905_8209_1_306 :
    Nat :=
  ec99905_8209_1_242 ec99905_8209_1_18

@[reducible] noncomputable def ec99905_8209_1_307 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671406556917033398698040) ec99905_8209_1_259

@[reducible] noncomputable def ec99905_8209_1_308 :
    Nat :=
  ec99905_8209_1_235 ec99905_8209_1_4

@[reducible] noncomputable def ec99905_8209_1_309 :
    Nat :=
  ec99905_8209_1_178 ec99905_8209_1_76

@[reducible] noncomputable def ec99905_8209_1_310 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 495200) ec99905_8209_1_281

@[reducible] noncomputable def ec99905_8209_1_311 :
    Nat :=
  Nat.mul (nat_lit 300) ec99905_8209_1_291

@[reducible] noncomputable def ec99905_8209_1_312 :
    Nat :=
  ec99905_8209_1_157 ec99905_8209_1_79

@[reducible] noncomputable def ec99905_8209_1_313 :
    Nat :=
  Nat.mul (nat_lit 4) ec99905_8209_1_247

@[reducible] noncomputable def ec99905_8209_1_314 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 485000) ec99905_8209_1_284

@[reducible] noncomputable def ec99905_8209_1_315 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) ec99905_8209_1_277

@[reducible] noncomputable def ec99905_8209_1_316 :
    Nat :=
  ec99905_8209_1_234 ec99905_8209_1_18

@[reducible] noncomputable def ec99905_8209_1_317 :
    Nat :=
  ec99905_8209_1_155 ec99905_8209_1_66

@[reducible] noncomputable def ec99905_8209_1_318 :
    Nat :=
  ec99905_8209_1_146 ec99905_8209_1_52

@[reducible] noncomputable def ec99905_8209_1_319 :
    Nat :=
  ec99905_8209_1_236 ec99905_8209_1_17

@[reducible] noncomputable def ec99905_8209_1_320 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_257

@[reducible] noncomputable def ec99905_8209_1_321 :
    Nat :=
  ec99905_8209_1_173 ec99905_8209_1_52

@[reducible] noncomputable def ec99905_8209_1_322 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1980400) ec99905_8209_1_258

@[reducible] noncomputable def ec99905_8209_1_323 :
    Nat :=
  Nat.mul (nat_lit 3) ec99905_8209_1_243

@[reducible] noncomputable def ec99905_8209_1_324 :
    Nat :=
  Nat.mul (nat_lit 7) ec99905_8209_1_278

@[reducible] noncomputable def ec99905_8209_1_325 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_8209_1_278

@[reducible] noncomputable def ec99905_8209_1_326 :
    Nat :=
  Nat.mul (nat_lit 65536) ec99905_8209_1_260

@[reducible] noncomputable def ec99905_8209_1_327 :
    Nat :=
  ec99905_8209_1_166 ec99905_8209_1_71

@[reducible] noncomputable def ec99905_8209_1_328 :
    Nat :=
  ec99905_8209_1_153 ec99905_8209_1_56

@[reducible] noncomputable def ec99905_8209_1_329 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 598000) ec99905_8209_1_285

@[reducible] noncomputable def ec99905_8209_1_330 :
    Nat :=
  ec99905_8209_1_164 ec99905_8209_1_83

@[reducible] noncomputable def ec99905_8209_1_331 :
    Nat :=
  ec99905_8209_1_172 ec99905_8209_1_71

@[reducible] noncomputable def ec99905_8209_1_332 :
    Nat :=
  ec99905_8209_1_176 ec99905_8209_1_66

@[reducible] noncomputable def ec99905_8209_1_334 :
    Nat :=
  ec99905_8209_1_237 ec99905_8209_1_17

@[reducible] noncomputable def ec99905_8209_1_335 :
    Nat :=
  ec99905_8209_1_159 ec99905_8209_1_84

@[reducible] noncomputable def ec99905_8209_1_336 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_8209_1_287

@[reducible] noncomputable def ec99905_8209_1_337 :
    Nat :=
  ec99905_8209_1_238 ec99905_8209_1_4

@[reducible] noncomputable def ec99905_8209_1_338 :
    Nat :=
  ec99905_8209_1_150 ec99905_8209_1_84

@[reducible] noncomputable def ec99905_8209_1_339 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611832414348226074400) ec99905_8209_1_253

@[reducible] noncomputable def ec99905_8209_1_340 :
    Nat :=
  ec99905_8209_1_170 ec99905_8209_1_56

@[reducible] noncomputable def ec99905_8209_1_341 :
    Nat → Nat :=
  Nat.add ec99905_8209_1_336

@[reducible] noncomputable def ec99905_8209_1_342 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_315

@[reducible] noncomputable def ec99905_8209_1_343 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_315

@[reducible] noncomputable def ec99905_8209_1_344 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1580546916349)) ec99905_8209_1_255

@[reducible] noncomputable def ec99905_8209_1_345 :
    Nat :=
  ec99905_8209_1_236 ec99905_8209_1_62

@[reducible] noncomputable def ec99905_8209_1_346 :
    Nat :=
  ec99905_8209_1_235 ec99905_8209_1_55

@[reducible] noncomputable def ec99905_8209_1_347 :
    Nat :=
  Nat.mul (nat_lit 2) ec99905_8209_1_332

@[reducible] noncomputable def ec99905_8209_1_348 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 598000) ec99905_8209_1_329

@[reducible] noncomputable def ec99905_8209_1_349 :
    Nat :=
  ec99905_8209_1_342 (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_350 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_8209_1_337

@[reducible] noncomputable def ec99905_8209_1_351 :
    Nat :=
  Nat.mul (nat_lit 2) ec99905_8209_1_335

@[reducible] noncomputable def ec99905_8209_1_352 :
    Nat :=
  ec99905_8209_1_343 (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_353 :
    Nat :=
  Nat.add ec99905_8209_1_319 (nat_lit 0)

@[reducible] noncomputable def ec99905_8209_1_354 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671406556917033398698040) ec99905_8209_1_307

@[reducible] noncomputable def ec99905_8209_1_355 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611832414348226074400) ec99905_8209_1_339

@[reducible] noncomputable def ec99905_8209_1_356 :
    Nat :=
  Nat.mul (nat_lit 65536) ec99905_8209_1_321

@[reducible] noncomputable def ec99905_8209_1_357 :
    Nat :=
  ec99905_8209_1_234 ec99905_8209_1_54

@[reducible] noncomputable def ec99905_8209_1_358 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_320

@[reducible] noncomputable def ec99905_8209_1_359 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_8209_1_328

@[reducible] noncomputable def ec99905_8209_1_360 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 485000) ec99905_8209_1_314

@[reducible] noncomputable def ec99905_8209_1_361 :
    Nat :=
  Nat.mul (nat_lit 200) ec99905_8209_1_308

@[reducible] noncomputable def ec99905_8209_1_362 :
    Nat :=
  ec99905_8209_1_238 ec99905_8209_1_55

@[reducible] noncomputable def ec99905_8209_1_363 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1980400) ec99905_8209_1_322

@[reducible] noncomputable def ec99905_8209_1_364 :
    Nat :=
  Nat.mul (nat_lit 7) ec99905_8209_1_337

@[reducible] noncomputable def ec99905_8209_1_365 :
    Nat :=
  Nat.add ec99905_8209_1_306 (nat_lit 0)

@[reducible] noncomputable def ec99905_8209_1_366 :
    Nat :=
  ec99905_8209_1_242 ec99905_8209_1_54

@[reducible] noncomputable def ec99905_8209_1_367 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 495200) ec99905_8209_1_310

@[reducible] noncomputable def ec99905_8209_1_368 :
    Nat :=
  ec99905_8209_1_237 ec99905_8209_1_62

@[reducible] noncomputable def ec99905_8209_1_369 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_360

@[reducible] noncomputable def ec99905_8209_1_370 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2551)) ec99905_8209_1_325

@[reducible] noncomputable def ec99905_8209_1_371 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_367

@[reducible] noncomputable def ec99905_8209_1_372 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_367

@[reducible] noncomputable def ec99905_8209_1_373 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_363

@[reducible] noncomputable def ec99905_8209_1_374 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_363

@[reducible] noncomputable def ec99905_8209_1_375 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_360

@[reducible] noncomputable def ec99905_8209_1_379 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671406556917033398698040) ec99905_8209_1_354

@[reducible] noncomputable def ec99905_8209_1_380 :
    Nat :=
  ec99905_8209_1_238 ec99905_8209_1_116

@[reducible] noncomputable def ec99905_8209_1_381 :
    Nat :=
  ec99905_8209_1_373 (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_382 :
    Nat :=
  ec99905_8209_1_237 ec99905_8209_1_118

@[reducible] noncomputable def ec99905_8209_1_383 :
    Nat :=
  ec99905_8209_1_343 ec99905_8209_1_19

@[reducible] noncomputable def ec99905_8209_1_384 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_358

@[reducible] noncomputable def ec99905_8209_1_385 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 598000) ec99905_8209_1_348

@[reducible] noncomputable def ec99905_8209_1_386 :
    Nat :=
  Nat.mul (nat_lit 64) ec99905_8209_1_368

@[reducible] noncomputable def ec99905_8209_1_387 :
    Nat :=
  ec99905_8209_1_372 (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_388 :
    Nat :=
  ec99905_8209_1_342 ec99905_8209_1_19

@[reducible] noncomputable def ec99905_8209_1_390 :
    Nat :=
  ec99905_8209_1_235 ec99905_8209_1_116

@[reducible] noncomputable def ec99905_8209_1_391 :
    Nat :=
  Nat.add ec99905_8209_1_346 (nat_lit 0)

@[reducible] noncomputable def ec99905_8209_1_392 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_8209_1_352

@[reducible] noncomputable def ec99905_8209_1_393 :
    Nat :=
  ec99905_8209_1_374 (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_394 :
    Nat :=
  ec99905_8209_1_369 (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_395 :
    Nat :=
  ec99905_8209_1_242 ec99905_8209_1_136

@[reducible] noncomputable def ec99905_8209_1_396 :
    Nat :=
  Nat.mul (nat_lit 10) ec99905_8209_1_345

@[reducible] noncomputable def ec99905_8209_1_397 :
    Nat :=
  ec99905_8209_1_371 (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_398 :
    Nat :=
  ec99905_8209_1_375 (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_399 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611832414348226074400) ec99905_8209_1_355

@[reducible] noncomputable def ec99905_8209_1_400 :
    Nat :=
  Nat.mul (nat_lit 4) ec99905_8209_1_352

@[reducible] noncomputable def ec99905_8209_1_404 :
    Nat :=
  ec99905_8209_1_13 ec99905_8209_1_353

@[reducible] noncomputable def ec99905_8209_1_406 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_379

@[reducible] noncomputable def ec99905_8209_1_407 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1551)) ec99905_8209_1_350

@[reducible] noncomputable def ec99905_8209_1_408 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_379

@[reducible] noncomputable def ec99905_8209_1_409 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_385

@[reducible] noncomputable def ec99905_8209_1_410 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_385

@[reducible] noncomputable def ec99905_8209_1_412 :
    Nat :=
  Nat.add ec99905_8209_1_218 ec99905_8209_1_183

@[reducible] noncomputable def ec99905_8209_1_413 :
    Nat :=
  Nat.add ec99905_8209_1_202 ec99905_8209_1_180

@[reducible] noncomputable def ec99905_8209_1_414 :
    Nat :=
  ec99905_8209_1_408 (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_415 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_8209_1_394

@[reducible] noncomputable def ec99905_8209_1_416 :
    Nat :=
  Nat.add ec99905_8209_1_211 ec99905_8209_1_198

@[reducible] noncomputable def ec99905_8209_1_417 :
    Nat :=
  Nat.mul (nat_lit 10) ec99905_8209_1_390

@[reducible] noncomputable def ec99905_8209_1_418 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_8209_1_398

@[reducible] noncomputable def ec99905_8209_1_419 :
    Nat :=
  Nat.mul (nat_lit 70) ec99905_8209_1_398

@[reducible] noncomputable def ec99905_8209_1_420 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_384

@[reducible] noncomputable def ec99905_8209_1_421 :
    Nat :=
  ec99905_8209_1_406 (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_422 :
    Nat :=
  Nat.add ec99905_8209_1_212 ec99905_8209_1_184

@[reducible] noncomputable def ec99905_8209_1_423 :
    Nat :=
  ec99905_8209_1_342 ec99905_8209_1_73

@[reducible] noncomputable def ec99905_8209_1_425 :
    Nat :=
  ec99905_8209_1_371 ec99905_8209_1_16

@[reducible] noncomputable def ec99905_8209_1_426 :
    Nat :=
  ec99905_8209_1_343 ec99905_8209_1_73

@[reducible] noncomputable def ec99905_8209_1_428 :
    Nat :=
  ec99905_8209_1_374 ec99905_8209_1_41

@[reducible] noncomputable def ec99905_8209_1_429 :
    Nat :=
  ec99905_8209_1_372 ec99905_8209_1_16

@[reducible] noncomputable def ec99905_8209_1_430 :
    Nat :=
  ec99905_8209_1_369 ec99905_8209_1_0

@[reducible] noncomputable def ec99905_8209_1_431 :
    Nat :=
  ec99905_8209_1_409 (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_432 :
    Nat :=
  ec99905_8209_1_410 (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_433 :
    Nat :=
  Nat.add ec99905_8209_1_227 ec99905_8209_1_182

@[reducible] noncomputable def ec99905_8209_1_434 :
    Nat :=
  Nat.mul (nat_lit 64) ec99905_8209_1_380

@[reducible] noncomputable def ec99905_8209_1_435 :
    Nat :=
  ec99905_8209_1_373 ec99905_8209_1_41

@[reducible] noncomputable def ec99905_8209_1_436 :
    Nat :=
  ec99905_8209_1_375 ec99905_8209_1_0

@[reducible] noncomputable def ec99905_8209_1_437 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611832414348226074400) ec99905_8209_1_399

@[reducible] noncomputable def ec99905_8209_1_440 :
    Nat :=
  ec99905_8209_1_13 ec99905_8209_1_391

@[reducible] noncomputable def ec99905_8209_1_441 :
    Nat :=
  ec99905_8209_1_32 ec99905_8209_1_392

@[reducible] noncomputable def ec99905_8209_1_445 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_8209_1_429

@[reducible] noncomputable def ec99905_8209_1_447 :
    Nat :=
  ec99905_8209_1_372 ec99905_8209_1_65

@[reducible] noncomputable def ec99905_8209_1_448 :
    Nat :=
  Nat.mul (nat_lit 2) ec99905_8209_1_414

@[reducible] noncomputable def ec99905_8209_1_449 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_420

@[reducible] noncomputable def ec99905_8209_1_450 :
    Nat → Nat :=
  Nat.add ec99905_8209_1_441

@[reducible] noncomputable def ec99905_8209_1_451 :
    Nat :=
  ec99905_8209_1_342 ec99905_8209_1_130

@[reducible] noncomputable def ec99905_8209_1_452 :
    Nat :=
  Nat.mul (nat_lit 70) ec99905_8209_1_428

@[reducible] noncomputable def ec99905_8209_1_453 :
    Nat :=
  ec99905_8209_1_373 ec99905_8209_1_75

@[reducible] noncomputable def ec99905_8209_1_454 :
    Nat :=
  Nat.mul (nat_lit 70) ec99905_8209_1_425

@[reducible] noncomputable def ec99905_8209_1_455 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_8209_1_414

@[reducible] noncomputable def ec99905_8209_1_456 :
    Nat :=
  Nat.add ec99905_8209_1_209 ec99905_8209_1_252

@[reducible] noncomputable def ec99905_8209_1_457 :
    Nat :=
  ec99905_8209_1_410 ec99905_8209_1_34

@[reducible] noncomputable def ec99905_8209_1_458 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_8209_1_432

@[reducible] noncomputable def ec99905_8209_1_459 :
    Nat :=
  ec99905_8209_1_409 ec99905_8209_1_34

@[reducible] noncomputable def ec99905_8209_1_460 :
    Nat :=
  Nat.mul (nat_lit 3) ec99905_8209_1_436

@[reducible] noncomputable def ec99905_8209_1_461 :
    Nat :=
  ec99905_8209_1_408 ec99905_8209_1_33

@[reducible] noncomputable def ec99905_8209_1_462 :
    Nat :=
  ec99905_8209_1_406 ec99905_8209_1_33

@[reducible] noncomputable def ec99905_8209_1_463 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec99905_8209_1_414

@[reducible] noncomputable def ec99905_8209_1_464 :
    Nat :=
  ec99905_8209_1_369 ec99905_8209_1_67

@[reducible] noncomputable def ec99905_8209_1_465 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_8209_1_435

@[reducible] noncomputable def ec99905_8209_1_466 :
    Nat :=
  ec99905_8209_1_371 ec99905_8209_1_65

@[reducible] noncomputable def ec99905_8209_1_467 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec99905_8209_1_421

@[reducible] noncomputable def ec99905_8209_1_468 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_8209_1_428

@[reducible] noncomputable def ec99905_8209_1_469 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_8209_1_425

@[reducible] noncomputable def ec99905_8209_1_470 :
    Nat :=
  Nat.mul (nat_lit 70) ec99905_8209_1_432

@[reducible] noncomputable def ec99905_8209_1_471 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_8209_1_431

@[reducible] noncomputable def ec99905_8209_1_472 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611832414348226074400) ec99905_8209_1_437

@[reducible] noncomputable def ec99905_8209_1_473 :
    Nat :=
  ec99905_8209_1_343 ec99905_8209_1_130

@[reducible] noncomputable def ec99905_8209_1_474 :
    Nat :=
  ec99905_8209_1_374 ec99905_8209_1_75

@[reducible] noncomputable def ec99905_8209_1_475 :
    Nat :=
  Nat.mul (nat_lit 50) ec99905_8209_1_430

@[reducible] noncomputable def ec99905_8209_1_476 :
    Nat :=
  ec99905_8209_1_375 ec99905_8209_1_67

@[reducible] noncomputable def ec99905_8209_1_477 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 117429)) ec99905_8209_1_418

@[reducible] noncomputable def ec99905_8209_1_479 :
    Nat :=
  Nat.add ec99905_8209_1_261 ec99905_8209_1_249

@[reducible] noncomputable def ec99905_8209_1_482 :
    Nat :=
  ec99905_8209_1_373 ec99905_8209_1_141

@[reducible] noncomputable def ec99905_8209_1_483 :
    Nat :=
  ec99905_8209_1_372 ec99905_8209_1_117

@[reducible] noncomputable def ec99905_8209_1_484 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_8209_1_446

@[reducible] noncomputable def ec99905_8209_1_485 :
    Nat :=
  Nat.mul (nat_lit 2) ec99905_8209_1_474

@[reducible] noncomputable def ec99905_8209_1_486 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_8209_1_464

@[reducible] noncomputable def ec99905_8209_1_487 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec99905_8209_1_446

@[reducible] noncomputable def ec99905_8209_1_488 :
    Nat :=
  ec99905_8209_1_409 ec99905_8209_1_81

@[reducible] noncomputable def ec99905_8209_1_491 :
    Nat :=
  Nat.mul (nat_lit 6) ec99905_8209_1_451

@[reducible] noncomputable def ec99905_8209_1_492 :
    Nat :=
  ec99905_8209_1_374 ec99905_8209_1_141

@[reducible] noncomputable def ec99905_8209_1_493 :
    Nat :=
  ec99905_8209_1_342 ec99905_8209_1_215

@[reducible] noncomputable def ec99905_8209_1_494 :
    Nat :=
  Nat.add ec99905_8209_1_274 ec99905_8209_1_265

@[reducible] noncomputable def ec99905_8209_1_496 :
    Nat :=
  ec99905_8209_1_408 ec99905_8209_1_70

@[reducible] noncomputable def ec99905_8209_1_497 :
    Nat :=
  Nat.mul (nat_lit 3) ec99905_8209_1_457

@[reducible] noncomputable def ec99905_8209_1_498 :
    Nat :=
  Nat.mul (nat_lit 4) ec99905_8209_1_461

@[reducible] noncomputable def ec99905_8209_1_499 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_449

@[reducible] noncomputable def ec99905_8209_1_500 :
    Nat :=
  ec99905_8209_1_343 ec99905_8209_1_215

@[reducible] noncomputable def ec99905_8209_1_501 :
    Nat :=
  Nat.mul (nat_lit 2) ec99905_8209_1_466

@[reducible] noncomputable def ec99905_8209_1_502 :
    Nat :=
  ec99905_8209_1_406 ec99905_8209_1_70

@[reducible] noncomputable def ec99905_8209_1_503 :
    Nat :=
  Nat.mul (nat_lit 50) ec99905_8209_1_459

@[reducible] noncomputable def ec99905_8209_1_504 :
    Nat :=
  Nat.add ec99905_8209_1_273 ec99905_8209_1_298

@[reducible] noncomputable def ec99905_8209_1_505 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec99905_8209_1_446

@[reducible] noncomputable def ec99905_8209_1_506 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec99905_8209_1_446

@[reducible] noncomputable def ec99905_8209_1_507 :
    Nat :=
  Nat.mul (nat_lit 50) ec99905_8209_1_453

@[reducible] noncomputable def ec99905_8209_1_508 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec99905_8209_1_446

@[reducible] noncomputable def ec99905_8209_1_509 :
    Nat :=
  Nat.mul (nat_lit 50) ec99905_8209_1_447

@[reducible] noncomputable def ec99905_8209_1_510 :
    Nat :=
  ec99905_8209_1_371 ec99905_8209_1_117

@[reducible] noncomputable def ec99905_8209_1_511 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611832414348226074400) ec99905_8209_1_472

@[reducible] noncomputable def ec99905_8209_1_512 :
    Nat :=
  ec99905_8209_1_410 ec99905_8209_1_81

@[reducible] noncomputable def ec99905_8209_1_513 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec99905_8209_1_446

@[reducible] noncomputable def ec99905_8209_1_514 :
    Nat :=
  ec99905_8209_1_375 ec99905_8209_1_119

@[reducible] noncomputable def ec99905_8209_1_515 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec99905_8209_1_446

@[reducible] noncomputable def ec99905_8209_1_516 :
    Nat :=
  Nat.mul (nat_lit 4) ec99905_8209_1_476

@[reducible] noncomputable def ec99905_8209_1_517 :
    Nat :=
  Nat.add ec99905_8209_1_294 ec99905_8209_1_271

@[reducible] noncomputable def ec99905_8209_1_518 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2417851639229258348363767)) ec99905_8209_1_455

@[reducible] noncomputable def ec99905_8209_1_519 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 139789)) ec99905_8209_1_458

@[reducible] noncomputable def ec99905_8209_1_524 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 479789)) ec99905_8209_1_468

@[reducible] noncomputable def ec99905_8209_1_526 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 119929)) ec99905_8209_1_469

@[reducible] noncomputable def ec99905_8209_1_533 :
    Nat :=
  ec99905_8209_1_409 ec99905_8209_1_133

@[reducible] noncomputable def ec99905_8209_1_535 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_8209_1_483

@[reducible] noncomputable def ec99905_8209_1_536 :
    Nat :=
  Nat.add ec99905_8209_1_340 ec99905_8209_1_252

@[reducible] noncomputable def ec99905_8209_1_538 :
    Nat :=
  ec99905_8209_1_373 ec99905_8209_1_226

@[reducible] noncomputable def ec99905_8209_1_539 :
    Nat :=
  ec99905_8209_1_374 ec99905_8209_1_226

@[reducible] noncomputable def ec99905_8209_1_540 :
    Nat :=
  Nat.mul (nat_lit 3) ec99905_8209_1_492

@[reducible] noncomputable def ec99905_8209_1_541 :
    Nat :=
  Nat.add ec99905_8209_1_330 ec99905_8209_1_264

@[reducible] noncomputable def ec99905_8209_1_542 :
    Nat :=
  Nat.mul (nat_lit 3) ec99905_8209_1_512

@[reducible] noncomputable def ec99905_8209_1_544 :
    Nat :=
  ec99905_8209_1_375 ec99905_8209_1_219

@[reducible] noncomputable def ec99905_8209_1_545 :
    Nat :=
  ec99905_8209_1_369 ec99905_8209_1_219

@[reducible] noncomputable def ec99905_8209_1_547 :
    Nat :=
  Nat.mul (nat_lit 2) ec99905_8209_1_493

@[reducible] noncomputable def ec99905_8209_1_548 :
    Nat :=
  Nat.mul (nat_lit 4) ec99905_8209_1_510

@[reducible] noncomputable def ec99905_8209_1_549 :
    Nat :=
  ec99905_8209_1_342 ec99905_8209_1_277

@[reducible] noncomputable def ec99905_8209_1_550 :
    Nat :=
  Nat.add ec99905_8209_1_270 ec99905_8209_1_338

@[reducible] noncomputable def ec99905_8209_1_551 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_499

@[reducible] noncomputable def ec99905_8209_1_553 :
    Nat :=
  Nat.add ec99905_8209_1_275 ec99905_8209_1_318

@[reducible] noncomputable def ec99905_8209_1_554 :
    Nat :=
  ec99905_8209_1_406 ec99905_8209_1_139

@[reducible] noncomputable def ec99905_8209_1_555 :
    Nat :=
  Nat.add ec99905_8209_1_246 ec99905_8209_1_331

@[reducible] noncomputable def ec99905_8209_1_557 :
    Nat :=
  ec99905_8209_1_371 ec99905_8209_1_204

@[reducible] noncomputable def ec99905_8209_1_558 :
    Nat :=
  Nat.add ec99905_8209_1_293 ec99905_8209_1_312

@[reducible] noncomputable def ec99905_8209_1_560 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_8209_1_488

@[reducible] noncomputable def ec99905_8209_1_561 :
    Nat :=
  Nat.add ec99905_8209_1_331 ec99905_8209_1_272

@[reducible] noncomputable def ec99905_8209_1_562 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611832414348226074400) ec99905_8209_1_511

@[reducible] noncomputable def ec99905_8209_1_564 :
    Nat :=
  Nat.add ec99905_8209_1_347 ec99905_8209_1_203

@[reducible] noncomputable def ec99905_8209_1_565 :
    Nat :=
  ec99905_8209_1_408 ec99905_8209_1_139

@[reducible] noncomputable def ec99905_8209_1_567 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_8209_1_482

@[reducible] noncomputable def ec99905_8209_1_568 :
    Nat :=
  ec99905_8209_1_410 ec99905_8209_1_133

@[reducible] noncomputable def ec99905_8209_1_569 :
    Nat :=
  ec99905_8209_1_372 ec99905_8209_1_204

@[reducible] noncomputable def ec99905_8209_1_570 :
    Nat :=
  ec99905_8209_1_343 ec99905_8209_1_277

@[reducible] noncomputable def ec99905_8209_1_571 :
    Nat → Nat :=
  Nat.add ec99905_8209_1_565

@[reducible] noncomputable def ec99905_8209_1_574 :
    Nat :=
  ec99905_8209_1_26 ec99905_8209_1_479

@[reducible] noncomputable def ec99905_8209_1_576 :
    Nat :=
  ec99905_8209_1_30 ec99905_8209_1_494

@[reducible] noncomputable def ec99905_8209_1_577 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611832414348226074400) ec99905_8209_1_562

@[reducible] noncomputable def ec99905_8209_1_578 :
    Nat :=
  ec99905_8209_1_372 ec99905_8209_1_281

@[reducible] noncomputable def ec99905_8209_1_579 :
    Nat :=
  ec99905_8209_1_375 ec99905_8209_1_284

@[reducible] noncomputable def ec99905_8209_1_580 :
    Nat :=
  ec99905_8209_1_408 ec99905_8209_1_188

@[reducible] noncomputable def ec99905_8209_1_582 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_551

@[reducible] noncomputable def ec99905_8209_1_583 :
    Nat :=
  Nat.add ec99905_8209_1_361 ec99905_8209_1_248

@[reducible] noncomputable def ec99905_8209_1_585 :
    Nat :=
  ec99905_8209_1_374 ec99905_8209_1_258

@[reducible] noncomputable def ec99905_8209_1_586 :
    Nat :=
  ec99905_8209_1_406 ec99905_8209_1_188

@[reducible] noncomputable def ec99905_8209_1_587 :
    Nat :=
  ec99905_8209_1_371 ec99905_8209_1_281

@[reducible] noncomputable def ec99905_8209_1_588 :
    Nat :=
  Nat.add ec99905_8209_1_305 ec99905_8209_1_317

@[reducible] noncomputable def ec99905_8209_1_590 :
    Nat :=
  Nat.add ec99905_8209_1_351 ec99905_8209_1_297

@[reducible] noncomputable def ec99905_8209_1_591 :
    Nat :=
  ec99905_8209_1_369 ec99905_8209_1_284

@[reducible] noncomputable def ec99905_8209_1_592 :
    Nat :=
  ec99905_8209_1_373 ec99905_8209_1_258

@[reducible] noncomputable def ec99905_8209_1_593 :
    Nat :=
  Nat.add ec99905_8209_1_323 ec99905_8209_1_309

@[reducible] noncomputable def ec99905_8209_1_594 :
    Nat :=
  ec99905_8209_1_410 ec99905_8209_1_201

@[reducible] noncomputable def ec99905_8209_1_596 :
    Nat :=
  ec99905_8209_1_32 ec99905_8209_1_550

@[reducible] noncomputable def ec99905_8209_1_597 :
    Nat :=
  ec99905_8209_1_26 ec99905_8209_1_553

@[reducible] noncomputable def ec99905_8209_1_599 :
    Nat :=
  ec99905_8209_1_408 ec99905_8209_1_259

@[reducible] noncomputable def ec99905_8209_1_600 :
    Nat :=
  Nat.add ec99905_8209_1_316 ec99905_8209_1_357

@[reducible] noncomputable def ec99905_8209_1_601 :
    Nat :=
  ec99905_8209_1_374 ec99905_8209_1_322

@[reducible] noncomputable def ec99905_8209_1_602 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_582

@[reducible] noncomputable def ec99905_8209_1_606 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611832414348226074400) ec99905_8209_1_577

@[reducible] noncomputable def ec99905_8209_1_607 :
    Nat :=
  ec99905_8209_1_409 ec99905_8209_1_285

@[reducible] noncomputable def ec99905_8209_1_608 :
    Nat :=
  ec99905_8209_1_373 ec99905_8209_1_322

@[reducible] noncomputable def ec99905_8209_1_609 :
    Nat :=
  ec99905_8209_1_406 ec99905_8209_1_259

@[reducible] noncomputable def ec99905_8209_1_610 :
    Nat :=
  Nat.add ec99905_8209_1_366 ec99905_8209_1_313

@[reducible] noncomputable def ec99905_8209_1_611 :
    Nat :=
  ec99905_8209_1_369 ec99905_8209_1_314

@[reducible] noncomputable def ec99905_8209_1_612 :
    Nat :=
  ec99905_8209_1_410 ec99905_8209_1_285

@[reducible] noncomputable def ec99905_8209_1_613 :
    Nat :=
  ec99905_8209_1_375 ec99905_8209_1_314

@[reducible] noncomputable def ec99905_8209_1_614 :
    Nat :=
  ec99905_8209_1_371 ec99905_8209_1_310

@[reducible] noncomputable def ec99905_8209_1_615 :
    Nat :=
  ec99905_8209_1_372 ec99905_8209_1_310

@[reducible] noncomputable def ec99905_8209_1_618 :
    Nat :=
  ec99905_8209_1_32 ec99905_8209_1_588

@[reducible] noncomputable def ec99905_8209_1_621 :
    Nat :=
  ec99905_8209_1_13 ec99905_8209_1_583

@[reducible] noncomputable def ec99905_8209_1_627 :
    Nat :=
  ec99905_8209_1_410 ec99905_8209_1_329

@[reducible] noncomputable def ec99905_8209_1_628 :
    Nat :=
  ec99905_8209_1_406 ec99905_8209_1_307

@[reducible] noncomputable def ec99905_8209_1_629 :
    Nat :=
  ec99905_8209_1_409 ec99905_8209_1_329

@[reducible] noncomputable def ec99905_8209_1_630 :
    Nat :=
  Nat.mul (nat_lit 65536) ec99905_8209_1_609

@[reducible] noncomputable def ec99905_8209_1_631 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_602

@[reducible] noncomputable def ec99905_8209_1_633 :
    Nat :=
  Nat.add ec99905_8209_1_396 ec99905_8209_1_324

@[reducible] noncomputable def ec99905_8209_1_634 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611832414348226074400) ec99905_8209_1_606

@[reducible] noncomputable def ec99905_8209_1_636 :
    Nat :=
  Nat.add ec99905_8209_1_311 ec99905_8209_1_382

@[reducible] noncomputable def ec99905_8209_1_638 :
    Nat :=
  ec99905_8209_1_408 ec99905_8209_1_307

@[reducible] noncomputable def ec99905_8209_1_640 :
    Real :=
  ec99905_8209_1_216 ec99905_8209_1_505

@[reducible] noncomputable def ec99905_8209_1_641 :
    Nat :=
  Nat.add ec99905_8209_1_299 ec99905_8209_1_433

@[reducible] noncomputable def ec99905_8209_1_642 :
    Nat :=
  ec99905_8209_1_408 ec99905_8209_1_354

@[reducible] noncomputable def ec99905_8209_1_643 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611832414348226074400) ec99905_8209_1_634

@[reducible] noncomputable def ec99905_8209_1_644 :
    Nat :=
  ec99905_8209_1_410 ec99905_8209_1_348

@[reducible] noncomputable def ec99905_8209_1_645 :
    Nat :=
  ec99905_8209_1_409 ec99905_8209_1_348

@[reducible] noncomputable def ec99905_8209_1_646 :
    Nat :=
  ec99905_8209_1_406 ec99905_8209_1_354

@[reducible] noncomputable def ec99905_8209_1_647 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_631

@[reducible] noncomputable def ec99905_8209_1_648 :
    Nat :=
  ec99905_8209_1_44 ec99905_8209_1_633

@[reducible] noncomputable def ec99905_8209_1_649 :
    Nat :=
  ec99905_8209_1_13 ec99905_8209_1_636

@[reducible] noncomputable def ec99905_8209_1_652 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_647

@[reducible] noncomputable def ec99905_8209_1_654 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611832414348226074400) ec99905_8209_1_643

@[reducible] noncomputable def ec99905_8209_1_655 :
    Nat :=
  Nat.add ec99905_8209_1_181 ec99905_8209_1_561

@[reducible] noncomputable def ec99905_8209_1_656 :
    Nat :=
  Nat.add ec99905_8209_1_536 ec99905_8209_1_230

@[reducible] noncomputable def ec99905_8209_1_657 :
    Nat :=
  Nat.mul (nat_lit 12) ec99905_8209_1_644

@[reducible] noncomputable def ec99905_8209_1_658 :
    Nat :=
  Nat.mul (nat_lit 2) ec99905_8209_1_646

@[reducible] noncomputable def ec99905_8209_1_660 :
    Nat :=
  Nat.add ec99905_8209_1_456 ec99905_8209_1_328

@[reducible] noncomputable def ec99905_8209_1_661 :
    Nat :=
  Nat.add ec99905_8209_1_417 ec99905_8209_1_364

@[reducible] noncomputable def ec99905_8209_1_665 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611832414348226074400) ec99905_8209_1_654

@[reducible] noncomputable def ec99905_8209_1_666 :
    Nat :=
  Nat.add ec99905_8209_1_383 ec99905_8209_1_426

@[reducible] noncomputable def ec99905_8209_1_667 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_652

@[reducible] noncomputable def ec99905_8209_1_668 :
    Nat :=
  Nat.add ec99905_8209_1_349 ec99905_8209_1_473

@[reducible] noncomputable def ec99905_8209_1_669 :
    Nat :=
  Nat.add ec99905_8209_1_423 ec99905_8209_1_400

@[reducible] noncomputable def ec99905_8209_1_671 :
    Nat → Nat :=
  Nat.add ec99905_8209_1_669

@[reducible] noncomputable def ec99905_8209_1_674 :
    Nat :=
  ec99905_8209_1_44 ec99905_8209_1_661

@[reducible] noncomputable def ec99905_8209_1_676 :
    Nat :=
  Nat.add ec99905_8209_1_356 ec99905_8209_1_517

@[reducible] noncomputable def ec99905_8209_1_677 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611832414348226074400) ec99905_8209_1_665

@[reducible] noncomputable def ec99905_8209_1_679 :
    Nat :=
  Nat.add ec99905_8209_1_326 ec99905_8209_1_541

@[reducible] noncomputable def ec99905_8209_1_680 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_667

@[reducible] noncomputable def ec99905_8209_1_684 :
    Nat :=
  Nat.add ec99905_8209_1_558 ec99905_8209_1_344

@[reducible] noncomputable def ec99905_8209_1_685 :
    Nat :=
  ec99905_8209_1_35 ec99905_8209_1_668

@[reducible] noncomputable def ec99905_8209_1_690 :
    Nat :=
  Nat.add ec99905_8209_1_387 ec99905_8209_1_501

@[reducible] noncomputable def ec99905_8209_1_692 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611832414348226074400) ec99905_8209_1_677

@[reducible] noncomputable def ec99905_8209_1_695 :
    Nat :=
  Nat.add ec99905_8209_1_388 ec99905_8209_1_500

@[reducible] noncomputable def ec99905_8209_1_698 :
    Nat :=
  Nat.add ec99905_8209_1_381 ec99905_8209_1_485

@[reducible] noncomputable def ec99905_8209_1_700 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_680

@[reducible] noncomputable def ec99905_8209_1_713 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_700

@[reducible] noncomputable def ec99905_8209_1_714 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611832414348226074400) ec99905_8209_1_692

@[reducible] noncomputable def ec99905_8209_1_717 :
    Nat :=
  Nat.add ec99905_8209_1_486 ec99905_8209_1_419

@[reducible] noncomputable def ec99905_8209_1_718 :
    Nat :=
  Nat.add ec99905_8209_1_393 ec99905_8209_1_540

@[reducible] noncomputable def ec99905_8209_1_719 :
    Nat :=
  Nat.add ec99905_8209_1_397 ec99905_8209_1_548

@[reducible] noncomputable def ec99905_8209_1_724 :
    Nat :=
  ec99905_8209_1_9 ec99905_8209_1_698

@[reducible] noncomputable def ec99905_8209_1_725 :
    Nat :=
  ec99905_8209_1_39 ec99905_8209_1_690

@[reducible] noncomputable def ec99905_8209_1_730 :
    Nat :=
  Nat.add ec99905_8209_1_545 ec99905_8209_1_436

@[reducible] noncomputable def ec99905_8209_1_732 :
    Nat :=
  Nat.add ec99905_8209_1_502 ec99905_8209_1_448

@[reducible] noncomputable def ec99905_8209_1_733 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_713

@[reducible] noncomputable def ec99905_8209_1_734 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611832414348226074400) ec99905_8209_1_714

@[reducible] noncomputable def ec99905_8209_1_735 :
    Nat :=
  Nat.add ec99905_8209_1_475 ec99905_8209_1_514

@[reducible] noncomputable def ec99905_8209_1_738 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611832414348226074400) ec99905_8209_1_734

@[reducible] noncomputable def ec99905_8209_1_739 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_733

@[reducible] noncomputable def ec99905_8209_1_740 :
    Nat :=
  Nat.add ec99905_8209_1_491 ec99905_8209_1_500

@[reducible] noncomputable def ec99905_8209_1_741 :
    Nat :=
  Nat.add ec99905_8209_1_567 ec99905_8209_1_452

@[reducible] noncomputable def ec99905_8209_1_742 :
    Nat :=
  Nat.add ec99905_8209_1_415 ec99905_8209_1_579

@[reducible] noncomputable def ec99905_8209_1_743 :
    Nat :=
  ec99905_8209_1_571 ec99905_8209_1_463

@[reducible] noncomputable def ec99905_8209_1_744 :
    Nat :=
  Nat.add ec99905_8209_1_535 ec99905_8209_1_454

@[reducible] noncomputable def ec99905_8209_1_745 :
    Nat :=
  Nat.add ec99905_8209_1_395 ec99905_8209_1_600

@[reducible] noncomputable def ec99905_8209_1_746 :
    Nat :=
  Nat.add ec99905_8209_1_560 ec99905_8209_1_470

@[reducible] noncomputable def ec99905_8209_1_747 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_738

@[reducible] noncomputable def ec99905_8209_1_749 :
    Nat :=
  ec99905_8209_1_28 ec99905_8209_1_732

@[reducible] noncomputable def ec99905_8209_1_751 :
    Nat :=
  ec99905_8209_1_39 ec99905_8209_1_735

@[reducible] noncomputable def ec99905_8209_1_752 :
    Nat :=
  ec99905_8209_1_8 ec99905_8209_1_730

@[reducible] noncomputable def ec99905_8209_1_753 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_738

@[reducible] noncomputable def ec99905_8209_1_758 :
    Nat :=
  ec99905_8209_1_341 ec99905_8209_1_656

@[reducible] noncomputable def ec99905_8209_1_759 :
    Nat :=
  ec99905_8209_1_747 (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_760 :
    Nat :=
  ec99905_8209_1_571 ec99905_8209_1_496

@[reducible] noncomputable def ec99905_8209_1_761 :
    Nat :=
  Nat.add ec99905_8209_1_509 ec99905_8209_1_557

@[reducible] noncomputable def ec99905_8209_1_763 :
    Nat :=
  Nat.add ec99905_8209_1_507 ec99905_8209_1_539

@[reducible] noncomputable def ec99905_8209_1_764 :
    Nat :=
  ec99905_8209_1_753 (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_767 :
    Nat :=
  Nat.add ec99905_8209_1_621 ec99905_8209_1_407

@[reducible] noncomputable def ec99905_8209_1_769 :
    Nat :=
  Nat.add ec99905_8209_1_592 ec99905_8209_1_474

@[reducible] noncomputable def ec99905_8209_1_770 :
    Nat :=
  Nat.add ec99905_8209_1_578 ec99905_8209_1_466

@[reducible] noncomputable def ec99905_8209_1_771 :
    Nat :=
  ec99905_8209_1_341 ec99905_8209_1_660

@[reducible] noncomputable def ec99905_8209_1_772 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_739

@[reducible] noncomputable def ec99905_8209_1_774 :
    Nat :=
  ec99905_8209_1_30 ec99905_8209_1_741

@[reducible] noncomputable def ec99905_8209_1_775 :
    Nat :=
  ec99905_8209_1_30 ec99905_8209_1_746

@[reducible] noncomputable def ec99905_8209_1_777 :
    Nat :=
  ec99905_8209_1_8 ec99905_8209_1_742

@[reducible] noncomputable def ec99905_8209_1_779 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_8209_1_764

@[reducible] noncomputable def ec99905_8209_1_781 :
    Nat :=
  Nat.mul (nat_lit 70) ec99905_8209_1_764

@[reducible] noncomputable def ec99905_8209_1_782 :
    Nat :=
  Nat.add ec99905_8209_1_611 ec99905_8209_1_460

@[reducible] noncomputable def ec99905_8209_1_783 :
    Nat :=
  Nat.add ec99905_8209_1_547 ec99905_8209_1_570

@[reducible] noncomputable def ec99905_8209_1_785 :
    Nat :=
  Nat.add ec99905_8209_1_649 ec99905_8209_1_370

@[reducible] noncomputable def ec99905_8209_1_786 :
    Nat :=
  Nat.add ec99905_8209_1_586 ec99905_8209_1_498

@[reducible] noncomputable def ec99905_8209_1_787 :
    Nat :=
  Nat.add ec99905_8209_1_503 ec99905_8209_1_594

@[reducible] noncomputable def ec99905_8209_1_788 :
    Nat :=
  ec99905_8209_1_753 ec99905_8209_1_43

@[reducible] noncomputable def ec99905_8209_1_789 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_772

@[reducible] noncomputable def ec99905_8209_1_790 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec99905_8209_1_759

@[reducible] noncomputable def ec99905_8209_1_791 :
    Nat :=
  ec99905_8209_1_747 ec99905_8209_1_43

@[reducible] noncomputable def ec99905_8209_1_792 :
    Nat :=
  Nat.add ec99905_8209_1_607 ec99905_8209_1_457

@[reducible] noncomputable def ec99905_8209_1_793 :
    Nat :=
  Nat.add ec99905_8209_1_465 ec99905_8209_1_601

@[reducible] noncomputable def ec99905_8209_1_794 :
    Nat :=
  Nat.add ec99905_8209_1_445 ec99905_8209_1_614

@[reducible] noncomputable def ec99905_8209_1_797 :
    Nat :=
  ec99905_8209_1_24 ec99905_8209_1_770

@[reducible] noncomputable def ec99905_8209_1_800 :
    Nat :=
  ec99905_8209_1_39 ec99905_8209_1_761

@[reducible] noncomputable def ec99905_8209_1_802 :
    Nat :=
  ec99905_8209_1_25 ec99905_8209_1_769

@[reducible] noncomputable def ec99905_8209_1_804 :
    Nat :=
  ec99905_8209_1_9 ec99905_8209_1_763

@[reducible] noncomputable def ec99905_8209_1_805 :
    Nat :=
  ec99905_8209_1_747 ec99905_8209_1_53

@[reducible] noncomputable def ec99905_8209_1_806 :
    Nat :=
  ec99905_8209_1_753 ec99905_8209_1_53

@[reducible] noncomputable def ec99905_8209_1_807 :
    Nat :=
  Nat.add ec99905_8209_1_404 ec99905_8209_1_648

@[reducible] noncomputable def ec99905_8209_1_808 :
    Nat :=
  Nat.add ec99905_8209_1_591 ec99905_8209_1_544

@[reducible] noncomputable def ec99905_8209_1_809 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_789

@[reducible] noncomputable def ec99905_8209_1_810 :
    Nat :=
  Nat.add ec99905_8209_1_471 ec99905_8209_1_627

@[reducible] noncomputable def ec99905_8209_1_812 :
    Nat :=
  ec99905_8209_1_9 ec99905_8209_1_787

@[reducible] noncomputable def ec99905_8209_1_813 :
    Nat :=
  ec99905_8209_1_39 ec99905_8209_1_782

@[reducible] noncomputable def ec99905_8209_1_814 :
    Nat :=
  ec99905_8209_1_25 ec99905_8209_1_793

@[reducible] noncomputable def ec99905_8209_1_815 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 5902958103587056516979)) ec99905_8209_1_779

@[reducible] noncomputable def ec99905_8209_1_816 :
    Nat :=
  ec99905_8209_1_24 ec99905_8209_1_794

@[reducible] noncomputable def ec99905_8209_1_817 :
    Nat :=
  ec99905_8209_1_23 ec99905_8209_1_792

@[reducible] noncomputable def ec99905_8209_1_818 :
    Nat :=
  ec99905_8209_1_747 ec99905_8209_1_121

@[reducible] noncomputable def ec99905_8209_1_819 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_809

@[reducible] noncomputable def ec99905_8209_1_820 :
    Nat :=
  ec99905_8209_1_753 ec99905_8209_1_121

@[reducible] noncomputable def ec99905_8209_1_821 :
    Nat :=
  Nat.add ec99905_8209_1_805 (nat_lit 0)

@[reducible] noncomputable def ec99905_8209_1_823 :
    Nat :=
  Nat.add ec99905_8209_1_467 ec99905_8209_1_642

@[reducible] noncomputable def ec99905_8209_1_825 :
    Nat :=
  ec99905_8209_1_8 ec99905_8209_1_808

@[reducible] noncomputable def ec99905_8209_1_829 :
    Nat :=
  ec99905_8209_1_23 ec99905_8209_1_810

@[reducible] noncomputable def ec99905_8209_1_831 :
    Nat :=
  ec99905_8209_1_753 ec99905_8209_1_229

@[reducible] noncomputable def ec99905_8209_1_832 :
    Nat :=
  Nat.add ec99905_8209_1_615 ec99905_8209_1_587

@[reducible] noncomputable def ec99905_8209_1_833 :
    Nat :=
  Nat.add ec99905_8209_1_645 ec99905_8209_1_497

@[reducible] noncomputable def ec99905_8209_1_834 :
    Nat :=
  ec99905_8209_1_747 ec99905_8209_1_229

@[reducible] noncomputable def ec99905_8209_1_836 :
    Nat :=
  Nat.mul (nat_lit 2) ec99905_8209_1_820

@[reducible] noncomputable def ec99905_8209_1_837 :
    Nat :=
  Nat.mul (nat_lit 1) ec99905_8209_1_820

@[reducible] noncomputable def ec99905_8209_1_838 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_8209_1_818

@[reducible] noncomputable def ec99905_8209_1_839 :
    Nat :=
  Nat.add ec99905_8209_1_608 ec99905_8209_1_585

@[reducible] noncomputable def ec99905_8209_1_840 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348170606534222684459880447200) ec99905_8209_1_819

@[reducible] noncomputable def ec99905_8209_1_842 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_840

@[reducible] noncomputable def ec99905_8209_1_843 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_840

@[reducible] noncomputable def ec99905_8209_1_844 :
    Nat :=
  ec99905_8209_1_21 ec99905_8209_1_821

@[reducible] noncomputable def ec99905_8209_1_845 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 131071)) ec99905_8209_1_823

@[reducible] noncomputable def ec99905_8209_1_846 :
    Nat :=
  ec99905_8209_1_747 ec99905_8209_1_253

@[reducible] noncomputable def ec99905_8209_1_847 :
    Nat :=
  ec99905_8209_1_843 (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_848 :
    Nat :=
  ec99905_8209_1_753 ec99905_8209_1_253

@[reducible] noncomputable def ec99905_8209_1_849 :
    Nat :=
  Nat.add ec99905_8209_1_440 ec99905_8209_1_674

@[reducible] noncomputable def ec99905_8209_1_852 :
    Nat :=
  ec99905_8209_1_842 (nat_lit 1)

@[reducible] noncomputable def ec99905_8209_1_853 :
    Nat :=
  ec99905_8209_1_24 ec99905_8209_1_833

@[reducible] noncomputable def ec99905_8209_1_854 :
    Nat :=
  ec99905_8209_1_25 ec99905_8209_1_839

@[reducible] noncomputable def ec99905_8209_1_855 :
    Nat :=
  ec99905_8209_1_24 ec99905_8209_1_832

@[reducible] noncomputable def ec99905_8209_1_856 :
    Nat :=
  ec99905_8209_1_842 ec99905_8209_1_42

@[reducible] noncomputable def ec99905_8209_1_857 :
    Nat :=
  Nat.add ec99905_8209_1_533 ec99905_8209_1_657

@[reducible] noncomputable def ec99905_8209_1_858 :
    Nat :=
  ec99905_8209_1_747 ec99905_8209_1_339

@[reducible] noncomputable def ec99905_8209_1_859 :
    Nat :=
  ec99905_8209_1_843 ec99905_8209_1_42

@[reducible] noncomputable def ec99905_8209_1_860 :
    Nat :=
  Nat.add ec99905_8209_1_628 ec99905_8209_1_599

@[reducible] noncomputable def ec99905_8209_1_862 :
    Nat :=
  ec99905_8209_1_753 ec99905_8209_1_339

@[reducible] noncomputable def ec99905_8209_1_863 :
    Nat :=
  Nat.add ec99905_8209_1_629 ec99905_8209_1_612

@[reducible] noncomputable def ec99905_8209_1_865 :
    Nat :=
  ec99905_8209_1_843 ec99905_8209_1_61

@[reducible] noncomputable def ec99905_8209_1_866 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec99905_8209_1_859

@[reducible] noncomputable def ec99905_8209_1_867 :
    Nat :=
  ec99905_8209_1_842 ec99905_8209_1_61

@[reducible] noncomputable def ec99905_8209_1_868 :
    Nat :=
  Nat.mul (nat_lit 70) ec99905_8209_1_856

@[reducible] noncomputable def ec99905_8209_1_869 :
    Nat :=
  ec99905_8209_1_753 ec99905_8209_1_355

@[reducible] noncomputable def ec99905_8209_1_870 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec99905_8209_1_856

@[reducible] noncomputable def ec99905_8209_1_871 :
    Nat :=
  ec99905_8209_1_747 ec99905_8209_1_355

@[reducible] noncomputable def ec99905_8209_1_872 :
    Nat :=
  Nat.add ec99905_8209_1_549 ec99905_8209_1_666

@[reducible] noncomputable def ec99905_8209_1_873 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_8209_1_856

@[reducible] noncomputable def ec99905_8209_1_874 :
    Nat :=
  ec99905_8209_1_23 ec99905_8209_1_863

@[reducible] noncomputable def ec99905_8209_1_875 :
    Nat :=
  ec99905_8209_1_26 ec99905_8209_1_860

@[reducible] noncomputable def ec99905_8209_1_876 :
    Nat :=
  ec99905_8209_1_9 ec99905_8209_1_857

@[reducible] noncomputable def ec99905_8209_1_884 :
    Nat :=
  ec99905_8209_1_747 ec99905_8209_1_399

@[reducible] noncomputable def ec99905_8209_1_888 :
    Nat :=
  ec99905_8209_1_753 ec99905_8209_1_399

@[reducible] noncomputable def ec99905_8209_1_890 :
    Nat :=
  ec99905_8209_1_842 ec99905_8209_1_109

@[reducible] noncomputable def ec99905_8209_1_891 :
    Nat :=
  ec99905_8209_1_843 ec99905_8209_1_109

@[reducible] noncomputable def ec99905_8209_1_896 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 87042651633555671092862177279)) ec99905_8209_1_873

@[reducible] noncomputable def ec99905_8209_1_897 :
    Nat :=
  Nat.add ec99905_8209_1_477 ec99905_8209_1_717

@[reducible] noncomputable def ec99905_8209_1_899 :
    Nat :=
  Nat.mul (nat_lit 595) ec99905_8209_1_890

@[reducible] noncomputable def ec99905_8209_1_900 :
    Nat :=
  ec99905_8209_1_747 ec99905_8209_1_437

@[reducible] noncomputable def ec99905_8209_1_901 :
    Nat :=
  Nat.mul (nat_lit 406) ec99905_8209_1_890

@[reducible] noncomputable def ec99905_8209_1_902 :
    Nat :=
  ec99905_8209_1_843 ec99905_8209_1_220

@[reducible] noncomputable def ec99905_8209_1_904 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_8209_1_891

@[reducible] noncomputable def ec99905_8209_1_905 :
    Nat :=
  Nat.mul (nat_lit 1) ec99905_8209_1_890

@[reducible] noncomputable def ec99905_8209_1_906 :
    Nat :=
  ec99905_8209_1_842 ec99905_8209_1_220

@[reducible] noncomputable def ec99905_8209_1_907 :
    Nat :=
  Nat.add ec99905_8209_1_658 ec99905_8209_1_638

@[reducible] noncomputable def ec99905_8209_1_908 :
    Nat :=
  ec99905_8209_1_753 ec99905_8209_1_437

@[reducible] noncomputable def ec99905_8209_1_911 :
    Nat :=
  Nat.add ec99905_8209_1_538 ec99905_8209_1_718

@[reducible] noncomputable def ec99905_8209_1_912 :
    Nat :=
  ec99905_8209_1_753 ec99905_8209_1_472

@[reducible] noncomputable def ec99905_8209_1_913 :
    Nat :=
  ec99905_8209_1_843 ec99905_8209_1_257

@[reducible] noncomputable def ec99905_8209_1_914 :
    Nat :=
  Nat.mul (nat_lit 2) ec99905_8209_1_908

@[reducible] noncomputable def ec99905_8209_1_915 :
    Nat :=
  ec99905_8209_1_747 ec99905_8209_1_472

@[reducible] noncomputable def ec99905_8209_1_916 :
    Nat :=
  Nat.add ec99905_8209_1_569 ec99905_8209_1_719

@[reducible] noncomputable def ec99905_8209_1_917 :
    Nat :=
  ec99905_8209_1_842 ec99905_8209_1_257

@[reducible] noncomputable def ec99905_8209_1_919 :
    Nat :=
  ec99905_8209_1_26 ec99905_8209_1_907

@[reducible] noncomputable def ec99905_8209_1_922 :
    Nat :=
  ec99905_8209_1_843 ec99905_8209_1_320

@[reducible] noncomputable def ec99905_8209_1_924 :
    Nat :=
  ec99905_8209_1_842 ec99905_8209_1_320

@[reducible] noncomputable def ec99905_8209_1_925 :
    Nat :=
  Nat.add ec99905_8209_1_462 ec99905_8209_1_760

@[reducible] noncomputable def ec99905_8209_1_926 :
    Nat :=
  ec99905_8209_1_753 ec99905_8209_1_511

@[reducible] noncomputable def ec99905_8209_1_927 :
    Nat :=
  ec99905_8209_1_747 ec99905_8209_1_511

@[reducible] noncomputable def ec99905_8209_1_928 :
    Nat :=
  Nat.mul (nat_lit 256) ec99905_8209_1_913

@[reducible] noncomputable def ec99905_8209_1_929 :
    Nat :=
  ec99905_8209_1_9 ec99905_8209_1_911

@[reducible] noncomputable def ec99905_8209_1_933 :
    Nat :=
  ec99905_8209_1_39 ec99905_8209_1_916

@[reducible] noncomputable def ec99905_8209_1_935 :
    Nat :=
  ec99905_8209_1_753 ec99905_8209_1_562

@[reducible] noncomputable def ec99905_8209_1_936 :
    Nat :=
  ec99905_8209_1_747 ec99905_8209_1_562

@[reducible] noncomputable def ec99905_8209_1_937 :
    Nat :=
  ec99905_8209_1_842 ec99905_8209_1_358

@[reducible] noncomputable def ec99905_8209_1_938 :
    Nat :=
  ec99905_8209_1_843 ec99905_8209_1_358

@[reducible] noncomputable def ec99905_8209_1_939 :
    Nat :=
  ec99905_8209_1_28 ec99905_8209_1_925

@[reducible] noncomputable def ec99905_8209_1_940 :
    Nat :=
  ec99905_8209_1_753 ec99905_8209_1_577

@[reducible] noncomputable def ec99905_8209_1_941 :
    Nat :=
  ec99905_8209_1_843 ec99905_8209_1_384

@[reducible] noncomputable def ec99905_8209_1_942 :
    Nat :=
  ec99905_8209_1_747 ec99905_8209_1_577

@[reducible] noncomputable def ec99905_8209_1_943 :
    Nat :=
  ec99905_8209_1_842 ec99905_8209_1_384

@[reducible] noncomputable def ec99905_8209_1_944 :
    Nat :=
  ec99905_8209_1_842 ec99905_8209_1_420

@[reducible] noncomputable def ec99905_8209_1_945 :
    Nat :=
  Nat.add ec99905_8209_1_797 ec99905_8209_1_526

@[reducible] noncomputable def ec99905_8209_1_946 :
    Nat :=
  ec99905_8209_1_843 ec99905_8209_1_420

@[reducible] noncomputable def ec99905_8209_1_947 :
    Nat :=
  Nat.add ec99905_8209_1_802 ec99905_8209_1_524

@[reducible] noncomputable def ec99905_8209_1_948 :
    Nat :=
  ec99905_8209_1_753 ec99905_8209_1_606

@[reducible] noncomputable def ec99905_8209_1_949 :
    Nat :=
  ec99905_8209_1_747 ec99905_8209_1_606

@[reducible] noncomputable def ec99905_8209_1_950 :
    Nat :=
  Nat.mul (nat_lit 2) ec99905_8209_1_940

@[reducible] noncomputable def ec99905_8209_1_951 :
    Nat :=
  Nat.add ec99905_8209_1_610 ec99905_8209_1_745

@[reducible] noncomputable def ec99905_8209_1_953 :
    Nat :=
  Nat.add ec99905_8209_1_817 ec99905_8209_1_519

@[reducible] noncomputable def ec99905_8209_1_954 :
    Nat :=
  ec99905_8209_1_843 ec99905_8209_1_449

@[reducible] noncomputable def ec99905_8209_1_955 :
    Nat :=
  ec99905_8209_1_747 ec99905_8209_1_634

@[reducible] noncomputable def ec99905_8209_1_956 :
    Nat :=
  Nat.add ec99905_8209_1_630 ec99905_8209_1_743

@[reducible] noncomputable def ec99905_8209_1_957 :
    Nat :=
  ec99905_8209_1_842 ec99905_8209_1_449

@[reducible] noncomputable def ec99905_8209_1_958 :
    Nat :=
  ec99905_8209_1_753 ec99905_8209_1_634

@[reducible] noncomputable def ec99905_8209_1_964 :
    Nat :=
  ec99905_8209_1_747 ec99905_8209_1_643

@[reducible] noncomputable def ec99905_8209_1_968 :
    Nat :=
  ec99905_8209_1_753 ec99905_8209_1_643

@[reducible] noncomputable def ec99905_8209_1_969 :
    Nat :=
  ec99905_8209_1_843 ec99905_8209_1_499

@[reducible] noncomputable def ec99905_8209_1_970 :
    Nat :=
  ec99905_8209_1_842 ec99905_8209_1_499

@[reducible] noncomputable def ec99905_8209_1_971 :
    Nat → Nat :=
  Nat.add ec99905_8209_1_970

@[reducible] noncomputable def ec99905_8209_1_972 :
    Nat :=
  ec99905_8209_1_753 ec99905_8209_1_654

@[reducible] noncomputable def ec99905_8209_1_973 :
    Nat :=
  ec99905_8209_1_842 ec99905_8209_1_551

@[reducible] noncomputable def ec99905_8209_1_974 :
    Nat :=
  Nat.mul (nat_lit 8) ec99905_8209_1_969

@[reducible] noncomputable def ec99905_8209_1_975 :
    Nat :=
  ec99905_8209_1_843 ec99905_8209_1_551

@[reducible] noncomputable def ec99905_8209_1_976 :
    Nat :=
  Nat.mul (nat_lit 8) ec99905_8209_1_964

@[reducible] noncomputable def ec99905_8209_1_977 :
    Nat :=
  ec99905_8209_1_747 ec99905_8209_1_654

@[reducible] noncomputable def ec99905_8209_1_979 :
    Nat :=
  ec99905_8209_1_450 ec99905_8209_1_872

@[reducible] noncomputable def ec99905_8209_1_981 :
    Nat :=
  ec99905_8209_1_747 ec99905_8209_1_665

@[reducible] noncomputable def ec99905_8209_1_982 :
    Nat :=
  ec99905_8209_1_753 ec99905_8209_1_665

@[reducible] noncomputable def ec99905_8209_1_983 :
    Nat :=
  ec99905_8209_1_843 ec99905_8209_1_582

@[reducible] noncomputable def ec99905_8209_1_984 :
    Nat :=
  Nat.mul (nat_lit 256) ec99905_8209_1_975

@[reducible] noncomputable def ec99905_8209_1_985 :
    Nat :=
  ec99905_8209_1_842 ec99905_8209_1_582

@[reducible] noncomputable def ec99905_8209_1_986 :
    Nat :=
  ec99905_8209_1_671 ec99905_8209_1_740

@[reducible] noncomputable def ec99905_8209_1_997 :
    Nat :=
  ec99905_8209_1_747 ec99905_8209_1_677

@[reducible] noncomputable def ec99905_8209_1_998 :
    Nat :=
  ec99905_8209_1_843 ec99905_8209_1_602

@[reducible] noncomputable def ec99905_8209_1_1000 :
    Nat :=
  ec99905_8209_1_842 ec99905_8209_1_602

@[reducible] noncomputable def ec99905_8209_1_1002 :
    Nat :=
  ec99905_8209_1_753 ec99905_8209_1_677

@[reducible] noncomputable def ec99905_8209_1_1004 :
    Nat :=
  Nat.mul (nat_lit 65536) ec99905_8209_1_983

@[reducible] noncomputable def ec99905_8209_1_1006 :
    Nat :=
  ec99905_8209_1_747 ec99905_8209_1_692

@[reducible] noncomputable def ec99905_8209_1_1007 :
    Nat :=
  ec99905_8209_1_842 ec99905_8209_1_631

@[reducible] noncomputable def ec99905_8209_1_1008 :
    Nat :=
  ec99905_8209_1_753 ec99905_8209_1_692

@[reducible] noncomputable def ec99905_8209_1_1009 :
    Nat :=
  ec99905_8209_1_843 ec99905_8209_1_631

@[reducible] noncomputable def ec99905_8209_1_1017 :
    Nat :=
  ec99905_8209_1_753 ec99905_8209_1_714

@[reducible] noncomputable def ec99905_8209_1_1019 :
    Nat :=
  ec99905_8209_1_747 ec99905_8209_1_714

@[reducible] noncomputable def ec99905_8209_1_1020 :
    Nat :=
  ec99905_8209_1_843 ec99905_8209_1_647

@[reducible] noncomputable def ec99905_8209_1_1021 :
    Nat :=
  ec99905_8209_1_842 ec99905_8209_1_647

@[reducible] noncomputable def ec99905_8209_1_1022 :
    Nat :=
  Nat.mul (nat_lit 16) ec99905_8209_1_1006

@[reducible] noncomputable def ec99905_8209_1_1024 :
    Nat :=
  Nat.mul (nat_lit 2) ec99905_8209_1_1008

@[reducible] noncomputable def ec99905_8209_1_1030 :
    Nat :=
  ec99905_8209_1_747 ec99905_8209_1_734

@[reducible] noncomputable def ec99905_8209_1_1032 :
    Nat :=
  ec99905_8209_1_842 ec99905_8209_1_652

@[reducible] noncomputable def ec99905_8209_1_1034 :
    Nat :=
  ec99905_8209_1_753 ec99905_8209_1_734

@[reducible] noncomputable def ec99905_8209_1_1035 :
    Nat :=
  ec99905_8209_1_843 ec99905_8209_1_652

@[reducible] noncomputable def ec99905_8209_1_1040 :
    Nat :=
  Nat.mul (nat_lit 2) ec99905_8209_1_1032

@[reducible] noncomputable def ec99905_8209_1_1041 :
    Nat :=
  ec99905_8209_1_842 ec99905_8209_1_667

@[reducible] noncomputable def ec99905_8209_1_1042 :
    Nat :=
  Nat.mul (nat_lit 16) ec99905_8209_1_1035

@[reducible] noncomputable def ec99905_8209_1_1043 :
    Nat :=
  ec99905_8209_1_843 ec99905_8209_1_667

@[reducible] noncomputable def ec99905_8209_1_1045 :
    Nat :=
  ec99905_8209_1_843 ec99905_8209_1_680

@[reducible] noncomputable def ec99905_8209_1_1051 :
    Nat :=
  Nat.mul (nat_lit 12) ec99905_8209_1_1043

@[reducible] noncomputable def ec99905_8209_1_1054 :
    Nat :=
  ec99905_8209_1_842 ec99905_8209_1_680

@[reducible] noncomputable def ec99905_8209_1_1070 :
    Nat :=
  Nat.add ec99905_8209_1_740 ec99905_8209_1_783

@[reducible] noncomputable def ec99905_8209_1_1071 :
    Nat :=
  ec99905_8209_1_843 ec99905_8209_1_700

@[reducible] noncomputable def ec99905_8209_1_1072 :
    Nat :=
  ec99905_8209_1_842 ec99905_8209_1_700

@[reducible] noncomputable def ec99905_8209_1_1073 :
    Nat :=
  Nat.add ec99905_8209_1_749 ec99905_8209_1_786

@[reducible] noncomputable def ec99905_8209_1_1074 :
    Nat :=
  ec99905_8209_1_843 ec99905_8209_1_713

@[reducible] noncomputable def ec99905_8209_1_1075 :
    Nat :=
  ec99905_8209_1_842 ec99905_8209_1_713

@[reducible] noncomputable def ec99905_8209_1_1079 :
    Nat :=
  Nat.add ec99905_8209_1_813 ec99905_8209_1_751

@[reducible] noncomputable def ec99905_8209_1_1082 :
    Nat :=
  ec99905_8209_1_843 ec99905_8209_1_733

@[reducible] noncomputable def ec99905_8209_1_1088 :
    Nat :=
  ec99905_8209_1_842 ec99905_8209_1_733

@[reducible] noncomputable def ec99905_8209_1_1091 :
    Nat :=
  Nat.add ec99905_8209_1_956 ec99905_8209_1_518

@[reducible] noncomputable def ec99905_8209_1_1092 :
    Nat :=
  Nat.add ec99905_8209_1_872 ec99905_8209_1_695

@[reducible] noncomputable def ec99905_8209_1_1093 :
    Nat :=
  Nat.mul (nat_lit 3) ec99905_8209_1_1082

@[reducible] noncomputable def ec99905_8209_1_1094 :
    Nat :=
  ec99905_8209_1_842 ec99905_8209_1_739

@[reducible] noncomputable def ec99905_8209_1_1095 :
    Nat :=
  ec99905_8209_1_843 ec99905_8209_1_739

@[reducible] noncomputable def ec99905_8209_1_1097 :
    Nat :=
  Nat.add ec99905_8209_1_825 ec99905_8209_1_777

@[reducible] noncomputable def ec99905_8209_1_1098 :
    Nat :=
  ec99905_8209_1_842 ec99905_8209_1_772

@[reducible] noncomputable def ec99905_8209_1_1099 :
    Nat :=
  Nat.add ec99905_8209_1_816 ec99905_8209_1_800

@[reducible] noncomputable def ec99905_8209_1_1100 :
    Nat :=
  ec99905_8209_1_843 ec99905_8209_1_772

@[reducible] noncomputable def ec99905_8209_1_1101 :
    Nat :=
  Nat.add ec99905_8209_1_814 ec99905_8209_1_804

@[reducible] noncomputable def ec99905_8209_1_1102 :
    Nat :=
  Nat.add ec99905_8209_1_744 ec99905_8209_1_855

@[reducible] noncomputable def ec99905_8209_1_1103 :
    Nat :=
  ec99905_8209_1_843 ec99905_8209_1_789

@[reducible] noncomputable def ec99905_8209_1_1104 :
    Nat :=
  Nat.add ec99905_8209_1_838 ec99905_8209_1_781

@[reducible] noncomputable def ec99905_8209_1_1105 :
    Nat :=
  Nat.mul (nat_lit 1) ec99905_8209_1_1098

@[reducible] noncomputable def ec99905_8209_1_1106 :
    Nat :=
  ec99905_8209_1_842 ec99905_8209_1_789

@[reducible] noncomputable def ec99905_8209_1_1107 :
    Nat :=
  Nat.add ec99905_8209_1_806 ec99905_8209_1_836

@[reducible] noncomputable def ec99905_8209_1_1108 :
    Nat :=
  ec99905_8209_1_843 ec99905_8209_1_809

@[reducible] noncomputable def ec99905_8209_1_1109 :
    Nat :=
  ec99905_8209_1_842 ec99905_8209_1_809

@[reducible] noncomputable def ec99905_8209_1_1110 :
    Nat :=
  Nat.add ec99905_8209_1_774 ec99905_8209_1_854

@[reducible] noncomputable def ec99905_8209_1_1113 :
    Nat :=
  ec99905_8209_1_32 ec99905_8209_1_1104

@[reducible] noncomputable def ec99905_8209_1_1118 :
    Nat :=
  Nat.add ec99905_8209_1_791 ec99905_8209_1_858

@[reducible] noncomputable def ec99905_8209_1_1119 :
    Nat :=
  ec99905_8209_1_843 ec99905_8209_1_819

@[reducible] noncomputable def ec99905_8209_1_1120 :
    Nat :=
  ec99905_8209_1_842 ec99905_8209_1_819

@[reducible] noncomputable def ec99905_8209_1_1122 :
    Nat :=
  Nat.add ec99905_8209_1_752 ec99905_8209_1_897

@[reducible] noncomputable def ec99905_8209_1_1123 :
    Nat :=
  Nat.add ec99905_8209_1_775 ec99905_8209_1_874

@[reducible] noncomputable def ec99905_8209_1_1124 :
    Nat :=
  Nat.mul (nat_lit 2) ec99905_8209_1_1120

@[reducible] noncomputable def ec99905_8209_1_1125 :
    Nat :=
  Nat.add ec99905_8209_1_853 ec99905_8209_1_812

@[reducible] noncomputable def ec99905_8209_1_1126 :
    Nat :=
  ec99905_8209_1_21 ec99905_8209_1_1118

@[reducible] noncomputable def ec99905_8209_1_1127 :
    Nat :=
  Nat.add ec99905_8209_1_725 ec99905_8209_1_933

@[reducible] noncomputable def ec99905_8209_1_1128 :
    Nat :=
  Nat.add ec99905_8209_1_831 ec99905_8209_1_848

@[reducible] noncomputable def ec99905_8209_1_1131 :
    Nat :=
  Nat.add ec99905_8209_1_724 ec99905_8209_1_929

@[reducible] noncomputable def ec99905_8209_1_1134 :
    Nat :=
  Nat.add ec99905_8209_1_829 ec99905_8209_1_876

@[reducible] noncomputable def ec99905_8209_1_1138 :
    Nat :=
  Nat.add ec99905_8209_1_900 ec99905_8209_1_820

@[reducible] noncomputable def ec99905_8209_1_1141 :
    Nat :=
  Nat.add ec99905_8209_1_685 ec99905_8209_1_979

@[reducible] noncomputable def ec99905_8209_1_1142 :
    Nat :=
  ec99905_8209_1_450 ec99905_8209_1_1092

@[reducible] noncomputable def ec99905_8209_1_1143 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 79)) ec99905_8209_1_1138

@[reducible] noncomputable def ec99905_8209_1_1144 :
    Nat :=
  Nat.add ec99905_8209_1_852 ec99905_8209_1_905

@[reducible] noncomputable def ec99905_8209_1_1145 :
    Nat :=
  Nat.add ec99905_8209_1_695 ec99905_8209_1_986

@[reducible] noncomputable def ec99905_8209_1_1146 :
    Nat :=
  Nat.add ec99905_8209_1_912 ec99905_8209_1_837

@[reducible] noncomputable def ec99905_8209_1_1149 :
    Nat :=
  Nat.add ec99905_8209_1_846 ec99905_8209_1_914

@[reducible] noncomputable def ec99905_8209_1_1150 :
    Nat :=
  Nat.add ec99905_8209_1_884 ec99905_8209_1_869

@[reducible] noncomputable def ec99905_8209_1_1151 :
    Nat :=
  Nat.add ec99905_8209_1_919 ec99905_8209_1_845

@[reducible] noncomputable def ec99905_8209_1_1153 :
    Nat :=
  Nat.add ec99905_8209_1_904 ec99905_8209_1_868

@[reducible] noncomputable def ec99905_8209_1_1154 :
    Nat :=
  Nat.add ec99905_8209_1_867 ec99905_8209_1_906

@[reducible] noncomputable def ec99905_8209_1_1155 :
    Nat :=
  ec99905_8209_1_21 ec99905_8209_1_1149

@[reducible] noncomputable def ec99905_8209_1_1156 :
    Nat :=
  ec99905_8209_1_21 ec99905_8209_1_1150

@[reducible] noncomputable def ec99905_8209_1_1158 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 27887615)) ec99905_8209_1_1153

@[reducible] noncomputable def ec99905_8209_1_1161 :
    Nat :=
  Nat.add ec99905_8209_1_981 ec99905_8209_1_788

@[reducible] noncomputable def ec99905_8209_1_1162 :
    Nat :=
  ec99905_8209_1_671 ec99905_8209_1_1070

@[reducible] noncomputable def ec99905_8209_1_1163 :
    Nat :=
  Nat.add ec99905_8209_1_871 ec99905_8209_1_935

@[reducible] noncomputable def ec99905_8209_1_1164 :
    Nat :=
  Nat.add ec99905_8209_1_928 ec99905_8209_1_901

@[reducible] noncomputable def ec99905_8209_1_1166 :
    Nat :=
  Nat.add ec99905_8209_1_939 ec99905_8209_1_875

@[reducible] noncomputable def ec99905_8209_1_1168 :
    Nat :=
  ec99905_8209_1_21 ec99905_8209_1_1161

@[reducible] noncomputable def ec99905_8209_1_1169 :
    Nat :=
  ec99905_8209_1_21 ec99905_8209_1_1163

@[reducible] noncomputable def ec99905_8209_1_1171 :
    Nat :=
  Nat.add ec99905_8209_1_790 ec99905_8209_1_1008

@[reducible] noncomputable def ec99905_8209_1_1172 :
    Nat :=
  Nat.add ec99905_8209_1_915 ec99905_8209_1_926

@[reducible] noncomputable def ec99905_8209_1_1173 :
    Nat :=
  ec99905_8209_1_15 ec99905_8209_1_1164

@[reducible] noncomputable def ec99905_8209_1_1174 :
    Nat :=
  ec99905_8209_1_21 ec99905_8209_1_1172

@[reducible] noncomputable def ec99905_8209_1_1175 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 319)) ec99905_8209_1_1171

@[reducible] noncomputable def ec99905_8209_1_1176 :
    Nat :=
  Nat.add ec99905_8209_1_938 ec99905_8209_1_924

@[reducible] noncomputable def ec99905_8209_1_1177 :
    Nat :=
  ec99905_8209_1_971 ec99905_8209_1_870

@[reducible] noncomputable def ec99905_8209_1_1178 :
    Nat :=
  Nat.add ec99905_8209_1_976 ec99905_8209_1_862

@[reducible] noncomputable def ec99905_8209_1_1180 :
    Nat :=
  Nat.add ec99905_8209_1_922 ec99905_8209_1_943

@[reducible] noncomputable def ec99905_8209_1_1181 :
    Nat :=
  Nat.add ec99905_8209_1_968 ec99905_8209_1_888

@[reducible] noncomputable def ec99905_8209_1_1182 :
    Nat :=
  ec99905_8209_1_11 ec99905_8209_1_1176

@[reducible] noncomputable def ec99905_8209_1_1183 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4)) ec99905_8209_1_1178

@[reducible] noncomputable def ec99905_8209_1_1184 :
    Nat :=
  Nat.add ec99905_8209_1_927 ec99905_8209_1_950

@[reducible] noncomputable def ec99905_8209_1_1196 :
    Nat :=
  ec99905_8209_1_21 ec99905_8209_1_1181

@[reducible] noncomputable def ec99905_8209_1_1197 :
    Nat :=
  ec99905_8209_1_11 ec99905_8209_1_1180

@[reducible] noncomputable def ec99905_8209_1_1200 :
    Nat :=
  ec99905_8209_1_21 ec99905_8209_1_1184

@[reducible] noncomputable def ec99905_8209_1_1201 :
    Nat :=
  Nat.add ec99905_8209_1_984 ec99905_8209_1_899

@[reducible] noncomputable def ec99905_8209_1_1202 :
    Nat :=
  Nat.add ec99905_8209_1_1022 ec99905_8209_1_862

@[reducible] noncomputable def ec99905_8209_1_1204 :
    Nat :=
  ec99905_8209_1_971 ec99905_8209_1_937

@[reducible] noncomputable def ec99905_8209_1_1205 :
    Nat :=
  ec99905_8209_1_15 ec99905_8209_1_1201

@[reducible] noncomputable def ec99905_8209_1_1206 :
    Nat :=
  ec99905_8209_1_39 ec99905_8209_1_1202

@[reducible] noncomputable def ec99905_8209_1_1208 :
    Nat :=
  Nat.add ec99905_8209_1_948 ec99905_8209_1_958

@[reducible] noncomputable def ec99905_8209_1_1210 :
    Nat :=
  Nat.add ec99905_8209_1_866 ec99905_8209_1_1032

@[reducible] noncomputable def ec99905_8209_1_1211 :
    Nat :=
  Nat.add ec99905_8209_1_944 ec99905_8209_1_957

@[reducible] noncomputable def ec99905_8209_1_1212 :
    Nat :=
  ec99905_8209_1_11 ec99905_8209_1_1204

@[reducible] noncomputable def ec99905_8209_1_1213 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4718591599)) ec99905_8209_1_1210

@[reducible] noncomputable def ec99905_8209_1_1231 :
    Nat :=
  Nat.add ec99905_8209_1_1113 ec99905_8209_1_815

@[reducible] noncomputable def ec99905_8209_1_1232 :
    Nat :=
  Nat.add ec99905_8209_1_955 ec99905_8209_1_1002

@[reducible] noncomputable def ec99905_8209_1_1233 :
    Nat :=
  Nat.add ec99905_8209_1_865 ec99905_8209_1_1088

@[reducible] noncomputable def ec99905_8209_1_1234 :
    Nat :=
  Nat.add ec99905_8209_1_972 ec99905_8209_1_982

@[reducible] noncomputable def ec99905_8209_1_1235 :
    Nat :=
  ec99905_8209_1_11 ec99905_8209_1_1233

@[reducible] noncomputable def ec99905_8209_1_1236 :
    Nat :=
  ec99905_8209_1_21 ec99905_8209_1_1232

@[reducible] noncomputable def ec99905_8209_1_1237 :
    Nat :=
  Nat.add ec99905_8209_1_954 ec99905_8209_1_1021

@[reducible] noncomputable def ec99905_8209_1_1241 :
    Nat :=
  Nat.add ec99905_8209_1_1100 ec99905_8209_1_890

@[reducible] noncomputable def ec99905_8209_1_1243 :
    Nat :=
  ec99905_8209_1_11 ec99905_8209_1_1237

@[reducible] noncomputable def ec99905_8209_1_1245 :
    Nat :=
  ec99905_8209_1_11 ec99905_8209_1_1241

@[reducible] noncomputable def ec99905_8209_1_1246 :
    Nat :=
  Nat.add ec99905_8209_1_1000 ec99905_8209_1_1007

@[reducible] noncomputable def ec99905_8209_1_1247 :
    Nat :=
  Nat.add ec99905_8209_1_1105 ec99905_8209_1_917

@[reducible] noncomputable def ec99905_8209_1_1248 :
    Nat :=
  Nat.add ec99905_8209_1_997 ec99905_8209_1_1024

@[reducible] noncomputable def ec99905_8209_1_1249 :
    Nat :=
  Nat.add ec99905_8209_1_1045 ec99905_8209_1_973

@[reducible] noncomputable def ec99905_8209_1_1252 :
    Nat :=
  ec99905_8209_1_21 ec99905_8209_1_1248

@[reducible] noncomputable def ec99905_8209_1_1253 :
    Nat :=
  Nat.add ec99905_8209_1_1051 ec99905_8209_1_985

@[reducible] noncomputable def ec99905_8209_1_1257 :
    Nat :=
  Nat.add ec99905_8209_1_1017 ec99905_8209_1_1034

@[reducible] noncomputable def ec99905_8209_1_1258 :
    Nat :=
  Nat.add ec99905_8209_1_834 ec99905_8209_1_1146

@[reducible] noncomputable def ec99905_8209_1_1259 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 13107199)) ec99905_8209_1_1253

@[reducible] noncomputable def ec99905_8209_1_1260 :
    Nat :=
  Nat.add ec99905_8209_1_945 ec99905_8209_1_1102

@[reducible] noncomputable def ec99905_8209_1_1261 :
    Nat :=
  Nat.add ec99905_8209_1_1020 ec99905_8209_1_1040

@[reducible] noncomputable def ec99905_8209_1_1262 :
    Nat :=
  ec99905_8209_1_21 ec99905_8209_1_1258

@[reducible] noncomputable def ec99905_8209_1_1263 :
    Nat :=
  Nat.add ec99905_8209_1_974 ec99905_8209_1_1094

@[reducible] noncomputable def ec99905_8209_1_1264 :
    Nat :=
  Nat.add ec99905_8209_1_947 ec99905_8209_1_1110

@[reducible] noncomputable def ec99905_8209_1_1265 :
    Nat :=
  ec99905_8209_1_11 ec99905_8209_1_1261

@[reducible] noncomputable def ec99905_8209_1_1266 :
    Nat :=
  Nat.add ec99905_8209_1_1009 ec99905_8209_1_1075

@[reducible] noncomputable def ec99905_8209_1_1269 :
    Nat :=
  Nat.add ec99905_8209_1_847 ec99905_8209_1_1154

@[reducible] noncomputable def ec99905_8209_1_1271 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 58982424)) ec99905_8209_1_1263

@[reducible] noncomputable def ec99905_8209_1_1272 :
    Nat :=
  ec99905_8209_1_11 ec99905_8209_1_1266

@[reducible] noncomputable def ec99905_8209_1_1274 :
    Nat :=
  ec99905_8209_1_11 ec99905_8209_1_1269

@[reducible] noncomputable def ec99905_8209_1_1275 :
    Nat :=
  Nat.add ec99905_8209_1_953 ec99905_8209_1_1123

@[reducible] noncomputable def ec99905_8209_1_1276 :
    Nat :=
  Nat.add ec99905_8209_1_1054 ec99905_8209_1_1072

@[reducible] noncomputable def ec99905_8209_1_1278 :
    Nat :=
  Nat.add ec99905_8209_1_1042 ec99905_8209_1_1094

@[reducible] noncomputable def ec99905_8209_1_1279 :
    Nat :=
  Nat.add ec99905_8209_1_896 ec99905_8209_1_1158

@[reducible] noncomputable def ec99905_8209_1_1280 :
    Nat :=
  Nat.add ec99905_8209_1_1093 ec99905_8209_1_1041

@[reducible] noncomputable def ec99905_8209_1_1281 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 157286399)) ec99905_8209_1_1280

@[reducible] noncomputable def ec99905_8209_1_1282 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 353894374)) ec99905_8209_1_1278

@[reducible] noncomputable def ec99905_8209_1_1283 :
    Nat :=
  Nat.add ec99905_8209_1_1030 ec99905_8209_1_1107

@[reducible] noncomputable def ec99905_8209_1_1284 :
    Nat :=
  Nat.add ec99905_8209_1_1091 ec99905_8209_1_1073

@[reducible] noncomputable def ec99905_8209_1_1286 :
    Nat :=
  Nat.add ec99905_8209_1_1074 ec99905_8209_1_1095

@[reducible] noncomputable def ec99905_8209_1_1288 :
    Nat :=
  ec99905_8209_1_21 ec99905_8209_1_1283

@[reducible] noncomputable def ec99905_8209_1_1308 :
    Nat :=
  Nat.add ec99905_8209_1_1019 ec99905_8209_1_1128

@[reducible] noncomputable def ec99905_8209_1_1325 :
    Nat :=
  ec99905_8209_1_11 ec99905_8209_1_1286

@[reducible] noncomputable def ec99905_8209_1_1326 :
    Nat :=
  Nat.add ec99905_8209_1_1097 ec99905_8209_1_1079

@[reducible] noncomputable def ec99905_8209_1_1327 :
    Nat :=
  ec99905_8209_1_21 ec99905_8209_1_1308

@[reducible] noncomputable def ec99905_8209_1_1331 :
    Nat :=
  Nat.add ec99905_8209_1_1103 ec99905_8209_1_1109

@[reducible] noncomputable def ec99905_8209_1_1334 :
    Nat :=
  ec99905_8209_1_11 ec99905_8209_1_1331

@[reducible] noncomputable def ec99905_8209_1_1335 :
    Nat :=
  Nat.add ec99905_8209_1_1099 ec99905_8209_1_1127

@[reducible] noncomputable def ec99905_8209_1_1336 :
    Nat :=
  Nat.add ec99905_8209_1_1101 ec99905_8209_1_1131

@[reducible] noncomputable def ec99905_8209_1_1337 :
    Nat :=
  Nat.add ec99905_8209_1_1071 ec99905_8209_1_1144

@[reducible] noncomputable def ec99905_8209_1_1338 :
    Nat :=
  Nat.add ec99905_8209_1_1108 ec99905_8209_1_1124

@[reducible] noncomputable def ec99905_8209_1_1340 :
    Nat :=
  ec99905_8209_1_11 ec99905_8209_1_1337

@[reducible] noncomputable def ec99905_8209_1_1341 :
    Nat :=
  ec99905_8209_1_11 ec99905_8209_1_1338

@[reducible] noncomputable def ec99905_8209_1_1342 :
    Nat :=
  Nat.add ec99905_8209_1_936 ec99905_8209_1_1208

@[reducible] noncomputable def ec99905_8209_1_1343 :
    Nat :=
  Nat.add ec99905_8209_1_1004 ec99905_8209_1_1177

@[reducible] noncomputable def ec99905_8209_1_1344 :
    Nat :=
  Nat.add ec99905_8209_1_941 ec99905_8209_1_1211

@[reducible] noncomputable def ec99905_8209_1_1345 :
    Nat :=
  ec99905_8209_1_21 ec99905_8209_1_1342

@[reducible] noncomputable def ec99905_8209_1_1346 :
    Nat :=
  ec99905_8209_1_11 ec99905_8209_1_1344

@[reducible] noncomputable def ec99905_8209_1_1347 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 199)) ec99905_8209_1_1343

@[reducible] noncomputable def ec99905_8209_1_1348 :
    Nat :=
  Nat.add ec99905_8209_1_1134 ec99905_8209_1_1125

@[reducible] noncomputable def ec99905_8209_1_1350 :
    Nat :=
  Nat.add ec99905_8209_1_902 ec99905_8209_1_1247

@[reducible] noncomputable def ec99905_8209_1_1352 :
    Nat :=
  Nat.add ec99905_8209_1_949 ec99905_8209_1_1234

@[reducible] noncomputable def ec99905_8209_1_1354 :
    Nat :=
  ec99905_8209_1_11 ec99905_8209_1_1350

@[reducible] noncomputable def ec99905_8209_1_1355 :
    Nat :=
  ec99905_8209_1_21 ec99905_8209_1_1352

@[reducible] noncomputable def ec99905_8209_1_1357 :
    Nat :=
  Nat.add ec99905_8209_1_946 ec99905_8209_1_1246

@[reducible] noncomputable def ec99905_8209_1_1359 :
    Nat :=
  ec99905_8209_1_11 ec99905_8209_1_1357

@[reducible] noncomputable def ec99905_8209_1_1364 :
    Nat :=
  Nat.add ec99905_8209_1_977 ec99905_8209_1_1257

@[reducible] noncomputable def ec99905_8209_1_1366 :
    Nat :=
  Nat.add ec99905_8209_1_1166 ec99905_8209_1_1151

@[reducible] noncomputable def ec99905_8209_1_1378 :
    Nat :=
  ec99905_8209_1_21 ec99905_8209_1_1364

@[reducible] noncomputable def ec99905_8209_1_1379 :
    Nat :=
  Nat.add ec99905_8209_1_1155 ec99905_8209_1_1174

@[reducible] noncomputable def ec99905_8209_1_1383 :
    Nat :=
  Nat.add ec99905_8209_1_1156 ec99905_8209_1_1196

@[reducible] noncomputable def ec99905_8209_1_1384 :
    Nat :=
  Nat.add ec99905_8209_1_998 ec99905_8209_1_1276

@[reducible] noncomputable def ec99905_8209_1_1386 :
    Nat :=
  ec99905_8209_1_11 ec99905_8209_1_1384

@[reducible] noncomputable def ec99905_8209_1_1387 :
    Nat :=
  Nat.add ec99905_8209_1_1249 ec99905_8209_1_1106

@[reducible] noncomputable def ec99905_8209_1_1388 :
    Nat :=
  Nat.add ec99905_8209_1_1200 ec99905_8209_1_1169

@[reducible] noncomputable def ec99905_8209_1_1389 :
    Nat :=
  ec99905_8209_1_11 ec99905_8209_1_1387

@[reducible] noncomputable def ec99905_8209_1_1391 :
    Nat :=
  Nat.add ec99905_8209_1_1173 ec99905_8209_1_1205

@[reducible] noncomputable def ec99905_8209_1_1392 :
    Nat :=
  Nat.add ec99905_8209_1_1182 ec99905_8209_1_1212

@[reducible] noncomputable def ec99905_8209_1_1394 :
    Nat :=
  Nat.add ec99905_8209_1_1168 ec99905_8209_1_1252

@[reducible] noncomputable def ec99905_8209_1_1396 :
    Nat :=
  Nat.add ec99905_8209_1_1175 ec99905_8209_1_1262

@[reducible] noncomputable def ec99905_8209_1_1397 :
    Nat :=
  Nat.add ec99905_8209_1_844 ec99905_8209_1_1383

@[reducible] noncomputable def ec99905_8209_1_1400 :
    Nat :=
  Nat.add ec99905_8209_1_1183 ec99905_8209_1_1288

@[reducible] noncomputable def ec99905_8209_1_1401 :
    Nat :=
  Nat.add ec99905_8209_1_1243 ec99905_8209_1_1259

@[reducible] noncomputable def ec99905_8209_1_1403 :
    Nat :=
  Nat.add ec99905_8209_1_1213 ec99905_8209_1_1282

@[reducible] noncomputable def ec99905_8209_1_1406 :
    Nat :=
  Nat.add ec99905_8209_1_1235 ec99905_8209_1_1279

@[reducible] noncomputable def ec99905_8209_1_1408 :
    Nat :=
  Nat.add ec99905_8209_1_1197 ec99905_8209_1_1347

@[reducible] noncomputable def ec99905_8209_1_1409 :
    Nat :=
  Nat.add ec99905_8209_1_1126 ec99905_8209_1_1379

@[reducible] noncomputable def ec99905_8209_1_1410 :
    Nat :=
  Nat.add ec99905_8209_1_1265 ec99905_8209_1_1281

@[reducible] noncomputable def ec99905_8209_1_1412 :
    Nat :=
  Nat.add ec99905_8209_1_1245 ec99905_8209_1_1341

@[reducible] noncomputable def ec99905_8209_1_1414 :
    Nat :=
  Nat.add ec99905_8209_1_1143 ec99905_8209_1_1388

@[reducible] noncomputable def ec99905_8209_1_1419 :
    Nat :=
  Nat.add ec99905_8209_1_1340 ec99905_8209_1_1271

@[reducible] noncomputable def ec99905_8209_1_1431 :
    Nat :=
  Nat.add ec99905_8209_1_1325 ec99905_8209_1_1334

@[reducible] noncomputable def ec99905_8209_1_1438 :
    Nat :=
  Nat.add ec99905_8209_1_1327 ec99905_8209_1_1355

@[reducible] noncomputable def ec99905_8209_1_1444 :
    Nat :=
  Nat.add ec99905_8209_1_1274 ec99905_8209_1_1389

@[reducible] noncomputable def ec99905_8209_1_1446 :
    Nat :=
  Nat.add ec99905_8209_1_1236 ec99905_8209_1_1394

@[reducible] noncomputable def ec99905_8209_1_1447 :
    Nat :=
  Nat.add ec99905_8209_1_1346 ec99905_8209_1_1359

@[reducible] noncomputable def ec99905_8209_1_1450 :
    Nat :=
  Nat.add ec99905_8209_1_1231 ec99905_8209_1_1397

@[reducible] noncomputable def ec99905_8209_1_1451 :
    Nat :=
  Nat.add ec99905_8209_1_1206 ec99905_8209_1_1400

@[reducible] noncomputable def ec99905_8209_1_1453 :
    Nat :=
  Nat.add ec99905_8209_1_1354 ec99905_8209_1_1391

@[reducible] noncomputable def ec99905_8209_1_1458 :
    Nat :=
  Nat.add ec99905_8209_1_1272 ec99905_8209_1_1410

@[reducible] noncomputable def ec99905_8209_1_1462 :
    Nat :=
  Nat.add ec99905_8209_1_1378 ec99905_8209_1_1396

@[reducible] noncomputable def ec99905_8209_1_1465 :
    Nat :=
  Nat.add ec99905_8209_1_1386 ec99905_8209_1_1403

@[reducible] noncomputable def ec99905_8209_1_1466 :
    Nat :=
  Nat.add ec99905_8209_1_1392 ec99905_8209_1_1401

@[reducible] noncomputable def ec99905_8209_1_1470 :
    Nat :=
  Nat.add ec99905_8209_1_1345 ec99905_8209_1_1438

@[reducible] noncomputable def ec99905_8209_1_1479 :
    Nat :=
  Nat.add ec99905_8209_1_1431 ec99905_8209_1_1412

@[reducible] noncomputable def ec99905_8209_1_1480 :
    Nat :=
  Nat.add ec99905_8209_1_1408 ec99905_8209_1_1447

@[reducible] noncomputable def ec99905_8209_1_1481 :
    Nat :=
  Nat.add ec99905_8209_1_1446 ec99905_8209_1_1409

@[reducible] noncomputable def ec99905_8209_1_1483 :
    Nat :=
  Nat.add ec99905_8209_1_1444 ec99905_8209_1_1419

@[reducible] noncomputable def ec99905_8209_1_1491 :
    Nat :=
  Nat.add ec99905_8209_1_1406 ec99905_8209_1_1466

@[reducible] noncomputable def ec99905_8209_1_1495 :
    Nat :=
  Nat.add ec99905_8209_1_1414 ec99905_8209_1_1470

@[reducible] noncomputable def ec99905_8209_1_1496 :
    Nat :=
  Nat.add ec99905_8209_1_1462 ec99905_8209_1_1451

@[reducible] noncomputable def ec99905_8209_1_1511 :
    Nat :=
  Nat.add ec99905_8209_1_1450 ec99905_8209_1_1481

@[reducible] noncomputable def ec99905_8209_1_1512 :
    Nat :=
  Nat.add ec99905_8209_1_1458 ec99905_8209_1_1479

@[reducible] noncomputable def ec99905_8209_1_1513 :
    Nat :=
  Nat.add ec99905_8209_1_1453 ec99905_8209_1_1480

@[reducible] noncomputable def ec99905_8209_1_1520 :
    Nat :=
  Nat.add ec99905_8209_1_1465 ec99905_8209_1_1483

@[reducible] noncomputable def ec99905_8209_1_1581 :
    Nat :=
  Nat.add ec99905_8209_1_1495 ec99905_8209_1_1496

@[reducible] noncomputable def ec99905_8209_1_1584 :
    Nat :=
  Nat.add ec99905_8209_1_1491 ec99905_8209_1_1512

@[reducible] noncomputable def ec99905_8209_1_1589 :
    Nat :=
  Nat.add ec99905_8209_1_1513 ec99905_8209_1_1520

/-! ## Precision costs at the sample scale -/

@[reducible] noncomputable def ec99905_8566_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 216008753276) ec99905_8566_1_11

@[reducible] noncomputable def ec99905_8566_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 216008753276) ec99905_8566_1_17

@[reducible] noncomputable def ec99905_8566_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 216008753276) ec99905_8566_1_22

@[reducible] noncomputable def ec99905_8566_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 216008753276) ec99905_8566_1_24

@[reducible] noncomputable def ec99905_8566_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 216008753276) ec99905_8566_1_26

@[reducible] noncomputable def ec99905_8566_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 216008753276) ec99905_8566_1_27

@[reducible] noncomputable def ec99905_8566_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 216008753276) ec99905_8566_1_30

@[reducible] noncomputable def ec99905_8566_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 216008753276) ec99905_8566_1_33

@[reducible] noncomputable def ec99905_8566_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 216008753276) ec99905_8566_1_36

@[reducible] noncomputable def ec99905_8566_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 216008753276) ec99905_8566_1_38

@[reducible] noncomputable def ec99905_8566_1_50 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 216008753276) ec99905_8566_1_45

@[reducible] noncomputable def ec99905_8566_1_52 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8566_1_50

@[reducible] noncomputable def ec99905_8566_1_53 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8566_1_50

@[reducible] noncomputable def ec99905_8566_1_54 :
    Nat :=
  ec99905_8566_1_53 (nat_lit 1)

@[reducible] noncomputable def ec99905_8566_1_55 :
    Nat :=
  ec99905_8566_1_52 (nat_lit 1)

@[reducible] noncomputable def ec99905_8566_1_57 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_8566_1_55

@[reducible] noncomputable def ec99905_8566_1_58 :
    Nat :=
  ec99905_8566_1_52 ec99905_8566_1_4

@[reducible] noncomputable def ec99905_8566_1_59 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_8566_1_54

@[reducible] noncomputable def ec99905_8566_1_60 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec99905_8566_1_55

@[reducible] noncomputable def ec99905_8566_1_61 :
    Nat :=
  ec99905_8566_1_53 ec99905_8566_1_4

@[reducible] noncomputable def ec99905_8566_1_62 :
    Nat :=
  ec99905_8566_1_52 ec99905_8566_1_11

@[reducible] noncomputable def ec99905_8566_1_64 :
    Nat :=
  ec99905_8566_1_53 ec99905_8566_1_11

@[reducible] noncomputable def ec99905_8566_1_66 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 52420411391)) ec99905_8566_1_57

@[reducible] noncomputable def ec99905_8566_1_67 :
    Nat :=
  ec99905_8566_1_52 ec99905_8566_1_17

@[reducible] noncomputable def ec99905_8566_1_69 :
    Nat :=
  ec99905_8566_1_53 ec99905_8566_1_17

@[reducible] noncomputable def ec99905_8566_1_71 :
    Nat :=
  ec99905_8566_1_53 ec99905_8566_1_22

@[reducible] noncomputable def ec99905_8566_1_72 :
    Nat :=
  ec99905_8566_1_52 ec99905_8566_1_22

@[reducible] noncomputable def ec99905_8566_1_74 :
    Nat :=
  ec99905_8566_1_53 ec99905_8566_1_24

@[reducible] noncomputable def ec99905_8566_1_75 :
    Nat :=
  ec99905_8566_1_52 ec99905_8566_1_24

@[reducible] noncomputable def ec99905_8566_1_76 :
    Nat :=
  ec99905_8566_1_53 ec99905_8566_1_26

@[reducible] noncomputable def ec99905_8566_1_77 :
    Nat :=
  ec99905_8566_1_52 ec99905_8566_1_26

@[reducible] noncomputable def ec99905_8566_1_78 :
    Nat :=
  ec99905_8566_1_52 ec99905_8566_1_27

@[reducible] noncomputable def ec99905_8566_1_79 :
    Nat :=
  ec99905_8566_1_53 ec99905_8566_1_27

@[reducible] noncomputable def ec99905_8566_1_80 :
    Nat :=
  ec99905_8566_1_52 ec99905_8566_1_30

@[reducible] noncomputable def ec99905_8566_1_81 :
    Nat :=
  ec99905_8566_1_53 ec99905_8566_1_30

@[reducible] noncomputable def ec99905_8566_1_82 :
    Nat :=
  ec99905_8566_1_53 ec99905_8566_1_33

@[reducible] noncomputable def ec99905_8566_1_83 :
    Nat :=
  ec99905_8566_1_52 ec99905_8566_1_33

@[reducible] noncomputable def ec99905_8566_1_84 :
    Nat :=
  ec99905_8566_1_52 ec99905_8566_1_36

@[reducible] noncomputable def ec99905_8566_1_85 :
    Nat :=
  ec99905_8566_1_53 ec99905_8566_1_36

@[reducible] noncomputable def ec99905_8566_1_86 :
    Nat :=
  Nat.mul (nat_lit 65536) ec99905_8566_1_85

@[reducible] noncomputable def ec99905_8566_1_87 :
    Nat :=
  ec99905_8566_1_53 ec99905_8566_1_38

@[reducible] noncomputable def ec99905_8566_1_88 :
    Nat :=
  ec99905_8566_1_52 ec99905_8566_1_38

@[reducible] noncomputable def ec99905_8566_1_89 :
    Nat :=
  ec99905_8566_1_53 ec99905_8566_1_45

@[reducible] noncomputable def ec99905_8566_1_90 :
    Nat :=
  ec99905_8566_1_52 ec99905_8566_1_45

@[reducible] noncomputable def ec99905_8566_1_91 :
    Nat :=
  Nat.mul (nat_lit 1000) ec99905_8566_1_87

@[reducible] noncomputable def ec99905_8566_1_92 :
    Nat :=
  Nat.mul (nat_lit 10) ec99905_8566_1_89

@[reducible] noncomputable def ec99905_8566_1_93 :
    Nat :=
  Nat.mul (nat_lit 2) ec99905_8566_1_90

@[reducible] noncomputable def ec99905_8566_1_95 :
    Nat :=
  Nat.add ec99905_8566_1_64 ec99905_8566_1_58

@[reducible] noncomputable def ec99905_8566_1_96 :
    Nat :=
  Nat.add ec99905_8566_1_59 ec99905_8566_1_62

@[reducible] noncomputable def ec99905_8566_1_97 :
    Nat :=
  ec99905_8566_1_2 ec99905_8566_1_95

@[reducible] noncomputable def ec99905_8566_1_98 :
    Nat :=
  ec99905_8566_1_2 ec99905_8566_1_96

@[reducible] noncomputable def ec99905_8566_1_99 :
    Nat :=
  Nat.add ec99905_8566_1_72 ec99905_8566_1_60

@[reducible] noncomputable def ec99905_8566_1_100 :
    Nat :=
  Nat.add ec99905_8566_1_71 ec99905_8566_1_67

@[reducible] noncomputable def ec99905_8566_1_101 :
    Nat :=
  ec99905_8566_1_3 ec99905_8566_1_100

@[reducible] noncomputable def ec99905_8566_1_102 :
    Nat :=
  Nat.add ec99905_8566_1_61 ec99905_8566_1_88

@[reducible] noncomputable def ec99905_8566_1_103 :
    Nat :=
  Nat.add ec99905_8566_1_76 ec99905_8566_1_79

@[reducible] noncomputable def ec99905_8566_1_104 :
    Nat :=
  Nat.add ec99905_8566_1_74 ec99905_8566_1_80

@[reducible] noncomputable def ec99905_8566_1_105 :
    Nat :=
  ec99905_8566_1_2 ec99905_8566_1_102

@[reducible] noncomputable def ec99905_8566_1_106 :
    Nat :=
  Nat.add ec99905_8566_1_69 ec99905_8566_1_90

@[reducible] noncomputable def ec99905_8566_1_107 :
    Nat :=
  Nat.add ec99905_8566_1_83 ec99905_8566_1_78

@[reducible] noncomputable def ec99905_8566_1_108 :
    Nat :=
  ec99905_8566_1_3 ec99905_8566_1_106

@[reducible] noncomputable def ec99905_8566_1_109 :
    Nat :=
  Nat.add ec99905_8566_1_92 ec99905_8566_1_77

@[reducible] noncomputable def ec99905_8566_1_111 :
    Nat :=
  Nat.add ec99905_8566_1_91 ec99905_8566_1_84

@[reducible] noncomputable def ec99905_8566_1_112 :
    Nat :=
  Nat.add ec99905_8566_1_82 ec99905_8566_1_93

@[reducible] noncomputable def ec99905_8566_1_113 :
    Nat :=
  Nat.add ec99905_8566_1_66 ec99905_8566_1_97

@[reducible] noncomputable def ec99905_8566_1_114 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 524287)) ec99905_8566_1_111

@[reducible] noncomputable def ec99905_8566_1_115 :
    Nat :=
  Nat.add ec99905_8566_1_86 ec99905_8566_1_99

@[reducible] noncomputable def ec99905_8566_1_117 :
    Nat :=
  ec99905_8566_1_3 ec99905_8566_1_115

@[reducible] noncomputable def ec99905_8566_1_118 :
    Nat :=
  Nat.add ec99905_8566_1_103 ec99905_8566_1_75

@[reducible] noncomputable def ec99905_8566_1_120 :
    Nat :=
  Nat.add ec99905_8566_1_81 ec99905_8566_1_107

@[reducible] noncomputable def ec99905_8566_1_121 :
    Nat :=
  Nat.add ec99905_8566_1_98 ec99905_8566_1_114

@[reducible] noncomputable def ec99905_8566_1_123 :
    Nat :=
  Nat.add ec99905_8566_1_104 ec99905_8566_1_113

@[reducible] noncomputable def ec99905_8566_1_124 :
    Nat :=
  Nat.add ec99905_8566_1_112 ec99905_8566_1_105

@[reducible] noncomputable def ec99905_8566_1_125 :
    Nat :=
  Nat.add ec99905_8566_1_108 ec99905_8566_1_117

@[reducible] noncomputable def ec99905_8566_1_128 :
    Nat :=
  Nat.add ec99905_8566_1_101 ec99905_8566_1_121

@[reducible] noncomputable def ec99905_8566_1_129 :
    Nat :=
  Nat.add ec99905_8566_1_118 ec99905_8566_1_120

@[reducible] noncomputable def ec99905_8566_1_130 :
    Nat :=
  Nat.add ec99905_8566_1_109 ec99905_8566_1_124

@[reducible] noncomputable def ec99905_8566_1_135 :
    Nat :=
  Nat.add ec99905_8566_1_123 ec99905_8566_1_128

@[reducible] noncomputable def ec99905_8566_1_137 :
    Nat :=
  Nat.add ec99905_8566_1_125 ec99905_8566_1_129

@[reducible] noncomputable def ec99905_8566_1_152 :
    Nat :=
  Nat.add ec99905_8566_1_130 ec99905_8566_1_137

@[reducible] noncomputable def ec99905_8828_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4178047632588158428539520576) (nat_lit 1)

@[reducible] noncomputable def ec99905_8828_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001997640128) (nat_lit 1)

@[reducible] noncomputable def ec99905_8828_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) (nat_lit 1)

@[reducible] noncomputable def ec99905_8828_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619440) (nat_lit 1)

@[reducible] noncomputable def ec99905_8828_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) (nat_lit 1)

@[reducible] noncomputable def ec99905_8828_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)

@[reducible] noncomputable def ec99905_8828_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001997640128) ec99905_8828_1_16

@[reducible] noncomputable def ec99905_8828_1_43 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) ec99905_8828_1_15

@[reducible] noncomputable def ec99905_8828_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619440) ec99905_8828_1_18

@[reducible] noncomputable def ec99905_8828_1_46 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) ec99905_8828_1_17

@[reducible] noncomputable def ec99905_8828_1_51 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec99905_8828_1_23

@[reducible] noncomputable def ec99905_8828_1_56 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec99905_8828_1_22

@[reducible] noncomputable def ec99905_8828_1_58 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4178047632588158428539520576) ec99905_8828_1_11

@[reducible] noncomputable def ec99905_8828_1_62 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec99905_8828_1_38

@[reducible] noncomputable def ec99905_8828_1_63 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_46

@[reducible] noncomputable def ec99905_8828_1_64 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_46

@[reducible] noncomputable def ec99905_8828_1_65 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec99905_8828_1_38

@[reducible] noncomputable def ec99905_8828_1_67 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_51

@[reducible] noncomputable def ec99905_8828_1_70 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_57

@[reducible] noncomputable def ec99905_8828_1_71 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_57

@[reducible] noncomputable def ec99905_8828_1_73 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_51

@[reducible] noncomputable def ec99905_8828_1_74 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619440) ec99905_8828_1_45

@[reducible] noncomputable def ec99905_8828_1_75 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec99905_8828_1_56

@[reducible] noncomputable def ec99905_8828_1_76 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) ec99905_8828_1_60

@[reducible] noncomputable def ec99905_8828_1_80 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4178047632588158428539520576) ec99905_8828_1_58

@[reducible] noncomputable def ec99905_8828_1_81 :
    Nat :=
  ec99905_8828_1_67 (nat_lit 1)

@[reducible] noncomputable def ec99905_8828_1_82 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) ec99905_8828_1_43

@[reducible] noncomputable def ec99905_8828_1_83 :
    Nat :=
  ec99905_8828_1_73 (nat_lit 1)

@[reducible] noncomputable def ec99905_8828_1_84 :
    Nat :=
  ec99905_8828_1_63 (nat_lit 1)

@[reducible] noncomputable def ec99905_8828_1_85 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_8828_1_52

@[reducible] noncomputable def ec99905_8828_1_87 :
    Nat :=
  ec99905_8828_1_70 (nat_lit 1)

@[reducible] noncomputable def ec99905_8828_1_88 :
    Nat :=
  ec99905_8828_1_71 (nat_lit 1)

@[reducible] noncomputable def ec99905_8828_1_89 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001997640128) ec99905_8828_1_42

@[reducible] noncomputable def ec99905_8828_1_96 :
    Real :=
  @ec99905_8828_1_2 (@ec99905_8828_1_36 (⟨by decide⟩ : Nat.AtLeastTwo (1 + 1)))

@[reducible] noncomputable def ec99905_8828_1_97 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_75

@[reducible] noncomputable def ec99905_8828_1_108 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_75

@[reducible] noncomputable def ec99905_8828_1_113 :
    Nat :=
  ec99905_8828_1_97 (nat_lit 1)

@[reducible] noncomputable def ec99905_8828_1_115 :
    Nat :=
  ec99905_8828_1_73 ec99905_8828_1_23

@[reducible] noncomputable def ec99905_8828_1_116 :
    Nat :=
  ec99905_8828_1_108 (nat_lit 1)

@[reducible] noncomputable def ec99905_8828_1_117 :
    Nat :=
  ec99905_8828_1_70 ec99905_8828_1_27

@[reducible] noncomputable def ec99905_8828_1_118 :
    Nat :=
  ec99905_8828_1_63 ec99905_8828_1_17

@[reducible] noncomputable def ec99905_8828_1_119 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619440) ec99905_8828_1_74

@[reducible] noncomputable def ec99905_8828_1_120 :
    Nat :=
  Nat.mul (nat_lit 70) ec99905_8828_1_87

@[reducible] noncomputable def ec99905_8828_1_121 :
    Nat :=
  ec99905_8828_1_71 ec99905_8828_1_27

@[reducible] noncomputable def ec99905_8828_1_122 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_8828_1_81

@[reducible] noncomputable def ec99905_8828_1_123 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) ec99905_8828_1_76

@[reducible] noncomputable def ec99905_8828_1_124 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_8828_1_85

@[reducible] noncomputable def ec99905_8828_1_125 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) ec99905_8828_1_82

@[reducible] noncomputable def ec99905_8828_1_126 :
    Nat :=
  ec99905_8828_1_64 ec99905_8828_1_17

@[reducible] noncomputable def ec99905_8828_1_127 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4178047632588158428539520576) ec99905_8828_1_80

@[reducible] noncomputable def ec99905_8828_1_128 :
    Nat :=
  ec99905_8828_1_67 ec99905_8828_1_23

@[reducible] noncomputable def ec99905_8828_1_129 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001997640128) ec99905_8828_1_89

@[reducible] noncomputable def ec99905_8828_1_131 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_124

@[reducible] noncomputable def ec99905_8828_1_136 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_124

@[reducible] noncomputable def ec99905_8828_1_137 :
    Nat :=
  Nat.mul (nat_lit 10) ec99905_8828_1_128

@[reducible] noncomputable def ec99905_8828_1_139 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) ec99905_8828_1_123

@[reducible] noncomputable def ec99905_8828_1_141 :
    Nat :=
  Nat.mul (nat_lit 200) ec99905_8828_1_126

@[reducible] noncomputable def ec99905_8828_1_142 :
    Nat :=
  ec99905_8828_1_131 (nat_lit 1)

@[reducible] noncomputable def ec99905_8828_1_143 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001997640128) ec99905_8828_1_129

@[reducible] noncomputable def ec99905_8828_1_144 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_8828_1_69 ec99905_8828_1_38

@[reducible] noncomputable def ec99905_8828_1_145 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) ec99905_8828_1_125

@[reducible] noncomputable def ec99905_8828_1_146 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_8828_1_113

@[reducible] noncomputable def ec99905_8828_1_148 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_8828_1_121

@[reducible] noncomputable def ec99905_8828_1_149 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_8828_1_118

@[reducible] noncomputable def ec99905_8828_1_150 :
    Nat :=
  ec99905_8828_1_108 ec99905_8828_1_22

@[reducible] noncomputable def ec99905_8828_1_152 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619440) ec99905_8828_1_119

@[reducible] noncomputable def ec99905_8828_1_154 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4178047632588158428539520576) ec99905_8828_1_127

@[reducible] noncomputable def ec99905_8828_1_157 :
    Nat :=
  ec99905_8828_1_136 (nat_lit 1)

@[reducible] noncomputable def ec99905_8828_1_162 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) ec99905_8828_1_145

@[reducible] noncomputable def ec99905_8828_1_163 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) ec99905_8828_1_139

@[reducible] noncomputable def ec99905_8828_1_164 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001997640128) ec99905_8828_1_143

@[reducible] noncomputable def ec99905_8828_1_165 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4178047632588158428539520576) ec99905_8828_1_154

@[reducible] noncomputable def ec99905_8828_1_167 :
    Nat :=
  ec99905_8828_1_108 ec99905_8828_1_56

@[reducible] noncomputable def ec99905_8828_1_168 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619440) ec99905_8828_1_152

@[reducible] noncomputable def ec99905_8828_1_169 :
    Nat :=
  Nat.mul (nat_lit 100000) ec99905_8828_1_157

@[reducible] noncomputable def ec99905_8828_1_170 :
    Nat :=
  ec99905_8828_1_131 ec99905_8828_1_28

@[reducible] noncomputable def ec99905_8828_1_171 :
    Nat :=
  ec99905_8828_1_136 ec99905_8828_1_28

@[reducible] noncomputable def ec99905_8828_1_172 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_8828_1_142

@[reducible] noncomputable def ec99905_8828_1_173 :
    Nat :=
  ec99905_8828_1_97 ec99905_8828_1_56

@[reducible] noncomputable def ec99905_8828_1_177 :
    Nat :=
  Nat.mul (nat_lit 7) ec99905_8828_1_142

@[reducible] noncomputable def ec99905_8828_1_178 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 199)) ec99905_8828_1_149

@[reducible] noncomputable def ec99905_8828_1_180 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) ec99905_8828_1_163

@[reducible] noncomputable def ec99905_8828_1_182 :
    Nat :=
  ec99905_8828_1_136 ec99905_8828_1_52

@[reducible] noncomputable def ec99905_8828_1_183 :
    Nat :=
  Nat.mul (nat_lit 1000) ec99905_8828_1_173

@[reducible] noncomputable def ec99905_8828_1_184 :
    Nat :=
  Nat.add ec99905_8828_1_171 (nat_lit 0)

@[reducible] noncomputable def ec99905_8828_1_185 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001997640128) ec99905_8828_1_164

@[reducible] noncomputable def ec99905_8828_1_186 :
    Nat :=
  ec99905_8828_1_131 ec99905_8828_1_52

@[reducible] noncomputable def ec99905_8828_1_187 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619440) ec99905_8828_1_168

@[reducible] noncomputable def ec99905_8828_1_188 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) ec99905_8828_1_162

@[reducible] noncomputable def ec99905_8828_1_189 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4178047632588158428539520576) ec99905_8828_1_165

@[reducible] noncomputable def ec99905_8828_1_191 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_187

@[reducible] noncomputable def ec99905_8828_1_192 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_187

@[reducible] noncomputable def ec99905_8828_1_193 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999551)) ec99905_8828_1_172

@[reducible] noncomputable def ec99905_8828_1_199 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4178047632588158428539520576) ec99905_8828_1_189

@[reducible] noncomputable def ec99905_8828_1_200 :
    Nat :=
  Nat.mul (nat_lit 64) ec99905_8828_1_186

@[reducible] noncomputable def ec99905_8828_1_202 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001997640128) ec99905_8828_1_185

@[reducible] noncomputable def ec99905_8828_1_203 :
    Nat :=
  ec99905_8828_1_131 ec99905_8828_1_85

@[reducible] noncomputable def ec99905_8828_1_204 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) ec99905_8828_1_188

@[reducible] noncomputable def ec99905_8828_1_205 :
    Nat :=
  Nat.mul (nat_lit 10) ec99905_8828_1_182

@[reducible] noncomputable def ec99905_8828_1_206 :
    Nat :=
  ec99905_8828_1_191 (nat_lit 1)

@[reducible] noncomputable def ec99905_8828_1_207 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) ec99905_8828_1_180

@[reducible] noncomputable def ec99905_8828_1_208 :
    Nat :=
  ec99905_8828_1_192 (nat_lit 1)

@[reducible] noncomputable def ec99905_8828_1_213 :
    Nat :=
  ec99905_8828_1_8 ec99905_8828_1_184

@[reducible] noncomputable def ec99905_8828_1_214 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001997640128) ec99905_8828_1_202

@[reducible] noncomputable def ec99905_8828_1_215 :
    Nat :=
  Nat.add ec99905_8828_1_141 ec99905_8828_1_84

@[reducible] noncomputable def ec99905_8828_1_218 :
    Nat :=
  Nat.add ec99905_8828_1_83 ec99905_8828_1_137

@[reducible] noncomputable def ec99905_8828_1_219 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) ec99905_8828_1_204

@[reducible] noncomputable def ec99905_8828_1_221 :
    Nat :=
  ec99905_8828_1_192 ec99905_8828_1_18

@[reducible] noncomputable def ec99905_8828_1_223 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) ec99905_8828_1_207

@[reducible] noncomputable def ec99905_8828_1_224 :
    Nat :=
  ec99905_8828_1_191 ec99905_8828_1_18

@[reducible] noncomputable def ec99905_8828_1_225 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4178047632588158428539520576) ec99905_8828_1_199

@[reducible] noncomputable def ec99905_8828_1_226 :
    Nat :=
  Nat.mul (nat_lit 3) ec99905_8828_1_208

@[reducible] noncomputable def ec99905_8828_1_234 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4178047632588158428539520576) ec99905_8828_1_225

@[reducible] noncomputable def ec99905_8828_1_237 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) ec99905_8828_1_219

@[reducible] noncomputable def ec99905_8828_1_239 :
    Nat :=
  ec99905_8828_1_191 ec99905_8828_1_45

@[reducible] noncomputable def ec99905_8828_1_240 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001997640128) ec99905_8828_1_214

@[reducible] noncomputable def ec99905_8828_1_241 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) ec99905_8828_1_223

@[reducible] noncomputable def ec99905_8828_1_242 :
    Nat :=
  ec99905_8828_1_192 ec99905_8828_1_45

@[reducible] noncomputable def ec99905_8828_1_248 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec99905_8828_1_242

@[reducible] noncomputable def ec99905_8828_1_249 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) ec99905_8828_1_241

@[reducible] noncomputable def ec99905_8828_1_251 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) ec99905_8828_1_238

@[reducible] noncomputable def ec99905_8828_1_253 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec99905_8828_1_238

@[reducible] noncomputable def ec99905_8828_1_254 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4178047632588158428539520576) ec99905_8828_1_234

@[reducible] noncomputable def ec99905_8828_1_256 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec99905_8828_1_238

@[reducible] noncomputable def ec99905_8828_1_258 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001997640128) ec99905_8828_1_240

@[reducible] noncomputable def ec99905_8828_1_259 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_8828_1_238

@[reducible] noncomputable def ec99905_8828_1_260 :
    Nat :=
  ec99905_8828_1_191 ec99905_8828_1_74

@[reducible] noncomputable def ec99905_8828_1_261 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec99905_8828_1_238

@[reducible] noncomputable def ec99905_8828_1_262 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec99905_8828_1_238

@[reducible] noncomputable def ec99905_8828_1_263 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) ec99905_8828_1_237

@[reducible] noncomputable def ec99905_8828_1_264 :
    Nat :=
  ec99905_8828_1_192 ec99905_8828_1_74

@[reducible] noncomputable def ec99905_8828_1_265 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_8828_1_239

@[reducible] noncomputable def ec99905_8828_1_276 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4178047632588158428539520576) ec99905_8828_1_254

@[reducible] noncomputable def ec99905_8828_1_278 :
    Nat :=
  ec99905_8828_1_192 ec99905_8828_1_119

@[reducible] noncomputable def ec99905_8828_1_281 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) ec99905_8828_1_263

@[reducible] noncomputable def ec99905_8828_1_282 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) ec99905_8828_1_249

@[reducible] noncomputable def ec99905_8828_1_284 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001997640128) ec99905_8828_1_258

@[reducible] noncomputable def ec99905_8828_1_285 :
    Nat :=
  ec99905_8828_1_191 ec99905_8828_1_119

@[reducible] noncomputable def ec99905_8828_1_287 :
    Nat :=
  Nat.add ec99905_8828_1_146 ec99905_8828_1_167

@[reducible] noncomputable def ec99905_8828_1_288 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 55340232221128654847)) ec99905_8828_1_265

@[reducible] noncomputable def ec99905_8828_1_292 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4178047632588158428539520576) ec99905_8828_1_276

@[reducible] noncomputable def ec99905_8828_1_293 :
    Nat :=
  ec99905_8828_1_192 ec99905_8828_1_152

@[reducible] noncomputable def ec99905_8828_1_294 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) ec99905_8828_1_281

@[reducible] noncomputable def ec99905_8828_1_295 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001997640128) ec99905_8828_1_284

@[reducible] noncomputable def ec99905_8828_1_298 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) ec99905_8828_1_282

@[reducible] noncomputable def ec99905_8828_1_299 :
    Nat :=
  Nat.add ec99905_8828_1_183 ec99905_8828_1_150

@[reducible] noncomputable def ec99905_8828_1_300 :
    Nat :=
  ec99905_8828_1_191 ec99905_8828_1_152

@[reducible] noncomputable def ec99905_8828_1_301 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999)) ec99905_8828_1_287

@[reducible] noncomputable def ec99905_8828_1_305 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001997640128) ec99905_8828_1_295

@[reducible] noncomputable def ec99905_8828_1_306 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) ec99905_8828_1_294

@[reducible] noncomputable def ec99905_8828_1_307 :
    Nat :=
  Nat.add ec99905_8828_1_122 ec99905_8828_1_218

@[reducible] noncomputable def ec99905_8828_1_308 :
    Nat :=
  ec99905_8828_1_192 ec99905_8828_1_168

@[reducible] noncomputable def ec99905_8828_1_309 :
    Nat :=
  ec99905_8828_1_191 ec99905_8828_1_168

@[reducible] noncomputable def ec99905_8828_1_310 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4178047632588158428539520576) ec99905_8828_1_292

@[reducible] noncomputable def ec99905_8828_1_311 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) ec99905_8828_1_298

@[reducible] noncomputable def ec99905_8828_1_317 :
    Nat :=
  Nat.add ec99905_8828_1_169 ec99905_8828_1_203

@[reducible] noncomputable def ec99905_8828_1_319 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) ec99905_8828_1_311

@[reducible] noncomputable def ec99905_8828_1_320 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4178047632588158428539520576) ec99905_8828_1_310

@[reducible] noncomputable def ec99905_8828_1_321 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001997640128) ec99905_8828_1_305

@[reducible] noncomputable def ec99905_8828_1_322 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) ec99905_8828_1_306

@[reducible] noncomputable def ec99905_8828_1_323 :
    Nat :=
  Nat.add ec99905_8828_1_205 ec99905_8828_1_177

@[reducible] noncomputable def ec99905_8828_1_328 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_8828_1_110 ec99905_8828_1_256

@[reducible] noncomputable def ec99905_8828_1_333 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001997640128) ec99905_8828_1_321

@[reducible] noncomputable def ec99905_8828_1_334 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4178047632588158428539520576) ec99905_8828_1_320

@[reducible] noncomputable def ec99905_8828_1_338 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) ec99905_8828_1_319

@[reducible] noncomputable def ec99905_8828_1_339 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) ec99905_8828_1_322

@[reducible] noncomputable def ec99905_8828_1_342 :
    Nat :=
  ec99905_8828_1_8 ec99905_8828_1_317

@[reducible] noncomputable def ec99905_8828_1_343 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 63)) ec99905_8828_1_323

@[reducible] noncomputable def ec99905_8828_1_345 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4178047632588158428539520576) ec99905_8828_1_334

@[reducible] noncomputable def ec99905_8828_1_348 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001997640128) ec99905_8828_1_333

@[reducible] noncomputable def ec99905_8828_1_349 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) ec99905_8828_1_339

@[reducible] noncomputable def ec99905_8828_1_350 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) ec99905_8828_1_338

@[reducible] noncomputable def ec99905_8828_1_355 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) ec99905_8828_1_350

@[reducible] noncomputable def ec99905_8828_1_357 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4178047632588158428539520576) ec99905_8828_1_345

@[reducible] noncomputable def ec99905_8828_1_358 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001997640128) ec99905_8828_1_348

@[reducible] noncomputable def ec99905_8828_1_359 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) ec99905_8828_1_349

@[reducible] noncomputable def ec99905_8828_1_362 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) ec99905_8828_1_359

@[reducible] noncomputable def ec99905_8828_1_363 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) ec99905_8828_1_355

@[reducible] noncomputable def ec99905_8828_1_364 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001997640128) ec99905_8828_1_358

@[reducible] noncomputable def ec99905_8828_1_365 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4178047632588158428539520576) ec99905_8828_1_357

@[reducible] noncomputable def ec99905_8828_1_371 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4178047632588158428539520576) ec99905_8828_1_365

@[reducible] noncomputable def ec99905_8828_1_373 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001997640128) ec99905_8828_1_364

@[reducible] noncomputable def ec99905_8828_1_375 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) ec99905_8828_1_363

@[reducible] noncomputable def ec99905_8828_1_376 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) ec99905_8828_1_362

@[reducible] noncomputable def ec99905_8828_1_377 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_371

@[reducible] noncomputable def ec99905_8828_1_378 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_371

@[reducible] noncomputable def ec99905_8828_1_379 :
    Nat :=
  ec99905_8828_1_377 (nat_lit 1)

@[reducible] noncomputable def ec99905_8828_1_380 :
    Nat :=
  ec99905_8828_1_378 (nat_lit 1)

@[reducible] noncomputable def ec99905_8828_1_381 :
    Nat :=
  Nat.add ec99905_8828_1_248 ec99905_8828_1_224

@[reducible] noncomputable def ec99905_8828_1_382 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) ec99905_8828_1_376

@[reducible] noncomputable def ec99905_8828_1_383 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) ec99905_8828_1_375

@[reducible] noncomputable def ec99905_8828_1_384 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001997640128) ec99905_8828_1_373

@[reducible] noncomputable def ec99905_8828_1_389 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) ec99905_8828_1_382

@[reducible] noncomputable def ec99905_8828_1_390 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001997640128) ec99905_8828_1_384

@[reducible] noncomputable def ec99905_8828_1_391 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) ec99905_8828_1_383

@[reducible] noncomputable def ec99905_8828_1_392 :
    Nat :=
  Nat.add ec99905_8828_1_226 ec99905_8828_1_285

@[reducible] noncomputable def ec99905_8828_1_393 :
    Nat :=
  ec99905_8828_1_378 ec99905_8828_1_11

@[reducible] noncomputable def ec99905_8828_1_394 :
    Nat :=
  ec99905_8828_1_377 ec99905_8828_1_11

@[reducible] noncomputable def ec99905_8828_1_397 :
    Nat :=
  Nat.mul (nat_lit 3) ec99905_8828_1_380

@[reducible] noncomputable def ec99905_8828_1_399 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_390

@[reducible] noncomputable def ec99905_8828_1_400 :
    Nat :=
  ec99905_8828_1_21 ec99905_8828_1_381

@[reducible] noncomputable def ec99905_8828_1_401 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_390

@[reducible] noncomputable def ec99905_8828_1_403 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec99905_8828_1_393

@[reducible] noncomputable def ec99905_8828_1_404 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec99905_8828_1_394

@[reducible] noncomputable def ec99905_8828_1_405 :
    Nat :=
  Nat.add ec99905_8828_1_308 ec99905_8828_1_206

@[reducible] noncomputable def ec99905_8828_1_406 :
    Nat :=
  ec99905_8828_1_378 ec99905_8828_1_58

@[reducible] noncomputable def ec99905_8828_1_407 :
    Nat :=
  Nat.mul (nat_lit 2) ec99905_8828_1_394

@[reducible] noncomputable def ec99905_8828_1_408 :
    Nat :=
  ec99905_8828_1_399 (nat_lit 1)

@[reducible] noncomputable def ec99905_8828_1_409 :
    Nat :=
  ec99905_8828_1_401 (nat_lit 1)

@[reducible] noncomputable def ec99905_8828_1_410 :
    Nat :=
  ec99905_8828_1_377 ec99905_8828_1_58

@[reducible] noncomputable def ec99905_8828_1_411 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) ec99905_8828_1_391

@[reducible] noncomputable def ec99905_8828_1_412 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) ec99905_8828_1_389

@[reducible] noncomputable def ec99905_8828_1_413 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_8828_1_394

@[reducible] noncomputable def ec99905_8828_1_418 :
    Nat :=
  ec99905_8828_1_377 ec99905_8828_1_80

@[reducible] noncomputable def ec99905_8828_1_419 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) ec99905_8828_1_411

@[reducible] noncomputable def ec99905_8828_1_420 :
    Nat :=
  ec99905_8828_1_401 ec99905_8828_1_16

@[reducible] noncomputable def ec99905_8828_1_421 :
    Nat :=
  ec99905_8828_1_399 ec99905_8828_1_16

@[reducible] noncomputable def ec99905_8828_1_422 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) ec99905_8828_1_412

@[reducible] noncomputable def ec99905_8828_1_423 :
    Nat :=
  ec99905_8828_1_378 ec99905_8828_1_80

@[reducible] noncomputable def ec99905_8828_1_424 :
    Nat :=
  Nat.add ec99905_8828_1_221 ec99905_8828_1_309

@[reducible] noncomputable def ec99905_8828_1_425 :
    Nat :=
  Nat.mul (nat_lit 3) ec99905_8828_1_409

@[reducible] noncomputable def ec99905_8828_1_426 :
    Nat :=
  ec99905_8828_1_21 ec99905_8828_1_405

@[reducible] noncomputable def ec99905_8828_1_428 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1044511908147039606644146167)) ec99905_8828_1_413

@[reducible] noncomputable def ec99905_8828_1_429 :
    Nat :=
  ec99905_8828_1_399 ec99905_8828_1_42

@[reducible] noncomputable def ec99905_8828_1_431 :
    Nat :=
  ec99905_8828_1_378 ec99905_8828_1_127

@[reducible] noncomputable def ec99905_8828_1_432 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) ec99905_8828_1_419

@[reducible] noncomputable def ec99905_8828_1_433 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec99905_8828_1_421

@[reducible] noncomputable def ec99905_8828_1_434 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_8828_1_421

@[reducible] noncomputable def ec99905_8828_1_435 :
    Nat :=
  ec99905_8828_1_401 ec99905_8828_1_42

@[reducible] noncomputable def ec99905_8828_1_436 :
    Nat :=
  Nat.add ec99905_8828_1_342 ec99905_8828_1_193

@[reducible] noncomputable def ec99905_8828_1_437 :
    Nat :=
  Nat.mul (nat_lit 8) ec99905_8828_1_423

@[reducible] noncomputable def ec99905_8828_1_438 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) ec99905_8828_1_422

@[reducible] noncomputable def ec99905_8828_1_439 :
    Nat :=
  ec99905_8828_1_377 ec99905_8828_1_127

@[reducible] noncomputable def ec99905_8828_1_440 :
    Nat :=
  Nat.mul (nat_lit 2) ec99905_8828_1_421

@[reducible] noncomputable def ec99905_8828_1_441 :
    Nat :=
  Nat.add ec99905_8828_1_264 ec99905_8828_1_300

@[reducible] noncomputable def ec99905_8828_1_442 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec99905_8828_1_420

@[reducible] noncomputable def ec99905_8828_1_444 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_432

@[reducible] noncomputable def ec99905_8828_1_445 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_432

@[reducible] noncomputable def ec99905_8828_1_447 :
    Nat :=
  ec99905_8828_1_21 ec99905_8828_1_424

@[reducible] noncomputable def ec99905_8828_1_448 :
    Nat :=
  ec99905_8828_1_399 ec99905_8828_1_89

@[reducible] noncomputable def ec99905_8828_1_449 :
    Nat :=
  ec99905_8828_1_444 (nat_lit 1)

@[reducible] noncomputable def ec99905_8828_1_450 :
    Nat :=
  Nat.add ec99905_8828_1_213 ec99905_8828_1_343

@[reducible] noncomputable def ec99905_8828_1_451 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) ec99905_8828_1_438

@[reducible] noncomputable def ec99905_8828_1_452 :
    Nat :=
  ec99905_8828_1_445 (nat_lit 1)

@[reducible] noncomputable def ec99905_8828_1_453 :
    Nat :=
  Nat.mul (nat_lit 32) ec99905_8828_1_431

@[reducible] noncomputable def ec99905_8828_1_454 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_8828_1_429

@[reducible] noncomputable def ec99905_8828_1_455 :
    Nat :=
  ec99905_8828_1_401 ec99905_8828_1_89

@[reducible] noncomputable def ec99905_8828_1_456 :
    Nat :=
  ec99905_8828_1_378 ec99905_8828_1_154

@[reducible] noncomputable def ec99905_8828_1_457 :
    Nat :=
  Nat.add ec99905_8828_1_278 ec99905_8828_1_293

@[reducible] noncomputable def ec99905_8828_1_458 :
    Nat :=
  ec99905_8828_1_377 ec99905_8828_1_154

@[reducible] noncomputable def ec99905_8828_1_459 :
    Nat :=
  Nat.mul (nat_lit 5) ec99905_8828_1_439

@[reducible] noncomputable def ec99905_8828_1_460 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_451

@[reducible] noncomputable def ec99905_8828_1_461 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_451

@[reducible] noncomputable def ec99905_8828_1_463 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 72535549176877750461398959)) ec99905_8828_1_434

@[reducible] noncomputable def ec99905_8828_1_464 :
    Nat :=
  ec99905_8828_1_401 ec99905_8828_1_129

@[reducible] noncomputable def ec99905_8828_1_465 :
    Nat :=
  ec99905_8828_1_378 ec99905_8828_1_165

@[reducible] noncomputable def ec99905_8828_1_466 :
    Nat :=
  ec99905_8828_1_444 ec99905_8828_1_20

@[reducible] noncomputable def ec99905_8828_1_467 :
    Nat :=
  ec99905_8828_1_445 ec99905_8828_1_20

@[reducible] noncomputable def ec99905_8828_1_468 :
    Nat :=
  ec99905_8828_1_399 ec99905_8828_1_129

@[reducible] noncomputable def ec99905_8828_1_469 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec99905_8828_1_449

@[reducible] noncomputable def ec99905_8828_1_470 :
    Nat :=
  Nat.mul (nat_lit 70) ec99905_8828_1_452

@[reducible] noncomputable def ec99905_8828_1_471 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec99905_8828_1_452

@[reducible] noncomputable def ec99905_8828_1_472 :
    Nat :=
  ec99905_8828_1_460 (nat_lit 1)

@[reducible] noncomputable def ec99905_8828_1_473 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_8828_1_452

@[reducible] noncomputable def ec99905_8828_1_474 :
    Nat :=
  ec99905_8828_1_461 (nat_lit 1)

@[reducible] noncomputable def ec99905_8828_1_475 :
    Nat :=
  ec99905_8828_1_377 ec99905_8828_1_165

@[reducible] noncomputable def ec99905_8828_1_477 :
    Nat → Nat :=
  Nat.add ec99905_8828_1_468

@[reducible] noncomputable def ec99905_8828_1_478 :
    Nat :=
  ec99905_8828_1_25 ec99905_8828_1_454

@[reducible] noncomputable def ec99905_8828_1_479 :
    Nat :=
  Nat.mul (nat_lit 8) ec99905_8828_1_464

@[reducible] noncomputable def ec99905_8828_1_480 :
    Nat :=
  ec99905_8828_1_399 ec99905_8828_1_143

@[reducible] noncomputable def ec99905_8828_1_481 :
    Nat :=
  ec99905_8828_1_444 ec99905_8828_1_60

@[reducible] noncomputable def ec99905_8828_1_482 :
    Nat :=
  ec99905_8828_1_461 ec99905_8828_1_15

@[reducible] noncomputable def ec99905_8828_1_483 :
    Nat :=
  Nat.mul (nat_lit 2) ec99905_8828_1_467

@[reducible] noncomputable def ec99905_8828_1_484 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec99905_8828_1_474

@[reducible] noncomputable def ec99905_8828_1_485 :
    Nat :=
  ec99905_8828_1_460 ec99905_8828_1_15

@[reducible] noncomputable def ec99905_8828_1_486 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_8828_1_474

@[reducible] noncomputable def ec99905_8828_1_487 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec99905_8828_1_472

@[reducible] noncomputable def ec99905_8828_1_488 :
    Nat :=
  ec99905_8828_1_445 ec99905_8828_1_60

@[reducible] noncomputable def ec99905_8828_1_489 :
    Nat :=
  Nat.mul (nat_lit 256) ec99905_8828_1_466

@[reducible] noncomputable def ec99905_8828_1_490 :
    Nat :=
  Nat.mul (nat_lit 70) ec99905_8828_1_474

@[reducible] noncomputable def ec99905_8828_1_491 :
    Nat :=
  ec99905_8828_1_377 ec99905_8828_1_189

@[reducible] noncomputable def ec99905_8828_1_492 :
    Nat :=
  ec99905_8828_1_378 ec99905_8828_1_189

@[reducible] noncomputable def ec99905_8828_1_493 :
    Nat :=
  ec99905_8828_1_401 ec99905_8828_1_143

@[reducible] noncomputable def ec99905_8828_1_494 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 5440166169819087212100817407)) ec99905_8828_1_473

@[reducible] noncomputable def ec99905_8828_1_495 :
    Nat :=
  ec99905_8828_1_399 ec99905_8828_1_164

@[reducible] noncomputable def ec99905_8828_1_496 :
    Nat :=
  ec99905_8828_1_401 ec99905_8828_1_164

@[reducible] noncomputable def ec99905_8828_1_498 :
    Nat :=
  ec99905_8828_1_444 ec99905_8828_1_76

@[reducible] noncomputable def ec99905_8828_1_499 :
    Nat :=
  ec99905_8828_1_377 ec99905_8828_1_199

@[reducible] noncomputable def ec99905_8828_1_500 :
    Nat :=
  Nat.mul (nat_lit 32) ec99905_8828_1_493

@[reducible] noncomputable def ec99905_8828_1_501 :
    Nat :=
  ec99905_8828_1_461 ec99905_8828_1_43

@[reducible] noncomputable def ec99905_8828_1_503 :
    Nat :=
  ec99905_8828_1_460 ec99905_8828_1_43

@[reducible] noncomputable def ec99905_8828_1_504 :
    Nat :=
  Nat.mul (nat_lit 256) ec99905_8828_1_485

@[reducible] noncomputable def ec99905_8828_1_505 :
    Nat :=
  Nat.mul (nat_lit 5) ec99905_8828_1_480

@[reducible] noncomputable def ec99905_8828_1_506 :
    Nat :=
  Nat.mul (nat_lit 18) ec99905_8828_1_492

@[reducible] noncomputable def ec99905_8828_1_507 :
    Nat :=
  Nat.mul (nat_lit 2) ec99905_8828_1_482

@[reducible] noncomputable def ec99905_8828_1_508 :
    Nat :=
  ec99905_8828_1_445 ec99905_8828_1_76

@[reducible] noncomputable def ec99905_8828_1_509 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_8828_1_488

@[reducible] noncomputable def ec99905_8828_1_510 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 7253554899241030973885457407)) ec99905_8828_1_486

@[reducible] noncomputable def ec99905_8828_1_513 :
    Nat :=
  ec99905_8828_1_399 ec99905_8828_1_185

@[reducible] noncomputable def ec99905_8828_1_514 :
    Nat :=
  ec99905_8828_1_378 ec99905_8828_1_225

@[reducible] noncomputable def ec99905_8828_1_515 :
    Nat :=
  ec99905_8828_1_401 ec99905_8828_1_185

@[reducible] noncomputable def ec99905_8828_1_517 :
    Nat :=
  ec99905_8828_1_377 ec99905_8828_1_225

@[reducible] noncomputable def ec99905_8828_1_518 :
    Nat :=
  ec99905_8828_1_445 ec99905_8828_1_123

@[reducible] noncomputable def ec99905_8828_1_519 :
    Nat :=
  ec99905_8828_1_461 ec99905_8828_1_82

@[reducible] noncomputable def ec99905_8828_1_520 :
    Nat :=
  ec99905_8828_1_444 ec99905_8828_1_123

@[reducible] noncomputable def ec99905_8828_1_521 :
    Nat :=
  ec99905_8828_1_460 ec99905_8828_1_82

@[reducible] noncomputable def ec99905_8828_1_523 :
    Nat :=
  ec99905_8828_1_3 ec99905_8828_1_509

@[reducible] noncomputable def ec99905_8828_1_525 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_8828_1_520

@[reducible] noncomputable def ec99905_8828_1_526 :
    Nat :=
  ec99905_8828_1_461 ec99905_8828_1_125

@[reducible] noncomputable def ec99905_8828_1_527 :
    Nat :=
  Nat.mul (nat_lit 595) ec99905_8828_1_519

@[reducible] noncomputable def ec99905_8828_1_528 :
    Nat :=
  ec99905_8828_1_445 ec99905_8828_1_139

@[reducible] noncomputable def ec99905_8828_1_529 :
    Nat :=
  ec99905_8828_1_444 ec99905_8828_1_139

@[reducible] noncomputable def ec99905_8828_1_530 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_8828_1_521

@[reducible] noncomputable def ec99905_8828_1_531 :
    Nat :=
  Nat.mul (nat_lit 65536) ec99905_8828_1_514

@[reducible] noncomputable def ec99905_8828_1_532 :
    Nat :=
  ec99905_8828_1_377 ec99905_8828_1_234

@[reducible] noncomputable def ec99905_8828_1_533 :
    Nat :=
  Nat.mul (nat_lit 5) ec99905_8828_1_518

@[reducible] noncomputable def ec99905_8828_1_534 :
    Nat :=
  Nat.mul (nat_lit 3) ec99905_8828_1_519

@[reducible] noncomputable def ec99905_8828_1_535 :
    Nat :=
  ec99905_8828_1_460 ec99905_8828_1_125

@[reducible] noncomputable def ec99905_8828_1_536 :
    Nat :=
  ec99905_8828_1_399 ec99905_8828_1_202

@[reducible] noncomputable def ec99905_8828_1_537 :
    Nat :=
  ec99905_8828_1_378 ec99905_8828_1_234

@[reducible] noncomputable def ec99905_8828_1_538 :
    Nat :=
  Nat.mul (nat_lit 595) ec99905_8828_1_518

@[reducible] noncomputable def ec99905_8828_1_541 :
    Nat :=
  ec99905_8828_1_378 ec99905_8828_1_254

@[reducible] noncomputable def ec99905_8828_1_542 :
    Nat :=
  ec99905_8828_1_460 ec99905_8828_1_145

@[reducible] noncomputable def ec99905_8828_1_543 :
    Nat :=
  ec99905_8828_1_461 ec99905_8828_1_145

@[reducible] noncomputable def ec99905_8828_1_544 :
    Nat :=
  Nat.mul (nat_lit 3) ec99905_8828_1_532

@[reducible] noncomputable def ec99905_8828_1_545 :
    Nat :=
  ec99905_8828_1_444 ec99905_8828_1_163

@[reducible] noncomputable def ec99905_8828_1_546 :
    Nat :=
  ec99905_8828_1_399 ec99905_8828_1_214

@[reducible] noncomputable def ec99905_8828_1_548 :
    Nat :=
  ec99905_8828_1_445 ec99905_8828_1_163

@[reducible] noncomputable def ec99905_8828_1_550 :
    Nat :=
  ec99905_8828_1_377 ec99905_8828_1_254

@[reducible] noncomputable def ec99905_8828_1_551 :
    Nat :=
  ec99905_8828_1_401 ec99905_8828_1_214

@[reducible] noncomputable def ec99905_8828_1_555 :
    Nat :=
  ec99905_8828_1_377 ec99905_8828_1_276

@[reducible] noncomputable def ec99905_8828_1_556 :
    Nat :=
  ec99905_8828_1_399 ec99905_8828_1_240

@[reducible] noncomputable def ec99905_8828_1_557 :
    Nat :=
  ec99905_8828_1_444 ec99905_8828_1_180

@[reducible] noncomputable def ec99905_8828_1_558 :
    Nat :=
  ec99905_8828_1_401 ec99905_8828_1_240

@[reducible] noncomputable def ec99905_8828_1_559 :
    Nat :=
  ec99905_8828_1_461 ec99905_8828_1_162

@[reducible] noncomputable def ec99905_8828_1_561 :
    Nat :=
  Nat.mul (nat_lit 65536) ec99905_8828_1_551

@[reducible] noncomputable def ec99905_8828_1_562 :
    Nat :=
  ec99905_8828_1_460 ec99905_8828_1_162

@[reducible] noncomputable def ec99905_8828_1_563 :
    Nat :=
  ec99905_8828_1_445 ec99905_8828_1_180

@[reducible] noncomputable def ec99905_8828_1_564 :
    Nat :=
  ec99905_8828_1_378 ec99905_8828_1_276

@[reducible] noncomputable def ec99905_8828_1_566 :
    Nat :=
  ec99905_8828_1_399 ec99905_8828_1_258

@[reducible] noncomputable def ec99905_8828_1_567 :
    Nat :=
  ec99905_8828_1_460 ec99905_8828_1_188

@[reducible] noncomputable def ec99905_8828_1_568 :
    Nat :=
  ec99905_8828_1_445 ec99905_8828_1_207

@[reducible] noncomputable def ec99905_8828_1_569 :
    Nat :=
  ec99905_8828_1_378 ec99905_8828_1_292

@[reducible] noncomputable def ec99905_8828_1_570 :
    Nat :=
  ec99905_8828_1_401 ec99905_8828_1_258

@[reducible] noncomputable def ec99905_8828_1_571 :
    Nat :=
  ec99905_8828_1_444 ec99905_8828_1_207

@[reducible] noncomputable def ec99905_8828_1_572 :
    Nat :=
  ec99905_8828_1_377 ec99905_8828_1_292

@[reducible] noncomputable def ec99905_8828_1_573 :
    Nat :=
  ec99905_8828_1_461 ec99905_8828_1_188

@[reducible] noncomputable def ec99905_8828_1_574 :
    Nat :=
  Nat.mul (nat_lit 3) ec99905_8828_1_566

@[reducible] noncomputable def ec99905_8828_1_575 :
    Nat :=
  ec99905_8828_1_461 ec99905_8828_1_204

@[reducible] noncomputable def ec99905_8828_1_576 :
    Nat :=
  ec99905_8828_1_377 ec99905_8828_1_310

@[reducible] noncomputable def ec99905_8828_1_577 :
    Nat :=
  ec99905_8828_1_399 ec99905_8828_1_284

@[reducible] noncomputable def ec99905_8828_1_578 :
    Nat :=
  ec99905_8828_1_444 ec99905_8828_1_223

@[reducible] noncomputable def ec99905_8828_1_579 :
    Nat :=
  ec99905_8828_1_460 ec99905_8828_1_204

@[reducible] noncomputable def ec99905_8828_1_580 :
    Nat :=
  ec99905_8828_1_401 ec99905_8828_1_284

@[reducible] noncomputable def ec99905_8828_1_581 :
    Nat :=
  ec99905_8828_1_378 ec99905_8828_1_310

@[reducible] noncomputable def ec99905_8828_1_582 :
    Nat :=
  ec99905_8828_1_445 ec99905_8828_1_223

@[reducible] noncomputable def ec99905_8828_1_583 :
    Nat :=
  ec99905_8828_1_378 ec99905_8828_1_320

@[reducible] noncomputable def ec99905_8828_1_584 :
    Nat :=
  ec99905_8828_1_445 ec99905_8828_1_241

@[reducible] noncomputable def ec99905_8828_1_585 :
    Nat :=
  ec99905_8828_1_460 ec99905_8828_1_219

@[reducible] noncomputable def ec99905_8828_1_586 :
    Nat :=
  ec99905_8828_1_444 ec99905_8828_1_241

@[reducible] noncomputable def ec99905_8828_1_587 :
    Nat :=
  ec99905_8828_1_377 ec99905_8828_1_320

@[reducible] noncomputable def ec99905_8828_1_588 :
    Nat :=
  ec99905_8828_1_401 ec99905_8828_1_295

@[reducible] noncomputable def ec99905_8828_1_589 :
    Nat :=
  ec99905_8828_1_461 ec99905_8828_1_219

@[reducible] noncomputable def ec99905_8828_1_590 :
    Nat :=
  ec99905_8828_1_399 ec99905_8828_1_295

@[reducible] noncomputable def ec99905_8828_1_591 :
    Nat :=
  ec99905_8828_1_378 ec99905_8828_1_334

@[reducible] noncomputable def ec99905_8828_1_592 :
    Nat :=
  ec99905_8828_1_399 ec99905_8828_1_305

@[reducible] noncomputable def ec99905_8828_1_593 :
    Nat :=
  ec99905_8828_1_461 ec99905_8828_1_237

@[reducible] noncomputable def ec99905_8828_1_594 :
    Nat :=
  ec99905_8828_1_445 ec99905_8828_1_249

@[reducible] noncomputable def ec99905_8828_1_595 :
    Nat :=
  ec99905_8828_1_377 ec99905_8828_1_334

@[reducible] noncomputable def ec99905_8828_1_596 :
    Nat :=
  ec99905_8828_1_401 ec99905_8828_1_305

@[reducible] noncomputable def ec99905_8828_1_597 :
    Nat :=
  ec99905_8828_1_377 ec99905_8828_1_345

@[reducible] noncomputable def ec99905_8828_1_598 :
    Nat :=
  ec99905_8828_1_445 ec99905_8828_1_282

@[reducible] noncomputable def ec99905_8828_1_599 :
    Nat :=
  ec99905_8828_1_378 ec99905_8828_1_345

@[reducible] noncomputable def ec99905_8828_1_600 :
    Nat :=
  ec99905_8828_1_401 ec99905_8828_1_321

@[reducible] noncomputable def ec99905_8828_1_601 :
    Nat :=
  ec99905_8828_1_461 ec99905_8828_1_263

@[reducible] noncomputable def ec99905_8828_1_602 :
    Nat :=
  ec99905_8828_1_399 ec99905_8828_1_321

@[reducible] noncomputable def ec99905_8828_1_603 :
    Nat :=
  ec99905_8828_1_460 ec99905_8828_1_263

@[reducible] noncomputable def ec99905_8828_1_604 :
    Nat :=
  ec99905_8828_1_444 ec99905_8828_1_282

@[reducible] noncomputable def ec99905_8828_1_605 :
    Nat :=
  Nat.add ec99905_8828_1_457 ec99905_8828_1_260

@[reducible] noncomputable def ec99905_8828_1_607 :
    Nat :=
  ec99905_8828_1_460 ec99905_8828_1_281

@[reducible] noncomputable def ec99905_8828_1_608 :
    Nat :=
  Nat.add ec99905_8828_1_288 ec99905_8828_1_447

@[reducible] noncomputable def ec99905_8828_1_609 :
    Nat :=
  ec99905_8828_1_461 ec99905_8828_1_281

@[reducible] noncomputable def ec99905_8828_1_610 :
    Nat :=
  Nat.mul (nat_lit 65536) ec99905_8828_1_604

@[reducible] noncomputable def ec99905_8828_1_611 :
    Nat :=
  ec99905_8828_1_378 ec99905_8828_1_357

@[reducible] noncomputable def ec99905_8828_1_612 :
    Nat :=
  ec99905_8828_1_444 ec99905_8828_1_298

@[reducible] noncomputable def ec99905_8828_1_613 :
    Nat :=
  Nat.mul (nat_lit 65536) ec99905_8828_1_603

@[reducible] noncomputable def ec99905_8828_1_614 :
    Nat :=
  ec99905_8828_1_401 ec99905_8828_1_333

@[reducible] noncomputable def ec99905_8828_1_615 :
    Nat :=
  ec99905_8828_1_399 ec99905_8828_1_333

@[reducible] noncomputable def ec99905_8828_1_616 :
    Nat :=
  ec99905_8828_1_445 ec99905_8828_1_298

@[reducible] noncomputable def ec99905_8828_1_617 :
    Nat :=
  ec99905_8828_1_377 ec99905_8828_1_357

@[reducible] noncomputable def ec99905_8828_1_618 :
    Nat :=
  ec99905_8828_1_378 ec99905_8828_1_365

@[reducible] noncomputable def ec99905_8828_1_619 :
    Nat :=
  ec99905_8828_1_377 ec99905_8828_1_365

@[reducible] noncomputable def ec99905_8828_1_620 :
    Nat :=
  ec99905_8828_1_401 ec99905_8828_1_348

@[reducible] noncomputable def ec99905_8828_1_621 :
    Nat :=
  Nat.mul (nat_lit 1000) ec99905_8828_1_607

@[reducible] noncomputable def ec99905_8828_1_622 :
    Nat :=
  ec99905_8828_1_445 ec99905_8828_1_311

@[reducible] noncomputable def ec99905_8828_1_623 :
    Nat :=
  ec99905_8828_1_460 ec99905_8828_1_294

@[reducible] noncomputable def ec99905_8828_1_624 :
    Nat :=
  ec99905_8828_1_461 ec99905_8828_1_294

@[reducible] noncomputable def ec99905_8828_1_625 :
    Nat :=
  ec99905_8828_1_399 ec99905_8828_1_348

@[reducible] noncomputable def ec99905_8828_1_626 :
    Nat :=
  ec99905_8828_1_444 ec99905_8828_1_311

@[reducible] noncomputable def ec99905_8828_1_627 :
    Nat :=
  Nat.mul (nat_lit 1000) ec99905_8828_1_612

@[reducible] noncomputable def ec99905_8828_1_628 :
    Nat :=
  ec99905_8828_1_461 ec99905_8828_1_306

@[reducible] noncomputable def ec99905_8828_1_629 :
    Nat :=
  ec99905_8828_1_401 ec99905_8828_1_358

@[reducible] noncomputable def ec99905_8828_1_630 :
    Nat :=
  ec99905_8828_1_399 ec99905_8828_1_358

@[reducible] noncomputable def ec99905_8828_1_631 :
    Nat :=
  ec99905_8828_1_444 ec99905_8828_1_319

@[reducible] noncomputable def ec99905_8828_1_632 :
    Nat :=
  ec99905_8828_1_445 ec99905_8828_1_319

@[reducible] noncomputable def ec99905_8828_1_633 :
    Nat :=
  ec99905_8828_1_460 ec99905_8828_1_306

@[reducible] noncomputable def ec99905_8828_1_635 :
    Nat :=
  ec99905_8828_1_399 ec99905_8828_1_364

@[reducible] noncomputable def ec99905_8828_1_636 :
    Nat :=
  ec99905_8828_1_444 ec99905_8828_1_338

@[reducible] noncomputable def ec99905_8828_1_637 :
    Nat :=
  ec99905_8828_1_401 ec99905_8828_1_364

@[reducible] noncomputable def ec99905_8828_1_638 :
    Nat :=
  ec99905_8828_1_445 ec99905_8828_1_338

@[reducible] noncomputable def ec99905_8828_1_639 :
    Nat :=
  ec99905_8828_1_460 ec99905_8828_1_322

@[reducible] noncomputable def ec99905_8828_1_640 :
    Nat :=
  ec99905_8828_1_461 ec99905_8828_1_322

@[reducible] noncomputable def ec99905_8828_1_643 :
    Nat :=
  ec99905_8828_1_461 ec99905_8828_1_339

@[reducible] noncomputable def ec99905_8828_1_644 :
    Nat :=
  ec99905_8828_1_399 ec99905_8828_1_373

@[reducible] noncomputable def ec99905_8828_1_645 :
    Nat :=
  ec99905_8828_1_445 ec99905_8828_1_350

@[reducible] noncomputable def ec99905_8828_1_646 :
    Nat :=
  ec99905_8828_1_444 ec99905_8828_1_350

@[reducible] noncomputable def ec99905_8828_1_647 :
    Nat :=
  ec99905_8828_1_401 ec99905_8828_1_373

@[reducible] noncomputable def ec99905_8828_1_648 :
    Nat :=
  ec99905_8828_1_460 ec99905_8828_1_339

@[reducible] noncomputable def ec99905_8828_1_650 :
    Nat :=
  ec99905_8828_1_460 ec99905_8828_1_349

@[reducible] noncomputable def ec99905_8828_1_651 :
    Nat :=
  ec99905_8828_1_444 ec99905_8828_1_355

@[reducible] noncomputable def ec99905_8828_1_652 :
    Nat :=
  ec99905_8828_1_401 ec99905_8828_1_384

@[reducible] noncomputable def ec99905_8828_1_653 :
    Nat :=
  Nat.mul (nat_lit 3) ec99905_8828_1_643

@[reducible] noncomputable def ec99905_8828_1_654 :
    Nat :=
  Nat.mul (nat_lit 10) ec99905_8828_1_646

@[reducible] noncomputable def ec99905_8828_1_655 :
    Nat :=
  ec99905_8828_1_399 ec99905_8828_1_384

@[reducible] noncomputable def ec99905_8828_1_656 :
    Nat :=
  ec99905_8828_1_461 ec99905_8828_1_349

@[reducible] noncomputable def ec99905_8828_1_657 :
    Nat :=
  Nat.mul (nat_lit 10) ec99905_8828_1_648

@[reducible] noncomputable def ec99905_8828_1_658 :
    Nat :=
  ec99905_8828_1_445 ec99905_8828_1_355

@[reducible] noncomputable def ec99905_8828_1_659 :
    Nat :=
  ec99905_8828_1_445 ec99905_8828_1_363

@[reducible] noncomputable def ec99905_8828_1_660 :
    Nat :=
  ec99905_8828_1_444 ec99905_8828_1_363

@[reducible] noncomputable def ec99905_8828_1_661 :
    Nat :=
  ec99905_8828_1_460 ec99905_8828_1_359

@[reducible] noncomputable def ec99905_8828_1_663 :
    Nat :=
  ec99905_8828_1_461 ec99905_8828_1_359

@[reducible] noncomputable def ec99905_8828_1_665 :
    Nat :=
  ec99905_8828_1_461 ec99905_8828_1_362

@[reducible] noncomputable def ec99905_8828_1_668 :
    Nat :=
  ec99905_8828_1_460 ec99905_8828_1_362

@[reducible] noncomputable def ec99905_8828_1_669 :
    Nat :=
  ec99905_8828_1_445 ec99905_8828_1_375

@[reducible] noncomputable def ec99905_8828_1_670 :
    Nat :=
  ec99905_8828_1_444 ec99905_8828_1_375

@[reducible] noncomputable def ec99905_8828_1_671 :
    Nat :=
  ec99905_8828_1_460 ec99905_8828_1_376

@[reducible] noncomputable def ec99905_8828_1_672 :
    Nat :=
  ec99905_8828_1_461 ec99905_8828_1_376

@[reducible] noncomputable def ec99905_8828_1_673 :
    Nat :=
  ec99905_8828_1_445 ec99905_8828_1_383

@[reducible] noncomputable def ec99905_8828_1_674 :
    Nat :=
  Nat.add ec99905_8828_1_406 ec99905_8828_1_407

@[reducible] noncomputable def ec99905_8828_1_675 :
    Nat :=
  ec99905_8828_1_444 ec99905_8828_1_383

@[reducible] noncomputable def ec99905_8828_1_676 :
    Nat :=
  Nat.add ec99905_8828_1_392 ec99905_8828_1_426

@[reducible] noncomputable def ec99905_8828_1_677 :
    Nat :=
  ec99905_8828_1_445 ec99905_8828_1_391

@[reducible] noncomputable def ec99905_8828_1_681 :
    Nat :=
  ec99905_8828_1_461 ec99905_8828_1_382

@[reducible] noncomputable def ec99905_8828_1_683 :
    Nat :=
  ec99905_8828_1_460 ec99905_8828_1_382

@[reducible] noncomputable def ec99905_8828_1_684 :
    Nat :=
  ec99905_8828_1_444 ec99905_8828_1_391

@[reducible] noncomputable def ec99905_8828_1_693 :
    Nat :=
  ec99905_8828_1_26 ec99905_8828_1_674

@[reducible] noncomputable def ec99905_8828_1_696 :
    Nat :=
  ec99905_8828_1_460 ec99905_8828_1_389

@[reducible] noncomputable def ec99905_8828_1_697 :
    Nat :=
  ec99905_8828_1_444 ec99905_8828_1_411

@[reducible] noncomputable def ec99905_8828_1_698 :
    Nat :=
  ec99905_8828_1_461 ec99905_8828_1_389

@[reducible] noncomputable def ec99905_8828_1_699 :
    Nat :=
  ec99905_8828_1_445 ec99905_8828_1_411

@[reducible] noncomputable def ec99905_8828_1_700 :
    Nat :=
  Nat.mul (nat_lit 1) ec99905_8828_1_699

@[reducible] noncomputable def ec99905_8828_1_701 :
    Nat :=
  Nat.mul (nat_lit 3) ec99905_8828_1_699

@[reducible] noncomputable def ec99905_8828_1_702 :
    Nat :=
  ec99905_8828_1_460 ec99905_8828_1_412

@[reducible] noncomputable def ec99905_8828_1_703 :
    Nat :=
  ec99905_8828_1_445 ec99905_8828_1_419

@[reducible] noncomputable def ec99905_8828_1_704 :
    Nat :=
  ec99905_8828_1_444 ec99905_8828_1_419

@[reducible] noncomputable def ec99905_8828_1_705 :
    Nat :=
  ec99905_8828_1_461 ec99905_8828_1_412

@[reducible] noncomputable def ec99905_8828_1_706 :
    Nat :=
  ec99905_8828_1_460 ec99905_8828_1_422

@[reducible] noncomputable def ec99905_8828_1_707 :
    Nat :=
  ec99905_8828_1_461 ec99905_8828_1_422

@[reducible] noncomputable def ec99905_8828_1_708 :
    Nat :=
  Nat.add ec99905_8828_1_418 ec99905_8828_1_458

@[reducible] noncomputable def ec99905_8828_1_709 :
    Nat :=
  ec99905_8828_1_461 ec99905_8828_1_438

@[reducible] noncomputable def ec99905_8828_1_710 :
    Nat :=
  Nat.add ec99905_8828_1_455 ec99905_8828_1_440

@[reducible] noncomputable def ec99905_8828_1_711 :
    Nat :=
  ec99905_8828_1_460 ec99905_8828_1_438

@[reducible] noncomputable def ec99905_8828_1_713 :
    Nat :=
  Nat.add ec99905_8828_1_491 ec99905_8828_1_404

@[reducible] noncomputable def ec99905_8828_1_714 :
    Nat :=
  Nat.mul (nat_lit 3) ec99905_8828_1_707

@[reducible] noncomputable def ec99905_8828_1_715 :
    Nat :=
  Nat.mul (nat_lit 1) ec99905_8828_1_707

@[reducible] noncomputable def ec99905_8828_1_716 :
    Nat :=
  ec99905_8828_1_477 ec99905_8828_1_433

@[reducible] noncomputable def ec99905_8828_1_717 :
    Nat :=
  Nat.add ec99905_8828_1_397 ec99905_8828_1_517

@[reducible] noncomputable def ec99905_8828_1_718 :
    Nat :=
  ec99905_8828_1_26 ec99905_8828_1_710

@[reducible] noncomputable def ec99905_8828_1_721 :
    Nat :=
  Nat.add ec99905_8828_1_506 ec99905_8828_1_418

@[reducible] noncomputable def ec99905_8828_1_722 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 18874367)) ec99905_8828_1_717

@[reducible] noncomputable def ec99905_8828_1_726 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 15)) ec99905_8828_1_721

@[reducible] noncomputable def ec99905_8828_1_731 :
    Nat :=
  ec99905_8828_1_477 ec99905_8828_1_495

@[reducible] noncomputable def ec99905_8828_1_732 :
    Nat :=
  Nat.add ec99905_8828_1_537 ec99905_8828_1_439

@[reducible] noncomputable def ec99905_8828_1_733 :
    Nat :=
  Nat.add ec99905_8828_1_425 ec99905_8828_1_556

@[reducible] noncomputable def ec99905_8828_1_734 :
    Nat :=
  Nat.add ec99905_8828_1_572 ec99905_8828_1_410

@[reducible] noncomputable def ec99905_8828_1_735 :
    Nat :=
  Nat.add ec99905_8828_1_583 ec99905_8828_1_379

@[reducible] noncomputable def ec99905_8828_1_736 :
    Nat :=
  ec99905_8828_1_7 ec99905_8828_1_732

@[reducible] noncomputable def ec99905_8828_1_737 :
    Nat :=
  Nat.add ec99905_8828_1_525 ec99905_8828_1_470

@[reducible] noncomputable def ec99905_8828_1_738 :
    Nat :=
  Nat.add ec99905_8828_1_456 ec99905_8828_1_550

@[reducible] noncomputable def ec99905_8828_1_739 :
    Nat :=
  ec99905_8828_1_25 ec99905_8828_1_733

@[reducible] noncomputable def ec99905_8828_1_740 :
    Nat :=
  ec99905_8828_1_4 ec99905_8828_1_735

@[reducible] noncomputable def ec99905_8828_1_741 :
    Nat :=
  Nat.add ec99905_8828_1_489 ec99905_8828_1_538

@[reducible] noncomputable def ec99905_8828_1_743 :
    Nat :=
  Nat.add ec99905_8828_1_494 ec99905_8828_1_523

@[reducible] noncomputable def ec99905_8828_1_744 :
    Nat :=
  Nat.add ec99905_8828_1_469 ec99905_8828_1_548

@[reducible] noncomputable def ec99905_8828_1_745 :
    Nat :=
  Nat.add ec99905_8828_1_530 ec99905_8828_1_490

@[reducible] noncomputable def ec99905_8828_1_746 :
    Nat :=
  Nat.add ec99905_8828_1_548 ec99905_8828_1_471

@[reducible] noncomputable def ec99905_8828_1_747 :
    Nat :=
  ec99905_8828_1_26 ec99905_8828_1_738

@[reducible] noncomputable def ec99905_8828_1_748 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 5233919)) ec99905_8828_1_737

@[reducible] noncomputable def ec99905_8828_1_751 :
    Nat :=
  Nat.add ec99905_8828_1_543 ec99905_8828_1_484

@[reducible] noncomputable def ec99905_8828_1_752 :
    Nat :=
  Nat.add ec99905_8828_1_403 ec99905_8828_1_595

@[reducible] noncomputable def ec99905_8828_1_753 :
    Nat :=
  Nat.add ec99905_8828_1_504 ec99905_8828_1_527

@[reducible] noncomputable def ec99905_8828_1_754 :
    Nat :=
  Nat.add ec99905_8828_1_487 ec99905_8828_1_543

@[reducible] noncomputable def ec99905_8828_1_756 :
    Nat :=
  Nat.add ec99905_8828_1_465 ec99905_8828_1_555

@[reducible] noncomputable def ec99905_8828_1_757 :
    Nat :=
  Nat.add ec99905_8828_1_605 ec99905_8828_1_400

@[reducible] noncomputable def ec99905_8828_1_758 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9157119)) ec99905_8828_1_745

@[reducible] noncomputable def ec99905_8828_1_759 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 383999)) ec99905_8828_1_741

@[reducible] noncomputable def ec99905_8828_1_760 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 294911998)) ec99905_8828_1_744

@[reducible] noncomputable def ec99905_8828_1_761 :
    Nat :=
  Nat.add ec99905_8828_1_581 ec99905_8828_1_459

@[reducible] noncomputable def ec99905_8828_1_762 :
    Nat :=
  ec99905_8828_1_4 ec99905_8828_1_752

@[reducible] noncomputable def ec99905_8828_1_763 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 767999)) ec99905_8828_1_753

@[reducible] noncomputable def ec99905_8828_1_764 :
    Nat :=
  ec99905_8828_1_26 ec99905_8828_1_756

@[reducible] noncomputable def ec99905_8828_1_765 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 393215998)) ec99905_8828_1_754

@[reducible] noncomputable def ec99905_8828_1_766 :
    Nat :=
  Nat.add ec99905_8828_1_614 ec99905_8828_1_408

@[reducible] noncomputable def ec99905_8828_1_767 :
    Nat :=
  Nat.add ec99905_8828_1_570 ec99905_8828_1_480

@[reducible] noncomputable def ec99905_8828_1_768 :
    Nat :=
  ec99905_8828_1_26 ec99905_8828_1_761

@[reducible] noncomputable def ec99905_8828_1_769 :
    Nat :=
  Nat.add ec99905_8828_1_437 ec99905_8828_1_597

@[reducible] noncomputable def ec99905_8828_1_770 :
    Nat :=
  Nat.add ec99905_8828_1_592 ec99905_8828_1_448

@[reducible] noncomputable def ec99905_8828_1_771 :
    Nat :=
  Nat.add ec99905_8828_1_542 ec99905_8828_1_526

@[reducible] noncomputable def ec99905_8828_1_772 :
    Nat :=
  Nat.add ec99905_8828_1_545 ec99905_8828_1_528

@[reducible] noncomputable def ec99905_8828_1_773 :
    Nat :=
  ec99905_8828_1_24 ec99905_8828_1_766

@[reducible] noncomputable def ec99905_8828_1_775 :
    Nat :=
  ec99905_8828_1_7 ec99905_8828_1_767

@[reducible] noncomputable def ec99905_8828_1_776 :
    Nat :=
  Nat.add ec99905_8828_1_498 ec99905_8828_1_582

@[reducible] noncomputable def ec99905_8828_1_777 :
    Nat :=
  Nat.add ec99905_8828_1_496 ec99905_8828_1_577

@[reducible] noncomputable def ec99905_8828_1_778 :
    Nat :=
  Nat.add ec99905_8828_1_453 ec99905_8828_1_597

@[reducible] noncomputable def ec99905_8828_1_779 :
    Nat :=
  Nat.add ec99905_8828_1_499 ec99905_8828_1_576

@[reducible] noncomputable def ec99905_8828_1_780 :
    Nat :=
  Nat.add ec99905_8828_1_503 ec99905_8828_1_575

@[reducible] noncomputable def ec99905_8828_1_781 :
    Nat :=
  Nat.add ec99905_8828_1_441 ec99905_8828_1_608

@[reducible] noncomputable def ec99905_8828_1_782 :
    Nat :=
  ec99905_8828_1_21 ec99905_8828_1_769

@[reducible] noncomputable def ec99905_8828_1_783 :
    Nat :=
  ec99905_8828_1_0 ec99905_8828_1_771

@[reducible] noncomputable def ec99905_8828_1_784 :
    Nat :=
  ec99905_8828_1_10 ec99905_8828_1_772

@[reducible] noncomputable def ec99905_8828_1_786 :
    Nat :=
  Nat.add ec99905_8828_1_564 ec99905_8828_1_544

@[reducible] noncomputable def ec99905_8828_1_787 :
    Nat :=
  Nat.add ec99905_8828_1_442 ec99905_8828_1_625

@[reducible] noncomputable def ec99905_8828_1_790 :
    Nat :=
  ec99905_8828_1_3 ec99905_8828_1_776

@[reducible] noncomputable def ec99905_8828_1_792 :
    Nat :=
  ec99905_8828_1_14 ec99905_8828_1_780

@[reducible] noncomputable def ec99905_8828_1_793 :
    Nat :=
  ec99905_8828_1_26 ec99905_8828_1_777

@[reducible] noncomputable def ec99905_8828_1_794 :
    Nat :=
  Nat.add ec99905_8828_1_515 ec99905_8828_1_590

@[reducible] noncomputable def ec99905_8828_1_796 :
    Nat :=
  ec99905_8828_1_24 ec99905_8828_1_787

@[reducible] noncomputable def ec99905_8828_1_797 :
    Nat :=
  ec99905_8828_1_26 ec99905_8828_1_786

@[reducible] noncomputable def ec99905_8828_1_798 :
    Nat :=
  Nat.add ec99905_8828_1_600 ec99905_8828_1_505

@[reducible] noncomputable def ec99905_8828_1_799 :
    Nat :=
  Nat.add ec99905_8828_1_568 ec99905_8828_1_563

@[reducible] noncomputable def ec99905_8828_1_800 :
    Nat :=
  Nat.add ec99905_8828_1_573 ec99905_8828_1_559

@[reducible] noncomputable def ec99905_8828_1_801 :
    Nat :=
  Nat.add ec99905_8828_1_435 ec99905_8828_1_635

@[reducible] noncomputable def ec99905_8828_1_802 :
    Nat :=
  Nat.add ec99905_8828_1_618 ec99905_8828_1_475

@[reducible] noncomputable def ec99905_8828_1_803 :
    Nat :=
  ec99905_8828_1_26 ec99905_8828_1_794

@[reducible] noncomputable def ec99905_8828_1_805 :
    Nat :=
  ec99905_8828_1_3 ec99905_8828_1_799

@[reducible] noncomputable def ec99905_8828_1_806 :
    Nat :=
  ec99905_8828_1_14 ec99905_8828_1_800

@[reducible] noncomputable def ec99905_8828_1_807 :
    Nat :=
  ec99905_8828_1_25 ec99905_8828_1_801

@[reducible] noncomputable def ec99905_8828_1_809 :
    Nat :=
  ec99905_8828_1_26 ec99905_8828_1_802

@[reducible] noncomputable def ec99905_8828_1_811 :
    Nat :=
  ec99905_8828_1_26 ec99905_8828_1_798

@[reducible] noncomputable def ec99905_8828_1_813 :
    Nat :=
  Nat.add ec99905_8828_1_536 ec99905_8828_1_602

@[reducible] noncomputable def ec99905_8828_1_815 :
    Nat :=
  Nat.add ec99905_8828_1_479 ec99905_8828_1_630

@[reducible] noncomputable def ec99905_8828_1_817 :
    Nat :=
  Nat.add ec99905_8828_1_500 ec99905_8828_1_630

@[reducible] noncomputable def ec99905_8828_1_818 :
    Nat :=
  Nat.add ec99905_8828_1_481 ec99905_8828_1_638

@[reducible] noncomputable def ec99905_8828_1_819 :
    Nat :=
  ec99905_8828_1_21 ec99905_8828_1_815

@[reducible] noncomputable def ec99905_8828_1_820 :
    Nat :=
  Nat.add ec99905_8828_1_588 ec99905_8828_1_574

@[reducible] noncomputable def ec99905_8828_1_821 :
    Nat :=
  ec99905_8828_1_3 ec99905_8828_1_818

@[reducible] noncomputable def ec99905_8828_1_822 :
    Nat :=
  ec99905_8828_1_26 ec99905_8828_1_820

@[reducible] noncomputable def ec99905_8828_1_823 :
    Nat :=
  Nat.add ec99905_8828_1_623 ec99905_8828_1_562

@[reducible] noncomputable def ec99905_8828_1_824 :
    Nat :=
  Nat.add ec99905_8828_1_589 ec99905_8828_1_593

@[reducible] noncomputable def ec99905_8828_1_825 :
    Nat :=
  Nat.add ec99905_8828_1_591 ec99905_8828_1_587

@[reducible] noncomputable def ec99905_8828_1_826 :
    Nat :=
  Nat.add ec99905_8828_1_626 ec99905_8828_1_557

@[reducible] noncomputable def ec99905_8828_1_827 :
    Nat :=
  Nat.add ec99905_8828_1_584 ec99905_8828_1_594

@[reducible] noncomputable def ec99905_8828_1_828 :
    Nat :=
  Nat.add ec99905_8828_1_535 ec99905_8828_1_643

@[reducible] noncomputable def ec99905_8828_1_829 :
    Nat :=
  Nat.add ec99905_8828_1_529 ec99905_8828_1_645

@[reducible] noncomputable def ec99905_8828_1_830 :
    Nat :=
  Nat.add ec99905_8828_1_652 ec99905_8828_1_513

@[reducible] noncomputable def ec99905_8828_1_832 :
    Nat :=
  ec99905_8828_1_4 ec99905_8828_1_825

@[reducible] noncomputable def ec99905_8828_1_833 :
    Nat :=
  Nat.add ec99905_8828_1_558 ec99905_8828_1_637

@[reducible] noncomputable def ec99905_8828_1_834 :
    Nat :=
  ec99905_8828_1_10 ec99905_8828_1_829

@[reducible] noncomputable def ec99905_8828_1_835 :
    Nat :=
  ec99905_8828_1_26 ec99905_8828_1_830

@[reducible] noncomputable def ec99905_8828_1_836 :
    Nat :=
  ec99905_8828_1_0 ec99905_8828_1_828

@[reducible] noncomputable def ec99905_8828_1_839 :
    Nat :=
  Nat.add ec99905_8828_1_700 ec99905_8828_1_467

@[reducible] noncomputable def ec99905_8828_1_841 :
    Nat :=
  Nat.add ec99905_8828_1_621 ec99905_8828_1_601

@[reducible] noncomputable def ec99905_8828_1_842 :
    Nat :=
  Nat.add ec99905_8828_1_704 ec99905_8828_1_483

@[reducible] noncomputable def ec99905_8828_1_843 :
    Nat :=
  Nat.add ec99905_8828_1_627 ec99905_8828_1_598

@[reducible] noncomputable def ec99905_8828_1_844 :
    Nat :=
  Nat.add ec99905_8828_1_697 ec99905_8828_1_518

@[reducible] noncomputable def ec99905_8828_1_845 :
    Nat :=
  Nat.add ec99905_8828_1_620 ec99905_8828_1_615

@[reducible] noncomputable def ec99905_8828_1_846 :
    Nat :=
  Nat.add ec99905_8828_1_617 ec99905_8828_1_619

@[reducible] noncomputable def ec99905_8828_1_847 :
    Nat :=
  ec99905_8828_1_5 ec99905_8828_1_841

@[reducible] noncomputable def ec99905_8828_1_848 :
    Nat :=
  ec99905_8828_1_3 ec99905_8828_1_842

@[reducible] noncomputable def ec99905_8828_1_849 :
    Nat :=
  ec99905_8828_1_5 ec99905_8828_1_843

@[reducible] noncomputable def ec99905_8828_1_850 :
    Nat :=
  Nat.add ec99905_8828_1_585 ec99905_8828_1_656

@[reducible] noncomputable def ec99905_8828_1_851 :
    Nat :=
  Nat.add ec99905_8828_1_586 ec99905_8828_1_658

@[reducible] noncomputable def ec99905_8828_1_852 :
    Nat :=
  Nat.add ec99905_8828_1_715 ec99905_8828_1_482

@[reducible] noncomputable def ec99905_8828_1_853 :
    Nat :=
  ec99905_8828_1_24 ec99905_8828_1_845

@[reducible] noncomputable def ec99905_8828_1_854 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 131071999)) ec99905_8828_1_844

@[reducible] noncomputable def ec99905_8828_1_855 :
    Nat :=
  Nat.add ec99905_8828_1_706 ec99905_8828_1_519

@[reducible] noncomputable def ec99905_8828_1_856 :
    Nat :=
  Nat.add ec99905_8828_1_711 ec99905_8828_1_507

@[reducible] noncomputable def ec99905_8828_1_858 :
    Nat :=
  ec99905_8828_1_14 ec99905_8828_1_850

@[reducible] noncomputable def ec99905_8828_1_859 :
    Nat :=
  ec99905_8828_1_3 ec99905_8828_1_851

@[reducible] noncomputable def ec99905_8828_1_860 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 262143999)) ec99905_8828_1_855

@[reducible] noncomputable def ec99905_8828_1_861 :
    Nat :=
  ec99905_8828_1_14 ec99905_8828_1_856

@[reducible] noncomputable def ec99905_8828_1_862 :
    Nat :=
  Nat.add ec99905_8828_1_531 ec99905_8828_1_713

@[reducible] noncomputable def ec99905_8828_1_863 :
    Nat :=
  Nat.add ec99905_8828_1_633 ec99905_8828_1_639

@[reducible] noncomputable def ec99905_8828_1_864 :
    Nat :=
  Nat.add ec99905_8828_1_631 ec99905_8828_1_636

@[reducible] noncomputable def ec99905_8828_1_865 :
    Nat :=
  Nat.add ec99905_8828_1_736 ec99905_8828_1_428

@[reducible] noncomputable def ec99905_8828_1_866 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 287)) ec99905_8828_1_862

@[reducible] noncomputable def ec99905_8828_1_867 :
    Nat :=
  Nat.add ec99905_8828_1_657 ec99905_8828_1_628

@[reducible] noncomputable def ec99905_8828_1_868 :
    Nat :=
  Nat.add ec99905_8828_1_654 ec99905_8828_1_632

@[reducible] noncomputable def ec99905_8828_1_871 :
    Nat :=
  Nat.add ec99905_8828_1_675 ec99905_8828_1_616

@[reducible] noncomputable def ec99905_8828_1_872 :
    Nat :=
  Nat.add ec99905_8828_1_561 ec99905_8828_1_716

@[reducible] noncomputable def ec99905_8828_1_874 :
    Nat :=
  ec99905_8828_1_14 ec99905_8828_1_867

@[reducible] noncomputable def ec99905_8828_1_875 :
    Nat :=
  ec99905_8828_1_3 ec99905_8828_1_868

@[reducible] noncomputable def ec99905_8828_1_876 :
    Nat :=
  Nat.add ec99905_8828_1_644 ec99905_8828_1_655

@[reducible] noncomputable def ec99905_8828_1_878 :
    Nat :=
  ec99905_8828_1_3 ec99905_8828_1_871

@[reducible] noncomputable def ec99905_8828_1_879 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 19)) ec99905_8828_1_872

@[reducible] noncomputable def ec99905_8828_1_880 :
    Nat :=
  Nat.add ec99905_8828_1_665 ec99905_8828_1_640

@[reducible] noncomputable def ec99905_8828_1_881 :
    Nat :=
  Nat.add ec99905_8828_1_696 ec99905_8828_1_609

@[reducible] noncomputable def ec99905_8828_1_883 :
    Nat :=
  Nat.add ec99905_8828_1_645 ec99905_8828_1_669

@[reducible] noncomputable def ec99905_8828_1_884 :
    Nat :=
  Nat.add ec99905_8828_1_651 ec99905_8828_1_659

@[reducible] noncomputable def ec99905_8828_1_886 :
    Nat :=
  ec99905_8828_1_14 ec99905_8828_1_881

@[reducible] noncomputable def ec99905_8828_1_887 :
    Nat :=
  Nat.add ec99905_8828_1_541 ec99905_8828_1_734

@[reducible] noncomputable def ec99905_8828_1_888 :
    Nat :=
  Nat.add ec99905_8828_1_668 ec99905_8828_1_653

@[reducible] noncomputable def ec99905_8828_1_889 :
    Nat :=
  Nat.add ec99905_8828_1_611 ec99905_8828_1_708

@[reducible] noncomputable def ec99905_8828_1_890 :
    Nat :=
  ec99905_8828_1_3 ec99905_8828_1_884

@[reducible] noncomputable def ec99905_8828_1_892 :
    Nat :=
  Nat.add ec99905_8828_1_510 ec99905_8828_1_758

@[reducible] noncomputable def ec99905_8828_1_893 :
    Nat :=
  Nat.add ec99905_8828_1_775 ec99905_8828_1_463

@[reducible] noncomputable def ec99905_8828_1_894 :
    Nat :=
  Nat.add ec99905_8828_1_650 ec99905_8828_1_672

@[reducible] noncomputable def ec99905_8828_1_895 :
    Nat :=
  Nat.add ec99905_8828_1_643 ec99905_8828_1_681

@[reducible] noncomputable def ec99905_8828_1_896 :
    Nat :=
  ec99905_8828_1_26 ec99905_8828_1_889

@[reducible] noncomputable def ec99905_8828_1_897 :
    Nat :=
  ec99905_8828_1_14 ec99905_8828_1_888

@[reducible] noncomputable def ec99905_8828_1_898 :
    Nat :=
  ec99905_8828_1_26 ec99905_8828_1_887

@[reducible] noncomputable def ec99905_8828_1_899 :
    Nat :=
  ec99905_8828_1_14 ec99905_8828_1_894

@[reducible] noncomputable def ec99905_8828_1_900 :
    Nat :=
  Nat.add ec99905_8828_1_673 ec99905_8828_1_677

@[reducible] noncomputable def ec99905_8828_1_903 :
    Nat :=
  Nat.add ec99905_8828_1_698 ec99905_8828_1_705

@[reducible] noncomputable def ec99905_8828_1_904 :
    Nat :=
  Nat.add ec99905_8828_1_580 ec99905_8828_1_770

@[reducible] noncomputable def ec99905_8828_1_905 :
    Nat :=
  Nat.add ec99905_8828_1_610 ec99905_8828_1_746

@[reducible] noncomputable def ec99905_8828_1_906 :
    Nat :=
  Nat.add ec99905_8828_1_569 ec99905_8828_1_779

@[reducible] noncomputable def ec99905_8828_1_907 :
    Nat :=
  Nat.add ec99905_8828_1_647 ec99905_8828_1_731

@[reducible] noncomputable def ec99905_8828_1_908 :
    Nat :=
  Nat.add ec99905_8828_1_701 ec99905_8828_1_703

@[reducible] noncomputable def ec99905_8828_1_909 :
    Nat :=
  Nat.add ec99905_8828_1_613 ec99905_8828_1_751

@[reducible] noncomputable def ec99905_8828_1_910 :
    Nat :=
  ec99905_8828_1_26 ec99905_8828_1_904

@[reducible] noncomputable def ec99905_8828_1_911 :
    Nat :=
  ec99905_8828_1_26 ec99905_8828_1_906

@[reducible] noncomputable def ec99905_8828_1_913 :
    Nat :=
  ec99905_8828_1_26 ec99905_8828_1_907

@[reducible] noncomputable def ec99905_8828_1_914 :
    Nat :=
  Nat.add ec99905_8828_1_826 ec99905_8828_1_508

@[reducible] noncomputable def ec99905_8828_1_915 :
    Nat :=
  Nat.add ec99905_8828_1_823 ec99905_8828_1_501

@[reducible] noncomputable def ec99905_8828_1_926 :
    Nat :=
  Nat.add ec99905_8828_1_714 ec99905_8828_1_709

@[reducible] noncomputable def ec99905_8828_1_928 :
    Nat :=
  ec99905_8828_1_3 ec99905_8828_1_914

@[reducible] noncomputable def ec99905_8828_1_929 :
    Nat :=
  ec99905_8828_1_14 ec99905_8828_1_915

@[reducible] noncomputable def ec99905_8828_1_933 :
    Nat :=
  Nat.add ec99905_8828_1_596 ec99905_8828_1_813

@[reducible] noncomputable def ec99905_8828_1_934 :
    Nat :=
  Nat.add ec99905_8828_1_833 ec99905_8828_1_546

@[reducible] noncomputable def ec99905_8828_1_935 :
    Nat :=
  ec99905_8828_1_26 ec99905_8828_1_933

@[reducible] noncomputable def ec99905_8828_1_936 :
    Nat :=
  Nat.add ec99905_8828_1_676 ec99905_8828_1_757

@[reducible] noncomputable def ec99905_8828_1_937 :
    Nat :=
  Nat.add ec99905_8828_1_579 ec99905_8828_1_824

@[reducible] noncomputable def ec99905_8828_1_938 :
    Nat :=
  Nat.add ec99905_8828_1_578 ec99905_8828_1_827

@[reducible] noncomputable def ec99905_8828_1_939 :
    Nat :=
  ec99905_8828_1_25 ec99905_8828_1_934

@[reducible] noncomputable def ec99905_8828_1_940 :
    Nat :=
  ec99905_8828_1_3 ec99905_8828_1_938

@[reducible] noncomputable def ec99905_8828_1_941 :
    Nat :=
  ec99905_8828_1_14 ec99905_8828_1_937

@[reducible] noncomputable def ec99905_8828_1_942 :
    Nat :=
  Nat.add ec99905_8828_1_571 ec99905_8828_1_839

@[reducible] noncomputable def ec99905_8828_1_943 :
    Nat :=
  ec99905_8828_1_3 ec99905_8828_1_942

@[reducible] noncomputable def ec99905_8828_1_944 :
    Nat :=
  Nat.add ec99905_8828_1_567 ec99905_8828_1_852

@[reducible] noncomputable def ec99905_8828_1_946 :
    Nat :=
  ec99905_8828_1_14 ec99905_8828_1_944

@[reducible] noncomputable def ec99905_8828_1_947 :
    Nat :=
  Nat.add ec99905_8828_1_764 ec99905_8828_1_722

@[reducible] noncomputable def ec99905_8828_1_949 :
    Nat :=
  Nat.add ec99905_8828_1_599 ec99905_8828_1_846

@[reducible] noncomputable def ec99905_8828_1_951 :
    Nat :=
  ec99905_8828_1_26 ec99905_8828_1_949

@[reducible] noncomputable def ec99905_8828_1_952 :
    Nat :=
  Nat.add ec99905_8828_1_778 ec99905_8828_1_726

@[reducible] noncomputable def ec99905_8828_1_953 :
    Nat :=
  Nat.add ec99905_8828_1_768 ec99905_8828_1_740

@[reducible] noncomputable def ec99905_8828_1_954 :
    Nat :=
  Nat.add ec99905_8828_1_863 ec99905_8828_1_624

@[reducible] noncomputable def ec99905_8828_1_955 :
    Nat :=
  Nat.add ec99905_8828_1_864 ec99905_8828_1_622

@[reducible] noncomputable def ec99905_8828_1_956 :
    Nat :=
  ec99905_8828_1_14 ec99905_8828_1_954

@[reducible] noncomputable def ec99905_8828_1_957 :
    Nat :=
  ec99905_8828_1_3 ec99905_8828_1_955

@[reducible] noncomputable def ec99905_8828_1_959 :
    Nat :=
  Nat.add ec99905_8828_1_790 ec99905_8828_1_760

@[reducible] noncomputable def ec99905_8828_1_960 :
    Nat :=
  Nat.add ec99905_8828_1_803 ec99905_8828_1_739

@[reducible] noncomputable def ec99905_8828_1_961 :
    Nat :=
  Nat.add ec99905_8828_1_792 ec99905_8828_1_765

@[reducible] noncomputable def ec99905_8828_1_963 :
    Nat :=
  Nat.add ec99905_8828_1_629 ec99905_8828_1_876

@[reducible] noncomputable def ec99905_8828_1_965 :
    Nat :=
  ec99905_8828_1_26 ec99905_8828_1_963

@[reducible] noncomputable def ec99905_8828_1_966 :
    Nat :=
  Nat.add ec99905_8828_1_661 ec99905_8828_1_880

@[reducible] noncomputable def ec99905_8828_1_967 :
    Nat :=
  Nat.add ec99905_8828_1_811 ec99905_8828_1_773

@[reducible] noncomputable def ec99905_8828_1_968 :
    Nat :=
  Nat.add ec99905_8828_1_718 ec99905_8828_1_853

@[reducible] noncomputable def ec99905_8828_1_969 :
    Nat :=
  Nat.add ec99905_8828_1_660 ec99905_8828_1_883

@[reducible] noncomputable def ec99905_8828_1_970 :
    Nat :=
  ec99905_8828_1_14 ec99905_8828_1_966

@[reducible] noncomputable def ec99905_8828_1_971 :
    Nat :=
  ec99905_8828_1_3 ec99905_8828_1_969

@[reducible] noncomputable def ec99905_8828_1_974 :
    Nat :=
  Nat.add ec99905_8828_1_671 ec99905_8828_1_895

@[reducible] noncomputable def ec99905_8828_1_975 :
    Nat :=
  ec99905_8828_1_14 ec99905_8828_1_974

@[reducible] noncomputable def ec99905_8828_1_976 :
    Nat :=
  Nat.add ec99905_8828_1_670 ec99905_8828_1_900

@[reducible] noncomputable def ec99905_8828_1_977 :
    Nat :=
  Nat.add ec99905_8828_1_819 ec99905_8828_1_817

@[reducible] noncomputable def ec99905_8828_1_979 :
    Nat :=
  ec99905_8828_1_3 ec99905_8828_1_976

@[reducible] noncomputable def ec99905_8828_1_980 :
    Nat :=
  Nat.add ec99905_8828_1_784 ec99905_8828_1_849

@[reducible] noncomputable def ec99905_8828_1_981 :
    Nat :=
  Nat.add ec99905_8828_1_866 ec99905_8828_1_762

@[reducible] noncomputable def ec99905_8828_1_982 :
    Nat :=
  Nat.add ec99905_8828_1_683 ec99905_8828_1_903

@[reducible] noncomputable def ec99905_8828_1_983 :
    Nat :=
  Nat.add ec99905_8828_1_878 ec99905_8828_1_743

@[reducible] noncomputable def ec99905_8828_1_984 :
    Nat :=
  Nat.add ec99905_8828_1_684 ec99905_8828_1_908

@[reducible] noncomputable def ec99905_8828_1_985 :
    Nat :=
  ec99905_8828_1_14 ec99905_8828_1_982

@[reducible] noncomputable def ec99905_8828_1_986 :
    Nat :=
  ec99905_8828_1_3 ec99905_8828_1_984

@[reducible] noncomputable def ec99905_8828_1_988 :
    Nat :=
  Nat.add ec99905_8828_1_702 ec99905_8828_1_926

@[reducible] noncomputable def ec99905_8828_1_989 :
    Nat :=
  ec99905_8828_1_14 ec99905_8828_1_988

@[reducible] noncomputable def ec99905_8828_1_991 :
    Nat :=
  Nat.add ec99905_8828_1_898 ec99905_8828_1_797

@[reducible] noncomputable def ec99905_8828_1_995 :
    Nat :=
  Nat.add ec99905_8828_1_896 ec99905_8828_1_809

@[reducible] noncomputable def ec99905_8828_1_996 :
    Nat :=
  Nat.add ec99905_8828_1_854 ec99905_8828_1_848

@[reducible] noncomputable def ec99905_8828_1_997 :
    Nat :=
  Nat.add ec99905_8828_1_847 ec99905_8828_1_858

@[reducible] noncomputable def ec99905_8828_1_998 :
    Nat :=
  Nat.add ec99905_8828_1_478 ec99905_8828_1_968

@[reducible] noncomputable def ec99905_8828_1_999 :
    Nat :=
  Nat.add ec99905_8828_1_860 ec99905_8828_1_861

@[reducible] noncomputable def ec99905_8828_1_1000 :
    Nat :=
  Nat.add ec99905_8828_1_821 ec99905_8828_1_905

@[reducible] noncomputable def ec99905_8828_1_1001 :
    Nat :=
  Nat.add ec99905_8828_1_910 ec99905_8828_1_822

@[reducible] noncomputable def ec99905_8828_1_1003 :
    Nat :=
  Nat.add ec99905_8828_1_747 ec99905_8828_1_947

@[reducible] noncomputable def ec99905_8828_1_1004 :
    Nat :=
  Nat.add ec99905_8828_1_875 ec99905_8828_1_890

@[reducible] noncomputable def ec99905_8828_1_1005 :
    Nat :=
  Nat.add ec99905_8828_1_913 ec99905_8828_1_835

@[reducible] noncomputable def ec99905_8828_1_1007 :
    Nat :=
  Nat.add ec99905_8828_1_805 ec99905_8828_1_943

@[reducible] noncomputable def ec99905_8828_1_1008 :
    Nat :=
  Nat.add ec99905_8828_1_897 ec99905_8828_1_899

@[reducible] noncomputable def ec99905_8828_1_1009 :
    Nat :=
  Nat.add ec99905_8828_1_806 ec99905_8828_1_946

@[reducible] noncomputable def ec99905_8828_1_1010 :
    Nat :=
  Nat.add ec99905_8828_1_782 ec99905_8828_1_952

@[reducible] noncomputable def ec99905_8828_1_1011 :
    Nat :=
  Nat.add ec99905_8828_1_909 ec99905_8828_1_892

@[reducible] noncomputable def ec99905_8828_1_1012 :
    Nat :=
  Nat.add ec99905_8828_1_793 ec99905_8828_1_960

@[reducible] noncomputable def ec99905_8828_1_1013 :
    Nat :=
  Nat.add ec99905_8828_1_832 ec99905_8828_1_951

@[reducible] noncomputable def ec99905_8828_1_1015 :
    Nat :=
  Nat.add ec99905_8828_1_939 ec99905_8828_1_879

@[reducible] noncomputable def ec99905_8828_1_1016 :
    Nat :=
  Nat.add ec99905_8828_1_748 ec99905_8828_1_980

@[reducible] noncomputable def ec99905_8828_1_1018 :
    Nat :=
  Nat.add ec99905_8828_1_796 ec99905_8828_1_977

@[reducible] noncomputable def ec99905_8828_1_1021 :
    Nat :=
  Nat.add ec99905_8828_1_941 ec99905_8828_1_929

@[reducible] noncomputable def ec99905_8828_1_1022 :
    Nat :=
  Nat.add ec99905_8828_1_940 ec99905_8828_1_928

@[reducible] noncomputable def ec99905_8828_1_1023 :
    Nat :=
  Nat.add ec99905_8828_1_911 ec99905_8828_1_953

@[reducible] noncomputable def ec99905_8828_1_1025 :
    Nat :=
  Nat.add ec99905_8828_1_783 ec99905_8828_1_997

@[reducible] noncomputable def ec99905_8828_1_1026 :
    Nat :=
  Nat.add ec99905_8828_1_886 ec99905_8828_1_975

@[reducible] noncomputable def ec99905_8828_1_1031 :
    Nat :=
  Nat.add ec99905_8828_1_935 ec99905_8828_1_967

@[reducible] noncomputable def ec99905_8828_1_1032 :
    Nat :=
  Nat.add ec99905_8828_1_693 ec99905_8828_1_1013

@[reducible] noncomputable def ec99905_8828_1_1033 :
    Nat :=
  Nat.add ec99905_8828_1_759 ec99905_8828_1_1007

@[reducible] noncomputable def ec99905_8828_1_1034 :
    Nat :=
  Nat.add ec99905_8828_1_834 ec99905_8828_1_1000

@[reducible] noncomputable def ec99905_8828_1_1035 :
    Nat :=
  Nat.add ec99905_8828_1_763 ec99905_8828_1_1009

@[reducible] noncomputable def ec99905_8828_1_1037 :
    Nat :=
  Nat.add ec99905_8828_1_893 ec99905_8828_1_998

@[reducible] noncomputable def ec99905_8828_1_1039 :
    Nat :=
  Nat.add ec99905_8828_1_859 ec99905_8828_1_1004

@[reducible] noncomputable def ec99905_8828_1_1040 :
    Nat :=
  Nat.add ec99905_8828_1_956 ec99905_8828_1_970

@[reducible] noncomputable def ec99905_8828_1_1042 :
    Nat :=
  Nat.add ec99905_8828_1_807 ec99905_8828_1_1015

@[reducible] noncomputable def ec99905_8828_1_1044 :
    Nat :=
  Nat.add ec99905_8828_1_979 ec99905_8828_1_957

@[reducible] noncomputable def ec99905_8828_1_1045 :
    Nat :=
  Nat.add ec99905_8828_1_874 ec99905_8828_1_1008

@[reducible] noncomputable def ec99905_8828_1_1049 :
    Nat :=
  Nat.add ec99905_8828_1_836 ec99905_8828_1_1026

@[reducible] noncomputable def ec99905_8828_1_1050 :
    Nat :=
  Nat.add ec99905_8828_1_965 ec99905_8828_1_1005

@[reducible] noncomputable def ec99905_8828_1_1051 :
    Nat :=
  Nat.add ec99905_8828_1_986 ec99905_8828_1_996

@[reducible] noncomputable def ec99905_8828_1_1056 :
    Nat :=
  Nat.add ec99905_8828_1_989 ec99905_8828_1_999

@[reducible] noncomputable def ec99905_8828_1_1057 :
    Nat :=
  Nat.add ec99905_8828_1_865 ec99905_8828_1_1032

@[reducible] noncomputable def ec99905_8828_1_1058 :
    Nat :=
  Nat.add ec99905_8828_1_981 ec99905_8828_1_1010

@[reducible] noncomputable def ec99905_8828_1_1060 :
    Nat :=
  Nat.add ec99905_8828_1_995 ec99905_8828_1_1003

@[reducible] noncomputable def ec99905_8828_1_1061 :
    Nat :=
  Nat.add ec99905_8828_1_1022 ec99905_8828_1_959

@[reducible] noncomputable def ec99905_8828_1_1063 :
    Nat :=
  Nat.add ec99905_8828_1_1021 ec99905_8828_1_961

@[reducible] noncomputable def ec99905_8828_1_1066 :
    Nat :=
  Nat.add ec99905_8828_1_983 ec99905_8828_1_1016

@[reducible] noncomputable def ec99905_8828_1_1071 :
    Nat :=
  Nat.add ec99905_8828_1_991 ec99905_8828_1_1023

@[reducible] noncomputable def ec99905_8828_1_1073 :
    Nat :=
  Nat.add ec99905_8828_1_971 ec99905_8828_1_1044

@[reducible] noncomputable def ec99905_8828_1_1074 :
    Nat :=
  Nat.add ec99905_8828_1_985 ec99905_8828_1_1040

@[reducible] noncomputable def ec99905_8828_1_1076 :
    Nat :=
  Nat.add ec99905_8828_1_1001 ec99905_8828_1_1031

@[reducible] noncomputable def ec99905_8828_1_1077 :
    Nat :=
  Nat.add ec99905_8828_1_1011 ec99905_8828_1_1025

@[reducible] noncomputable def ec99905_8828_1_1086 :
    Nat :=
  Nat.add ec99905_8828_1_1042 ec99905_8828_1_1018

@[reducible] noncomputable def ec99905_8828_1_1090 :
    Nat :=
  Nat.add ec99905_8828_1_1033 ec99905_8828_1_1034

@[reducible] noncomputable def ec99905_8828_1_1093 :
    Nat :=
  Nat.add ec99905_8828_1_1050 ec99905_8828_1_1012

@[reducible] noncomputable def ec99905_8828_1_1097 :
    Nat :=
  Nat.add ec99905_8828_1_1035 ec99905_8828_1_1049

@[reducible] noncomputable def ec99905_8828_1_1115 :
    Nat :=
  Nat.add ec99905_8828_1_1039 ec99905_8828_1_1051

@[reducible] noncomputable def ec99905_8828_1_1119 :
    Nat :=
  Nat.add ec99905_8828_1_1045 ec99905_8828_1_1056

@[reducible] noncomputable def ec99905_8828_1_1142 :
    Nat :=
  Nat.add ec99905_8828_1_1057 ec99905_8828_1_1060

@[reducible] noncomputable def ec99905_8828_1_1148 :
    Nat :=
  Nat.add ec99905_8828_1_1071 ec99905_8828_1_1058

@[reducible] noncomputable def ec99905_8828_1_1167 :
    Nat :=
  Nat.add ec99905_8828_1_1073 ec99905_8828_1_1061

@[reducible] noncomputable def ec99905_8828_1_1169 :
    Nat :=
  Nat.add ec99905_8828_1_1074 ec99905_8828_1_1063

@[reducible] noncomputable def ec99905_8828_1_1170 :
    Nat :=
  Nat.add ec99905_8828_1_1037 ec99905_8828_1_1093

@[reducible] noncomputable def ec99905_8828_1_1193 :
    Nat :=
  Nat.add ec99905_8828_1_1076 ec99905_8828_1_1086

@[reducible] noncomputable def ec99905_8828_1_1195 :
    Nat :=
  Nat.add ec99905_8828_1_1066 ec99905_8828_1_1115

@[reducible] noncomputable def ec99905_8828_1_1196 :
    Nat :=
  Nat.add ec99905_8828_1_1077 ec99905_8828_1_1119

@[reducible] noncomputable def ec99905_8828_1_1198 :
    Nat :=
  Nat.add ec99905_8828_1_1090 ec99905_8828_1_1167

@[reducible] noncomputable def ec99905_8828_1_1199 :
    Nat :=
  Nat.add ec99905_8828_1_1097 ec99905_8828_1_1169

@[reducible] noncomputable def ec99905_9030_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)

@[reducible] noncomputable def ec99905_9030_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec99905_9030_1_4

@[reducible] noncomputable def ec99905_9030_1_24 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9030_1_19

@[reducible] noncomputable def ec99905_9030_1_25 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9030_1_19

@[reducible] noncomputable def ec99905_9030_1_26 :
    Nat :=
  ec99905_9030_1_24 (nat_lit 1)

@[reducible] noncomputable def ec99905_9030_1_33 :
    Nat :=
  ec99905_9030_1_24 ec99905_9030_1_4

@[reducible] noncomputable def ec99905_9030_1_34 :
    Nat :=
  Nat.mul (nat_lit 10) ec99905_9030_1_26

@[reducible] noncomputable def ec99905_9030_1_36 :
    Nat :=
  ec99905_9030_1_25 ec99905_9030_1_4

@[reducible] noncomputable def ec99905_9030_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5529824084718000) ec99905_9030_1_35

@[reducible] noncomputable def ec99905_9030_1_38 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_9030_1_33

@[reducible] noncomputable def ec99905_9030_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5529824084718000) ec99905_9030_1_37

@[reducible] noncomputable def ec99905_9030_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5529824084718000) ec99905_9030_1_41

@[reducible] noncomputable def ec99905_9030_1_46 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5529824084718000) ec99905_9030_1_42

@[reducible] noncomputable def ec99905_9030_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5529824084718000) ec99905_9030_1_46

@[reducible] noncomputable def ec99905_9030_1_50 :
    Nat :=
  Nat.add ec99905_9030_1_36 ec99905_9030_1_34

@[reducible] noncomputable def ec99905_9030_1_56 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5529824084718000) ec99905_9030_1_48

@[reducible] noncomputable def ec99905_9030_1_62 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5529824084718000) ec99905_9030_1_56

@[reducible] noncomputable def ec99905_9030_1_68 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5529824084718000) ec99905_9030_1_62

@[reducible] noncomputable def ec99905_9030_1_71 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5529824084718000) ec99905_9030_1_68

@[reducible] noncomputable def ec99905_9030_1_74 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5529824084718000) ec99905_9030_1_71

@[reducible] noncomputable def ec99905_9030_1_75 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5529824084718000) ec99905_9030_1_74

@[reducible] noncomputable def ec99905_9030_1_76 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5529824084718000) ec99905_9030_1_75

@[reducible] noncomputable def ec99905_9030_1_79 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5529824084718000) ec99905_9030_1_76

@[reducible] noncomputable def ec99905_9030_1_82 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5529824084718000) ec99905_9030_1_79

@[reducible] noncomputable def ec99905_9030_1_83 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5529824084718000) ec99905_9030_1_82

@[reducible] noncomputable def ec99905_9030_1_84 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9030_1_83

@[reducible] noncomputable def ec99905_9030_1_85 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9030_1_83

@[reducible] noncomputable def ec99905_9030_1_86 :
    Nat :=
  ec99905_9030_1_84 (nat_lit 1)

@[reducible] noncomputable def ec99905_9030_1_87 :
    Nat :=
  ec99905_9030_1_85 (nat_lit 1)

@[reducible] noncomputable def ec99905_9030_1_88 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec99905_9030_1_87

@[reducible] noncomputable def ec99905_9030_1_89 :
    Nat :=
  Nat.mul (nat_lit 70) ec99905_9030_1_87

@[reducible] noncomputable def ec99905_9030_1_90 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_9030_1_86

@[reducible] noncomputable def ec99905_9030_1_91 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_9030_1_87

@[reducible] noncomputable def ec99905_9030_1_92 :
    Nat :=
  ec99905_9030_1_84 ec99905_9030_1_7

@[reducible] noncomputable def ec99905_9030_1_93 :
    Nat :=
  ec99905_9030_1_85 ec99905_9030_1_7

@[reducible] noncomputable def ec99905_9030_1_94 :
    Nat :=
  ec99905_9030_1_85 ec99905_9030_1_15

@[reducible] noncomputable def ec99905_9030_1_95 :
    Nat :=
  Nat.mul (nat_lit 256) ec99905_9030_1_92

@[reducible] noncomputable def ec99905_9030_1_96 :
    Nat :=
  ec99905_9030_1_84 ec99905_9030_1_15

@[reducible] noncomputable def ec99905_9030_1_97 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1341962531575629)) ec99905_9030_1_91

@[reducible] noncomputable def ec99905_9030_1_98 :
    Nat :=
  ec99905_9030_1_85 ec99905_9030_1_27

@[reducible] noncomputable def ec99905_9030_1_99 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_9030_1_96

@[reducible] noncomputable def ec99905_9030_1_100 :
    Nat :=
  Nat.mul (nat_lit 595) ec99905_9030_1_94

@[reducible] noncomputable def ec99905_9030_1_101 :
    Nat :=
  ec99905_9030_1_84 ec99905_9030_1_27

@[reducible] noncomputable def ec99905_9030_1_103 :
    Nat :=
  ec99905_9030_1_85 ec99905_9030_1_35

@[reducible] noncomputable def ec99905_9030_1_104 :
    Nat :=
  ec99905_9030_1_84 ec99905_9030_1_35

@[reducible] noncomputable def ec99905_9030_1_105 :
    Nat :=
  ec99905_9030_1_84 ec99905_9030_1_37

@[reducible] noncomputable def ec99905_9030_1_106 :
    Nat :=
  ec99905_9030_1_85 ec99905_9030_1_37

@[reducible] noncomputable def ec99905_9030_1_107 :
    Nat :=
  ec99905_9030_1_85 ec99905_9030_1_41

@[reducible] noncomputable def ec99905_9030_1_108 :
    Nat :=
  ec99905_9030_1_84 ec99905_9030_1_41

@[reducible] noncomputable def ec99905_9030_1_109 :
    Nat :=
  ec99905_9030_1_84 ec99905_9030_1_42

@[reducible] noncomputable def ec99905_9030_1_110 :
    Nat :=
  ec99905_9030_1_85 ec99905_9030_1_42

@[reducible] noncomputable def ec99905_9030_1_111 :
    Nat :=
  ec99905_9030_1_85 ec99905_9030_1_46

@[reducible] noncomputable def ec99905_9030_1_112 :
    Nat :=
  ec99905_9030_1_84 ec99905_9030_1_46

@[reducible] noncomputable def ec99905_9030_1_113 :
    Nat :=
  ec99905_9030_1_84 ec99905_9030_1_48

@[reducible] noncomputable def ec99905_9030_1_114 :
    Nat :=
  ec99905_9030_1_85 ec99905_9030_1_48

@[reducible] noncomputable def ec99905_9030_1_116 :
    Nat :=
  ec99905_9030_1_84 ec99905_9030_1_56

@[reducible] noncomputable def ec99905_9030_1_117 :
    Nat :=
  ec99905_9030_1_85 ec99905_9030_1_56

@[reducible] noncomputable def ec99905_9030_1_120 :
    Nat :=
  ec99905_9030_1_84 ec99905_9030_1_62

@[reducible] noncomputable def ec99905_9030_1_121 :
    Nat :=
  ec99905_9030_1_85 ec99905_9030_1_62

@[reducible] noncomputable def ec99905_9030_1_122 :
    Nat :=
  Nat.mul (nat_lit 65536) ec99905_9030_1_116

@[reducible] noncomputable def ec99905_9030_1_124 :
    Nat :=
  ec99905_9030_1_85 ec99905_9030_1_68

@[reducible] noncomputable def ec99905_9030_1_125 :
    Nat :=
  ec99905_9030_1_84 ec99905_9030_1_68

@[reducible] noncomputable def ec99905_9030_1_126 :
    Nat :=
  Nat.mul (nat_lit 1000) ec99905_9030_1_120

@[reducible] noncomputable def ec99905_9030_1_128 :
    Nat :=
  ec99905_9030_1_85 ec99905_9030_1_71

@[reducible] noncomputable def ec99905_9030_1_129 :
    Nat :=
  ec99905_9030_1_84 ec99905_9030_1_71

@[reducible] noncomputable def ec99905_9030_1_130 :
    Nat :=
  ec99905_9030_1_85 ec99905_9030_1_74

@[reducible] noncomputable def ec99905_9030_1_131 :
    Nat :=
  ec99905_9030_1_84 ec99905_9030_1_74

@[reducible] noncomputable def ec99905_9030_1_132 :
    Nat :=
  Nat.mul (nat_lit 10) ec99905_9030_1_131

@[reducible] noncomputable def ec99905_9030_1_133 :
    Nat :=
  ec99905_9030_1_84 ec99905_9030_1_75

@[reducible] noncomputable def ec99905_9030_1_134 :
    Nat :=
  ec99905_9030_1_85 ec99905_9030_1_75

@[reducible] noncomputable def ec99905_9030_1_135 :
    Nat :=
  Nat.mul (nat_lit 2) ec99905_9030_1_130

@[reducible] noncomputable def ec99905_9030_1_136 :
    Nat :=
  ec99905_9030_1_84 ec99905_9030_1_76

@[reducible] noncomputable def ec99905_9030_1_137 :
    Nat :=
  ec99905_9030_1_85 ec99905_9030_1_76

@[reducible] noncomputable def ec99905_9030_1_138 :
    Nat :=
  ec99905_9030_1_84 ec99905_9030_1_79

@[reducible] noncomputable def ec99905_9030_1_139 :
    Nat :=
  ec99905_9030_1_85 ec99905_9030_1_79

@[reducible] noncomputable def ec99905_9030_1_140 :
    Nat :=
  ec99905_9030_1_84 ec99905_9030_1_82

@[reducible] noncomputable def ec99905_9030_1_141 :
    Nat :=
  ec99905_9030_1_85 ec99905_9030_1_82

@[reducible] noncomputable def ec99905_9030_1_143 :
    Nat :=
  Nat.mul (nat_lit 1) ec99905_9030_1_141

@[reducible] noncomputable def ec99905_9030_1_145 :
    Nat :=
  Nat.add ec99905_9030_1_99 ec99905_9030_1_89

@[reducible] noncomputable def ec99905_9030_1_146 :
    Nat :=
  Nat.add ec99905_9030_1_95 ec99905_9030_1_100

@[reducible] noncomputable def ec99905_9030_1_147 :
    Nat :=
  Nat.add ec99905_9030_1_90 ec99905_9030_1_103

@[reducible] noncomputable def ec99905_9030_1_148 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 850)) ec99905_9030_1_145

@[reducible] noncomputable def ec99905_9030_1_149 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 99)) ec99905_9030_1_146

@[reducible] noncomputable def ec99905_9030_1_150 :
    Nat :=
  ec99905_9030_1_2 ec99905_9030_1_147

@[reducible] noncomputable def ec99905_9030_1_151 :
    Nat :=
  Nat.add ec99905_9030_1_104 ec99905_9030_1_98

@[reducible] noncomputable def ec99905_9030_1_152 :
    Nat :=
  Nat.add ec99905_9030_1_107 ec99905_9030_1_88

@[reducible] noncomputable def ec99905_9030_1_153 :
    Nat :=
  ec99905_9030_1_2 ec99905_9030_1_151

@[reducible] noncomputable def ec99905_9030_1_155 :
    Nat :=
  Nat.add ec99905_9030_1_108 ec99905_9030_1_106

@[reducible] noncomputable def ec99905_9030_1_156 :
    Nat :=
  ec99905_9030_1_5 ec99905_9030_1_155

@[reducible] noncomputable def ec99905_9030_1_158 :
    Nat :=
  Nat.add ec99905_9030_1_101 ec99905_9030_1_121

@[reducible] noncomputable def ec99905_9030_1_163 :
    Nat :=
  ec99905_9030_1_2 ec99905_9030_1_158

@[reducible] noncomputable def ec99905_9030_1_164 :
    Nat :=
  Nat.add ec99905_9030_1_111 ec99905_9030_1_114

@[reducible] noncomputable def ec99905_9030_1_165 :
    Nat :=
  Nat.add ec99905_9030_1_105 ec99905_9030_1_130

@[reducible] noncomputable def ec99905_9030_1_167 :
    Nat :=
  Nat.add ec99905_9030_1_143 ec99905_9030_1_93

@[reducible] noncomputable def ec99905_9030_1_168 :
    Nat :=
  Nat.add ec99905_9030_1_140 ec99905_9030_1_94

@[reducible] noncomputable def ec99905_9030_1_169 :
    Nat :=
  ec99905_9030_1_5 ec99905_9030_1_165

@[reducible] noncomputable def ec99905_9030_1_170 :
    Nat :=
  ec99905_9030_1_6 ec99905_9030_1_168

@[reducible] noncomputable def ec99905_9030_1_171 :
    Nat :=
  Nat.add ec99905_9030_1_129 ec99905_9030_1_113

@[reducible] noncomputable def ec99905_9030_1_172 :
    Nat :=
  Nat.add ec99905_9030_1_133 ec99905_9030_1_110

@[reducible] noncomputable def ec99905_9030_1_173 :
    Nat :=
  Nat.add ec99905_9030_1_126 ec99905_9030_1_117

@[reducible] noncomputable def ec99905_9030_1_174 :
    Nat :=
  Nat.add ec99905_9030_1_112 ec99905_9030_1_135

@[reducible] noncomputable def ec99905_9030_1_175 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 13421772799)) ec99905_9030_1_173

@[reducible] noncomputable def ec99905_9030_1_176 :
    Nat :=
  ec99905_9030_1_6 ec99905_9030_1_172

@[reducible] noncomputable def ec99905_9030_1_177 :
    Nat :=
  ec99905_9030_1_6 ec99905_9030_1_174

@[reducible] noncomputable def ec99905_9030_1_178 :
    Nat :=
  Nat.add ec99905_9030_1_132 ec99905_9030_1_128

@[reducible] noncomputable def ec99905_9030_1_179 :
    Nat :=
  Nat.add ec99905_9030_1_125 ec99905_9030_1_136

@[reducible] noncomputable def ec99905_9030_1_180 :
    Nat :=
  ec99905_9030_1_6 ec99905_9030_1_178

@[reducible] noncomputable def ec99905_9030_1_182 :
    Nat :=
  Nat.add ec99905_9030_1_139 ec99905_9030_1_137

@[reducible] noncomputable def ec99905_9030_1_183 :
    Nat :=
  ec99905_9030_1_6 ec99905_9030_1_182

@[reducible] noncomputable def ec99905_9030_1_184 :
    Nat :=
  Nat.add ec99905_9030_1_122 ec99905_9030_1_152

@[reducible] noncomputable def ec99905_9030_1_185 :
    Nat :=
  ec99905_9030_1_5 ec99905_9030_1_184

@[reducible] noncomputable def ec99905_9030_1_186 :
    Nat :=
  Nat.add ec99905_9030_1_109 ec99905_9030_1_164

@[reducible] noncomputable def ec99905_9030_1_187 :
    Nat :=
  ec99905_9030_1_6 ec99905_9030_1_186

@[reducible] noncomputable def ec99905_9030_1_188 :
    Nat :=
  Nat.add ec99905_9030_1_176 ec99905_9030_1_97

@[reducible] noncomputable def ec99905_9030_1_190 :
    Nat :=
  Nat.add ec99905_9030_1_171 ec99905_9030_1_124

@[reducible] noncomputable def ec99905_9030_1_191 :
    Nat :=
  Nat.add ec99905_9030_1_148 ec99905_9030_1_153

@[reducible] noncomputable def ec99905_9030_1_192 :
    Nat :=
  ec99905_9030_1_6 ec99905_9030_1_190

@[reducible] noncomputable def ec99905_9030_1_193 :
    Nat :=
  Nat.add ec99905_9030_1_138 ec99905_9030_1_167

@[reducible] noncomputable def ec99905_9030_1_194 :
    Nat :=
  ec99905_9030_1_6 ec99905_9030_1_193

@[reducible] noncomputable def ec99905_9030_1_195 :
    Nat :=
  Nat.add ec99905_9030_1_156 ec99905_9030_1_150

@[reducible] noncomputable def ec99905_9030_1_196 :
    Nat :=
  Nat.add ec99905_9030_1_179 ec99905_9030_1_134

@[reducible] noncomputable def ec99905_9030_1_197 :
    Nat :=
  Nat.add ec99905_9030_1_149 ec99905_9030_1_163

@[reducible] noncomputable def ec99905_9030_1_198 :
    Nat :=
  ec99905_9030_1_6 ec99905_9030_1_196

@[reducible] noncomputable def ec99905_9030_1_200 :
    Nat :=
  Nat.add ec99905_9030_1_177 ec99905_9030_1_180

@[reducible] noncomputable def ec99905_9030_1_202 :
    Nat :=
  Nat.add ec99905_9030_1_169 ec99905_9030_1_185

@[reducible] noncomputable def ec99905_9030_1_205 :
    Nat :=
  Nat.add ec99905_9030_1_170 ec99905_9030_1_197

@[reducible] noncomputable def ec99905_9030_1_206 :
    Nat :=
  Nat.add ec99905_9030_1_183 ec99905_9030_1_194

@[reducible] noncomputable def ec99905_9030_1_208 :
    Nat :=
  Nat.add ec99905_9030_1_188 ec99905_9030_1_191

@[reducible] noncomputable def ec99905_9030_1_210 :
    Nat :=
  Nat.add ec99905_9030_1_175 ec99905_9030_1_200

@[reducible] noncomputable def ec99905_9030_1_211 :
    Nat :=
  Nat.add ec99905_9030_1_192 ec99905_9030_1_198

@[reducible] noncomputable def ec99905_9030_1_215 :
    Nat :=
  Nat.add ec99905_9030_1_187 ec99905_9030_1_211

@[reducible] noncomputable def ec99905_9030_1_216 :
    Nat :=
  Nat.add ec99905_9030_1_195 ec99905_9030_1_210

@[reducible] noncomputable def ec99905_9030_1_219 :
    Nat :=
  Nat.add ec99905_9030_1_206 ec99905_9030_1_205

@[reducible] noncomputable def ec99905_9030_1_238 :
    Nat :=
  Nat.add ec99905_9030_1_202 ec99905_9030_1_215

@[reducible] noncomputable def ec99905_9030_1_239 :
    Nat :=
  Nat.add ec99905_9030_1_208 ec99905_9030_1_216

@[reducible] noncomputable def ec99905_9030_1_240 :
    Nat :=
  Nat.add ec99905_9030_1_219 ec99905_9030_1_238

@[reducible] noncomputable def ec99905_9176_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) (nat_lit 1)

@[reducible] noncomputable def ec99905_9176_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def ec99905_9176_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 78630617100) (nat_lit 1)

@[reducible] noncomputable def ec99905_9176_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) (nat_lit 1)

@[reducible] noncomputable def ec99905_9176_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5153136117284872) (nat_lit 1)

@[reducible] noncomputable def ec99905_9176_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26214662148) (nat_lit 1)

@[reducible] noncomputable def ec99905_9176_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 78630617104) (nat_lit 1)

@[reducible] noncomputable def ec99905_9176_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123911387463680) (nat_lit 1)

@[reducible] noncomputable def ec99905_9176_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5153136121741316) (nat_lit 1)

@[reducible] noncomputable def ec99905_9176_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) ec99905_9176_1_4

@[reducible] noncomputable def ec99905_9176_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec99905_9176_1_6

@[reducible] noncomputable def ec99905_9176_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26214662148) ec99905_9176_1_12

@[reducible] noncomputable def ec99905_9176_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5153136121741316) ec99905_9176_1_18

@[reducible] noncomputable def ec99905_9176_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5153136117284872) ec99905_9176_1_11

@[reducible] noncomputable def ec99905_9176_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 78630617104) ec99905_9176_1_13

@[reducible] noncomputable def ec99905_9176_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec99905_9176_1_10

@[reducible] noncomputable def ec99905_9176_1_46 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123911387463680) ec99905_9176_1_16

@[reducible] noncomputable def ec99905_9176_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 78630617100) ec99905_9176_1_7

@[reducible] noncomputable def ec99905_9176_1_54 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9176_1_48

@[reducible] noncomputable def ec99905_9176_1_55 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9176_1_32

@[reducible] noncomputable def ec99905_9176_1_56 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9176_1_48

@[reducible] noncomputable def ec99905_9176_1_57 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9176_1_32

@[reducible] noncomputable def ec99905_9176_1_59 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_9176_1_31

@[reducible] noncomputable def ec99905_9176_1_61 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26214662148) ec99905_9176_1_37

@[reducible] noncomputable def ec99905_9176_1_62 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec99905_9176_1_45

@[reducible] noncomputable def ec99905_9176_1_63 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 78630617100) ec99905_9176_1_47

@[reducible] noncomputable def ec99905_9176_1_64 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5153136117284872) ec99905_9176_1_41

@[reducible] noncomputable def ec99905_9176_1_65 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 78630617104) ec99905_9176_1_44

@[reducible] noncomputable def ec99905_9176_1_66 :
    Nat :=
  ec99905_9176_1_56 (nat_lit 1)

@[reducible] noncomputable def ec99905_9176_1_67 :
    Nat :=
  ec99905_9176_1_57 (nat_lit 1)

@[reducible] noncomputable def ec99905_9176_1_68 :
    Nat :=
  ec99905_9176_1_54 (nat_lit 1)

@[reducible] noncomputable def ec99905_9176_1_70 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec99905_9176_1_34

@[reducible] noncomputable def ec99905_9176_1_71 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123911387463680) ec99905_9176_1_46

@[reducible] noncomputable def ec99905_9176_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5153136121741316) ec99905_9176_1_38

@[reducible] noncomputable def ec99905_9176_1_74 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9176_1_72

@[reducible] noncomputable def ec99905_9176_1_79 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9176_1_64

@[reducible] noncomputable def ec99905_9176_1_81 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9176_1_61

@[reducible] noncomputable def ec99905_9176_1_87 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9176_1_62

@[reducible] noncomputable def ec99905_9176_1_90 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9176_1_70

@[reducible] noncomputable def ec99905_9176_1_91 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9176_1_65

@[reducible] noncomputable def ec99905_9176_1_93 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9176_1_65

@[reducible] noncomputable def ec99905_9176_1_94 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9176_1_61

@[reducible] noncomputable def ec99905_9176_1_97 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9176_1_62

@[reducible] noncomputable def ec99905_9176_1_99 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9176_1_64

@[reducible] noncomputable def ec99905_9176_1_100 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9176_1_70

@[reducible] noncomputable def ec99905_9176_1_101 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9176_1_72

@[reducible] noncomputable def ec99905_9176_1_102 :
    Nat :=
  ec99905_9176_1_101 (nat_lit 1)

@[reducible] noncomputable def ec99905_9176_1_103 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 78630617100) ec99905_9176_1_63

@[reducible] noncomputable def ec99905_9176_1_105 :
    Nat :=
  Nat.mul (nat_lit 70) ec99905_9176_1_68

@[reducible] noncomputable def ec99905_9176_1_106 :
    Nat :=
  ec99905_9176_1_99 (nat_lit 1)

@[reducible] noncomputable def ec99905_9176_1_107 :
    Nat :=
  ec99905_9176_1_94 (nat_lit 1)

@[reducible] noncomputable def ec99905_9176_1_108 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec99905_9176_1_59

@[reducible] noncomputable def ec99905_9176_1_109 :
    Nat :=
  ec99905_9176_1_87 (nat_lit 1)

@[reducible] noncomputable def ec99905_9176_1_110 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123911387463680) ec99905_9176_1_71

@[reducible] noncomputable def ec99905_9176_1_112 :
    Nat :=
  ec99905_9176_1_57 ec99905_9176_1_4

@[reducible] noncomputable def ec99905_9176_1_113 :
    Nat :=
  ec99905_9176_1_79 (nat_lit 1)

@[reducible] noncomputable def ec99905_9176_1_114 :
    Nat :=
  ec99905_9176_1_97 (nat_lit 1)

@[reducible] noncomputable def ec99905_9176_1_115 :
    Nat :=
  ec99905_9176_1_55 ec99905_9176_1_4

@[reducible] noncomputable def ec99905_9176_1_116 :
    Nat :=
  ec99905_9176_1_74 (nat_lit 1)

@[reducible] noncomputable def ec99905_9176_1_117 :
    Nat :=
  ec99905_9176_1_93 (nat_lit 1)

@[reducible] noncomputable def ec99905_9176_1_118 :
    Nat :=
  ec99905_9176_1_54 ec99905_9176_1_17

@[reducible] noncomputable def ec99905_9176_1_119 :
    Nat :=
  ec99905_9176_1_90 (nat_lit 1)

@[reducible] noncomputable def ec99905_9176_1_120 :
    Nat :=
  ec99905_9176_1_91 (nat_lit 1)

@[reducible] noncomputable def ec99905_9176_1_121 :
    Nat :=
  ec99905_9176_1_56 ec99905_9176_1_17

@[reducible] noncomputable def ec99905_9176_1_122 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9176_1_108

@[reducible] noncomputable def ec99905_9176_1_125 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9176_1_103

@[reducible] noncomputable def ec99905_9176_1_127 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9176_1_103

@[reducible] noncomputable def ec99905_9176_1_128 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9176_1_108

@[reducible] noncomputable def ec99905_9176_1_130 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_9176_1_109

@[reducible] noncomputable def ec99905_9176_1_131 :
    Nat :=
  ec99905_9176_1_97 ec99905_9176_1_10

@[reducible] noncomputable def ec99905_9176_1_132 :
    Nat :=
  Nat.mul (nat_lit 19657654272) ec99905_9176_1_102

@[reducible] noncomputable def ec99905_9176_1_133 :
    Nat :=
  Nat.mul (nat_lit 6552551424) ec99905_9176_1_120

@[reducible] noncomputable def ec99905_9176_1_135 :
    Nat :=
  ec99905_9176_1_128 (nat_lit 1)

@[reducible] noncomputable def ec99905_9176_1_136 :
    Nat :=
  ec99905_9176_1_101 ec99905_9176_1_18

@[reducible] noncomputable def ec99905_9176_1_137 :
    Nat :=
  ec99905_9176_1_74 ec99905_9176_1_18

@[reducible] noncomputable def ec99905_9176_1_138 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123911387463680) ec99905_9176_1_110

@[reducible] noncomputable def ec99905_9176_1_141 :
    Nat :=
  Nat.mul (nat_lit 200) ec99905_9176_1_115

@[reducible] noncomputable def ec99905_9176_1_143 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_9176_1_106

@[reducible] noncomputable def ec99905_9176_1_144 :
    Nat :=
  ec99905_9176_1_100 ec99905_9176_1_6

@[reducible] noncomputable def ec99905_9176_1_145 :
    Nat :=
  Nat.mul (nat_lit 3) ec99905_9176_1_106

@[reducible] noncomputable def ec99905_9176_1_146 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec99905_9176_1_116

@[reducible] noncomputable def ec99905_9176_1_147 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_9176_1_112

@[reducible] noncomputable def ec99905_9176_1_148 :
    Nat :=
  ec99905_9176_1_94 ec99905_9176_1_12

@[reducible] noncomputable def ec99905_9176_1_149 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_9176_1_121

@[reducible] noncomputable def ec99905_9176_1_150 :
    Nat :=
  ec99905_9176_1_90 ec99905_9176_1_6

@[reducible] noncomputable def ec99905_9176_1_153 :
    Nat :=
  ec99905_9176_1_99 ec99905_9176_1_11

@[reducible] noncomputable def ec99905_9176_1_154 :
    Nat :=
  ec99905_9176_1_93 ec99905_9176_1_13

@[reducible] noncomputable def ec99905_9176_1_156 :
    Nat :=
  Nat.mul (nat_lit 1288284029321216) ec99905_9176_1_113

@[reducible] noncomputable def ec99905_9176_1_157 :
    Nat :=
  ec99905_9176_1_122 (nat_lit 1)

@[reducible] noncomputable def ec99905_9176_1_158 :
    Nat :=
  ec99905_9176_1_125 (nat_lit 1)

@[reducible] noncomputable def ec99905_9176_1_159 :
    Nat :=
  ec99905_9176_1_81 ec99905_9176_1_12

@[reducible] noncomputable def ec99905_9176_1_160 :
    Nat :=
  ec99905_9176_1_127 (nat_lit 1)

@[reducible] noncomputable def ec99905_9176_1_162 :
    Nat :=
  Nat.mul (nat_lit 19657654272) ec99905_9176_1_160

@[reducible] noncomputable def ec99905_9176_1_163 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec99905_9176_1_148

@[reducible] noncomputable def ec99905_9176_1_164 :
    Nat :=
  Nat.mul (nat_lit 100000) ec99905_9176_1_159

@[reducible] noncomputable def ec99905_9176_1_165 :
    Nat :=
  ec99905_9176_1_122 ec99905_9176_1_19

@[reducible] noncomputable def ec99905_9176_1_166 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_9176_1_135

@[reducible] noncomputable def ec99905_9176_1_167 :
    Nat :=
  ec99905_9176_1_74 ec99905_9176_1_38

@[reducible] noncomputable def ec99905_9176_1_168 :
    Nat :=
  Nat.mul (nat_lit 7) ec99905_9176_1_135

@[reducible] noncomputable def ec99905_9176_1_169 :
    Nat :=
  ec99905_9176_1_125 ec99905_9176_1_7

@[reducible] noncomputable def ec99905_9176_1_170 :
    Nat :=
  ec99905_9176_1_91 ec99905_9176_1_44

@[reducible] noncomputable def ec99905_9176_1_171 :
    Nat :=
  ec99905_9176_1_100 ec99905_9176_1_34

@[reducible] noncomputable def ec99905_9176_1_172 :
    Nat :=
  ec99905_9176_1_97 ec99905_9176_1_45

@[reducible] noncomputable def ec99905_9176_1_173 :
    Nat :=
  ec99905_9176_1_81 ec99905_9176_1_37

@[reducible] noncomputable def ec99905_9176_1_174 :
    Nat :=
  ec99905_9176_1_94 ec99905_9176_1_37

@[reducible] noncomputable def ec99905_9176_1_175 :
    Nat :=
  ec99905_9176_1_90 ec99905_9176_1_34

@[reducible] noncomputable def ec99905_9176_1_176 :
    Nat :=
  Nat.mul (nat_lit 65536) ec99905_9176_1_136

@[reducible] noncomputable def ec99905_9176_1_177 :
    Nat :=
  ec99905_9176_1_87 ec99905_9176_1_45

@[reducible] noncomputable def ec99905_9176_1_178 :
    Nat :=
  ec99905_9176_1_93 ec99905_9176_1_44

@[reducible] noncomputable def ec99905_9176_1_179 :
    Nat :=
  ec99905_9176_1_128 ec99905_9176_1_19

@[reducible] noncomputable def ec99905_9176_1_181 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123911387463680) ec99905_9176_1_138

@[reducible] noncomputable def ec99905_9176_1_182 :
    Nat :=
  ec99905_9176_1_79 ec99905_9176_1_41

@[reducible] noncomputable def ec99905_9176_1_183 :
    Nat :=
  Nat.mul (nat_lit 100000) ec99905_9176_1_157

@[reducible] noncomputable def ec99905_9176_1_184 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 199)) ec99905_9176_1_147

@[reducible] noncomputable def ec99905_9176_1_185 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1288284029321212)) ec99905_9176_1_143

@[reducible] noncomputable def ec99905_9176_1_186 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123911387463680) ec99905_9176_1_181

@[reducible] noncomputable def ec99905_9176_1_187 :
    Nat :=
  Nat.mul (nat_lit 65536) ec99905_9176_1_173

@[reducible] noncomputable def ec99905_9176_1_188 :
    Nat :=
  ec99905_9176_1_127 ec99905_9176_1_47

@[reducible] noncomputable def ec99905_9176_1_189 :
    Nat :=
  ec99905_9176_1_122 ec99905_9176_1_31

@[reducible] noncomputable def ec99905_9176_1_190 :
    Nat :=
  Nat.add ec99905_9176_1_165 (nat_lit 0)

@[reducible] noncomputable def ec99905_9176_1_191 :
    Nat :=
  ec99905_9176_1_128 ec99905_9176_1_31

@[reducible] noncomputable def ec99905_9176_1_192 :
    Nat :=
  Nat.mul (nat_lit 1000) ec99905_9176_1_177

@[reducible] noncomputable def ec99905_9176_1_193 :
    Nat :=
  Nat.mul (nat_lit 3) ec99905_9176_1_170

@[reducible] noncomputable def ec99905_9176_1_194 :
    Nat :=
  ec99905_9176_1_125 ec99905_9176_1_47

@[reducible] noncomputable def ec99905_9176_1_195 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999551)) ec99905_9176_1_166

@[reducible] noncomputable def ec99905_9176_1_201 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123911387463680) ec99905_9176_1_186

@[reducible] noncomputable def ec99905_9176_1_202 :
    Nat :=
  Nat.mul (nat_lit 64) ec99905_9176_1_191

@[reducible] noncomputable def ec99905_9176_1_204 :
    Nat :=
  ec99905_9176_1_125 ec99905_9176_1_63

@[reducible] noncomputable def ec99905_9176_1_205 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_9176_1_194

@[reducible] noncomputable def ec99905_9176_1_206 :
    Nat :=
  ec99905_9176_1_127 ec99905_9176_1_63

@[reducible] noncomputable def ec99905_9176_1_207 :
    Nat :=
  ec99905_9176_1_128 ec99905_9176_1_59

@[reducible] noncomputable def ec99905_9176_1_208 :
    Nat :=
  Nat.mul (nat_lit 10) ec99905_9176_1_189

@[reducible] noncomputable def ec99905_9176_1_211 :
    Nat :=
  ec99905_9176_1_0 ec99905_9176_1_190

@[reducible] noncomputable def ec99905_9176_1_213 :
    Nat :=
  Nat.add ec99905_9176_1_141 ec99905_9176_1_67

@[reducible] noncomputable def ec99905_9176_1_217 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123911387463680) ec99905_9176_1_201

@[reducible] noncomputable def ec99905_9176_1_222 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123911387463680) ec99905_9176_1_217

@[reducible] noncomputable def ec99905_9176_1_228 :
    Nat :=
  Nat.add ec99905_9176_1_132 ec99905_9176_1_137

@[reducible] noncomputable def ec99905_9176_1_230 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec99905_9176_1_224

@[reducible] noncomputable def ec99905_9176_1_231 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123911387463680) ec99905_9176_1_222

@[reducible] noncomputable def ec99905_9176_1_232 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec99905_9176_1_224

@[reducible] noncomputable def ec99905_9176_1_233 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec99905_9176_1_224

@[reducible] noncomputable def ec99905_9176_1_234 :
    Nat :=
  Nat.add ec99905_9176_1_156 ec99905_9176_1_153

@[reducible] noncomputable def ec99905_9176_1_237 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_9176_1_224

@[reducible] noncomputable def ec99905_9176_1_238 :
    Nat :=
  Nat.add ec99905_9176_1_107 ec99905_9176_1_163

@[reducible] noncomputable def ec99905_9176_1_246 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123911387463680) ec99905_9176_1_231

@[reducible] noncomputable def ec99905_9176_1_248 :
    Nat :=
  Nat.add ec99905_9176_1_130 ec99905_9176_1_172

@[reducible] noncomputable def ec99905_9176_1_250 :
    Nat :=
  Nat.add ec99905_9176_1_144 ec99905_9176_1_171

@[reducible] noncomputable def ec99905_9176_1_251 :
    Nat :=
  Nat.add ec99905_9176_1_175 ec99905_9176_1_144

@[reducible] noncomputable def ec99905_9176_1_252 :
    Nat :=
  Nat.add ec99905_9176_1_167 ec99905_9176_1_146

@[reducible] noncomputable def ec99905_9176_1_253 :
    Nat :=
  Nat.add ec99905_9176_1_182 ec99905_9176_1_145

@[reducible] noncomputable def ec99905_9176_1_254 :
    Nat :=
  Nat.add ec99905_9176_1_133 ec99905_9176_1_178

@[reducible] noncomputable def ec99905_9176_1_256 :
    Nat :=
  ec99905_9176_1_5 ec99905_9176_1_228

@[reducible] noncomputable def ec99905_9176_1_258 :
    Nat :=
  Nat.add ec99905_9176_1_192 ec99905_9176_1_131

@[reducible] noncomputable def ec99905_9176_1_259 :
    Nat :=
  Nat.add ec99905_9176_1_193 ec99905_9176_1_154

@[reducible] noncomputable def ec99905_9176_1_263 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123911387463680) ec99905_9176_1_246

@[reducible] noncomputable def ec99905_9176_1_264 :
    Nat :=
  Nat.add ec99905_9176_1_164 ec99905_9176_1_174

@[reducible] noncomputable def ec99905_9176_1_265 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2)) ec99905_9176_1_254

@[reducible] noncomputable def ec99905_9176_1_266 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999)) ec99905_9176_1_248

@[reducible] noncomputable def ec99905_9176_1_271 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123911387463680) ec99905_9176_1_263

@[reducible] noncomputable def ec99905_9176_1_275 :
    Nat :=
  ec99905_9176_1_5 ec99905_9176_1_264

@[reducible] noncomputable def ec99905_9176_1_276 :
    Nat :=
  Nat.add ec99905_9176_1_208 ec99905_9176_1_168

@[reducible] noncomputable def ec99905_9176_1_277 :
    Nat :=
  Nat.add ec99905_9176_1_183 ec99905_9176_1_207

@[reducible] noncomputable def ec99905_9176_1_278 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123911387463680) ec99905_9176_1_271

@[reducible] noncomputable def ec99905_9176_1_279 :
    Nat :=
  Nat.add ec99905_9176_1_162 ec99905_9176_1_204

@[reducible] noncomputable def ec99905_9176_1_282 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_9176_1_82 ec99905_9176_1_232

@[reducible] noncomputable def ec99905_9176_1_286 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123911387463680) ec99905_9176_1_278

@[reducible] noncomputable def ec99905_9176_1_289 :
    Nat :=
  Nat.add ec99905_9176_1_206 ec99905_9176_1_188

@[reducible] noncomputable def ec99905_9176_1_292 :
    Nat :=
  ec99905_9176_1_0 ec99905_9176_1_277

@[reducible] noncomputable def ec99905_9176_1_293 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 63)) ec99905_9176_1_276

@[reducible] noncomputable def ec99905_9176_1_297 :
    Nat :=
  Nat.add ec99905_9176_1_119 ec99905_9176_1_250

@[reducible] noncomputable def ec99905_9176_1_298 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123911387463680) ec99905_9176_1_286

@[reducible] noncomputable def ec99905_9176_1_300 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123911387463680) ec99905_9176_1_298

@[reducible] noncomputable def ec99905_9176_1_303 :
    Nat :=
  Nat.add ec99905_9176_1_234 ec99905_9176_1_185

@[reducible] noncomputable def ec99905_9176_1_304 :
    Nat :=
  Nat.add ec99905_9176_1_176 ec99905_9176_1_252

@[reducible] noncomputable def ec99905_9176_1_305 :
    Nat :=
  Nat.add ec99905_9176_1_187 ec99905_9176_1_238

@[reducible] noncomputable def ec99905_9176_1_306 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123911387463680) ec99905_9176_1_300

@[reducible] noncomputable def ec99905_9176_1_309 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123911387463680) ec99905_9176_1_306

@[reducible] noncomputable def ec99905_9176_1_313 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123911387463680) ec99905_9176_1_309

@[reducible] noncomputable def ec99905_9176_1_319 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123911387463680) ec99905_9176_1_313

@[reducible] noncomputable def ec99905_9176_1_322 :
    Nat :=
  Nat.add ec99905_9176_1_289 ec99905_9176_1_169

@[reducible] noncomputable def ec99905_9176_1_323 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123911387463680) ec99905_9176_1_319

@[reducible] noncomputable def ec99905_9176_1_324 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9176_1_323

@[reducible] noncomputable def ec99905_9176_1_327 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9176_1_323

@[reducible] noncomputable def ec99905_9176_1_331 :
    Nat :=
  ec99905_9176_1_327 (nat_lit 1)

@[reducible] noncomputable def ec99905_9176_1_332 :
    Nat :=
  ec99905_9176_1_324 (nat_lit 1)

@[reducible] noncomputable def ec99905_9176_1_334 :
    Nat :=
  Nat.mul (nat_lit 70) ec99905_9176_1_332

@[reducible] noncomputable def ec99905_9176_1_335 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec99905_9176_1_332

@[reducible] noncomputable def ec99905_9176_1_336 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec99905_9176_1_331

@[reducible] noncomputable def ec99905_9176_1_338 :
    Nat :=
  ec99905_9176_1_327 ec99905_9176_1_16

@[reducible] noncomputable def ec99905_9176_1_339 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_9176_1_332

@[reducible] noncomputable def ec99905_9176_1_340 :
    Nat :=
  Nat.add ec99905_9176_1_292 ec99905_9176_1_195

@[reducible] noncomputable def ec99905_9176_1_342 :
    Nat :=
  ec99905_9176_1_324 ec99905_9176_1_16

@[reducible] noncomputable def ec99905_9176_1_344 :
    Nat :=
  ec99905_9176_1_327 ec99905_9176_1_46

@[reducible] noncomputable def ec99905_9176_1_345 :
    Nat :=
  ec99905_9176_1_324 ec99905_9176_1_46

@[reducible] noncomputable def ec99905_9176_1_346 :
    Nat :=
  Nat.add ec99905_9176_1_211 ec99905_9176_1_293

@[reducible] noncomputable def ec99905_9176_1_347 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 7253554899241030974129707007)) ec99905_9176_1_339

@[reducible] noncomputable def ec99905_9176_1_348 :
    Nat :=
  Nat.mul (nat_lit 1) ec99905_9176_1_345

@[reducible] noncomputable def ec99905_9176_1_349 :
    Nat :=
  Nat.mul (nat_lit 595) ec99905_9176_1_345

@[reducible] noncomputable def ec99905_9176_1_350 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_9176_1_344

@[reducible] noncomputable def ec99905_9176_1_351 :
    Nat :=
  ec99905_9176_1_324 ec99905_9176_1_71

@[reducible] noncomputable def ec99905_9176_1_352 :
    Nat :=
  ec99905_9176_1_327 ec99905_9176_1_71

@[reducible] noncomputable def ec99905_9176_1_355 :
    Nat :=
  ec99905_9176_1_327 ec99905_9176_1_110

@[reducible] noncomputable def ec99905_9176_1_356 :
    Nat :=
  ec99905_9176_1_324 ec99905_9176_1_110

@[reducible] noncomputable def ec99905_9176_1_357 :
    Nat :=
  ec99905_9176_1_324 ec99905_9176_1_138

@[reducible] noncomputable def ec99905_9176_1_359 :
    Nat :=
  ec99905_9176_1_327 ec99905_9176_1_138

@[reducible] noncomputable def ec99905_9176_1_362 :
    Nat :=
  ec99905_9176_1_324 ec99905_9176_1_181

@[reducible] noncomputable def ec99905_9176_1_364 :
    Nat :=
  ec99905_9176_1_327 ec99905_9176_1_181

@[reducible] noncomputable def ec99905_9176_1_365 :
    Nat :=
  ec99905_9176_1_324 ec99905_9176_1_186

@[reducible] noncomputable def ec99905_9176_1_366 :
    Nat :=
  ec99905_9176_1_327 ec99905_9176_1_186

@[reducible] noncomputable def ec99905_9176_1_371 :
    Nat :=
  ec99905_9176_1_324 ec99905_9176_1_201

@[reducible] noncomputable def ec99905_9176_1_374 :
    Nat :=
  Nat.add ec99905_9176_1_205 ec99905_9176_1_322

@[reducible] noncomputable def ec99905_9176_1_377 :
    Nat :=
  ec99905_9176_1_327 ec99905_9176_1_201

@[reducible] noncomputable def ec99905_9176_1_384 :
    Nat :=
  ec99905_9176_1_327 ec99905_9176_1_217

@[reducible] noncomputable def ec99905_9176_1_385 :
    Nat :=
  ec99905_9176_1_324 ec99905_9176_1_217

@[reducible] noncomputable def ec99905_9176_1_387 :
    Nat :=
  ec99905_9176_1_327 ec99905_9176_1_222

@[reducible] noncomputable def ec99905_9176_1_388 :
    Nat :=
  ec99905_9176_1_324 ec99905_9176_1_222

@[reducible] noncomputable def ec99905_9176_1_389 :
    Nat :=
  ec99905_9176_1_324 ec99905_9176_1_231

@[reducible] noncomputable def ec99905_9176_1_390 :
    Nat :=
  ec99905_9176_1_327 ec99905_9176_1_231

@[reducible] noncomputable def ec99905_9176_1_392 :
    Nat :=
  ec99905_9176_1_324 ec99905_9176_1_246

@[reducible] noncomputable def ec99905_9176_1_393 :
    Nat :=
  ec99905_9176_1_327 ec99905_9176_1_246

@[reducible] noncomputable def ec99905_9176_1_394 :
    Nat :=
  ec99905_9176_1_327 ec99905_9176_1_263

@[reducible] noncomputable def ec99905_9176_1_395 :
    Nat :=
  ec99905_9176_1_324 ec99905_9176_1_263

@[reducible] noncomputable def ec99905_9176_1_397 :
    Nat :=
  ec99905_9176_1_327 ec99905_9176_1_271

@[reducible] noncomputable def ec99905_9176_1_398 :
    Nat :=
  ec99905_9176_1_324 ec99905_9176_1_271

@[reducible] noncomputable def ec99905_9176_1_399 :
    Nat :=
  ec99905_9176_1_324 ec99905_9176_1_278

@[reducible] noncomputable def ec99905_9176_1_400 :
    Nat :=
  ec99905_9176_1_327 ec99905_9176_1_278

@[reducible] noncomputable def ec99905_9176_1_402 :
    Nat :=
  Nat.mul (nat_lit 3) ec99905_9176_1_398

@[reducible] noncomputable def ec99905_9176_1_408 :
    Nat :=
  ec99905_9176_1_327 ec99905_9176_1_286

@[reducible] noncomputable def ec99905_9176_1_410 :
    Nat :=
  ec99905_9176_1_324 ec99905_9176_1_286

@[reducible] noncomputable def ec99905_9176_1_411 :
    Nat :=
  ec99905_9176_1_324 ec99905_9176_1_298

@[reducible] noncomputable def ec99905_9176_1_412 :
    Nat :=
  ec99905_9176_1_327 ec99905_9176_1_298

@[reducible] noncomputable def ec99905_9176_1_418 :
    Nat :=
  Nat.mul (nat_lit 256) ec99905_9176_1_412

@[reducible] noncomputable def ec99905_9176_1_420 :
    Nat :=
  Nat.mul (nat_lit 2) ec99905_9176_1_411

@[reducible] noncomputable def ec99905_9176_1_421 :
    Nat :=
  ec99905_9176_1_327 ec99905_9176_1_300

@[reducible] noncomputable def ec99905_9176_1_423 :
    Nat :=
  ec99905_9176_1_324 ec99905_9176_1_300

@[reducible] noncomputable def ec99905_9176_1_425 :
    Nat :=
  ec99905_9176_1_324 ec99905_9176_1_306

@[reducible] noncomputable def ec99905_9176_1_426 :
    Nat :=
  ec99905_9176_1_327 ec99905_9176_1_306

@[reducible] noncomputable def ec99905_9176_1_427 :
    Nat :=
  ec99905_9176_1_324 ec99905_9176_1_309

@[reducible] noncomputable def ec99905_9176_1_428 :
    Nat :=
  ec99905_9176_1_327 ec99905_9176_1_309

@[reducible] noncomputable def ec99905_9176_1_429 :
    Nat :=
  ec99905_9176_1_324 ec99905_9176_1_313

@[reducible] noncomputable def ec99905_9176_1_431 :
    Nat :=
  Nat.mul (nat_lit 65536) ec99905_9176_1_428

@[reducible] noncomputable def ec99905_9176_1_432 :
    Nat :=
  ec99905_9176_1_327 ec99905_9176_1_313

@[reducible] noncomputable def ec99905_9176_1_433 :
    Nat :=
  ec99905_9176_1_327 ec99905_9176_1_319

@[reducible] noncomputable def ec99905_9176_1_434 :
    Nat :=
  ec99905_9176_1_324 ec99905_9176_1_319

@[reducible] noncomputable def ec99905_9176_1_435 :
    Nat :=
  Nat.mul (nat_lit 1000) ec99905_9176_1_432

@[reducible] noncomputable def ec99905_9176_1_437 :
    Nat :=
  Nat.mul (nat_lit 10) ec99905_9176_1_433

@[reducible] noncomputable def ec99905_9176_1_438 :
    Nat :=
  Nat.mul (nat_lit 3) ec99905_9176_1_434

@[reducible] noncomputable def ec99905_9176_1_462 :
    Nat :=
  Nat.add ec99905_9176_1_350 ec99905_9176_1_334

@[reducible] noncomputable def ec99905_9176_1_469 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 5667839)) ec99905_9176_1_462

@[reducible] noncomputable def ec99905_9176_1_470 :
    Nat :=
  Nat.add ec99905_9176_1_338 ec99905_9176_1_357

@[reducible] noncomputable def ec99905_9176_1_471 :
    Nat :=
  Nat.add ec99905_9176_1_351 ec99905_9176_1_348

@[reducible] noncomputable def ec99905_9176_1_472 :
    Nat :=
  ec99905_9176_1_14 ec99905_9176_1_470

@[reducible] noncomputable def ec99905_9176_1_474 :
    Nat :=
  Nat.add ec99905_9176_1_336 ec99905_9176_1_371

@[reducible] noncomputable def ec99905_9176_1_475 :
    Nat :=
  Nat.add ec99905_9176_1_371 ec99905_9176_1_335

@[reducible] noncomputable def ec99905_9176_1_476 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 393215998)) ec99905_9176_1_474

@[reducible] noncomputable def ec99905_9176_1_481 :
    Nat :=
  Nat.add ec99905_9176_1_377 ec99905_9176_1_365

@[reducible] noncomputable def ec99905_9176_1_482 :
    Nat :=
  Nat.add ec99905_9176_1_356 ec99905_9176_1_392

@[reducible] noncomputable def ec99905_9176_1_483 :
    Nat :=
  Nat.add ec99905_9176_1_397 ec99905_9176_1_345

@[reducible] noncomputable def ec99905_9176_1_484 :
    Nat :=
  ec99905_9176_1_3 ec99905_9176_1_481

@[reducible] noncomputable def ec99905_9176_1_485 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 196607999)) ec99905_9176_1_483

@[reducible] noncomputable def ec99905_9176_1_489 :
    Nat :=
  Nat.add ec99905_9176_1_421 ec99905_9176_1_342

@[reducible] noncomputable def ec99905_9176_1_493 :
    Nat :=
  ec99905_9176_1_14 ec99905_9176_1_489

@[reducible] noncomputable def ec99905_9176_1_494 :
    Nat :=
  Nat.add ec99905_9176_1_418 ec99905_9176_1_349

@[reducible] noncomputable def ec99905_9176_1_495 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 511999)) ec99905_9176_1_494

@[reducible] noncomputable def ec99905_9176_1_496 :
    Nat :=
  Nat.add ec99905_9176_1_390 ec99905_9176_1_393

@[reducible] noncomputable def ec99905_9176_1_497 :
    Nat :=
  Nat.add ec99905_9176_1_388 ec99905_9176_1_395

@[reducible] noncomputable def ec99905_9176_1_498 :
    Nat :=
  Nat.add ec99905_9176_1_384 ec99905_9176_1_399

@[reducible] noncomputable def ec99905_9176_1_499 :
    Nat :=
  ec99905_9176_1_14 ec99905_9176_1_498

@[reducible] noncomputable def ec99905_9176_1_500 :
    Nat :=
  Nat.add ec99905_9176_1_355 ec99905_9176_1_438

@[reducible] noncomputable def ec99905_9176_1_501 :
    Nat :=
  Nat.add ec99905_9176_1_434 ec99905_9176_1_362

@[reducible] noncomputable def ec99905_9176_1_502 :
    Nat :=
  ec99905_9176_1_14 ec99905_9176_1_500

@[reducible] noncomputable def ec99905_9176_1_504 :
    Nat :=
  Nat.add ec99905_9176_1_366 ec99905_9176_1_434

@[reducible] noncomputable def ec99905_9176_1_506 :
    Nat :=
  ec99905_9176_1_3 ec99905_9176_1_504

@[reducible] noncomputable def ec99905_9176_1_507 :
    Nat :=
  Nat.add ec99905_9176_1_402 ec99905_9176_1_410

@[reducible] noncomputable def ec99905_9176_1_508 :
    Nat :=
  Nat.add ec99905_9176_1_387 ec99905_9176_1_429

@[reducible] noncomputable def ec99905_9176_1_509 :
    Nat :=
  ec99905_9176_1_14 ec99905_9176_1_508

@[reducible] noncomputable def ec99905_9176_1_510 :
    Nat :=
  Nat.add ec99905_9176_1_437 ec99905_9176_1_389

@[reducible] noncomputable def ec99905_9176_1_511 :
    Nat :=
  Nat.add ec99905_9176_1_408 ec99905_9176_1_420

@[reducible] noncomputable def ec99905_9176_1_512 :
    Nat :=
  ec99905_9176_1_14 ec99905_9176_1_510

@[reducible] noncomputable def ec99905_9176_1_513 :
    Nat :=
  ec99905_9176_1_14 ec99905_9176_1_511

@[reducible] noncomputable def ec99905_9176_1_514 :
    Nat :=
  Nat.add ec99905_9176_1_423 ec99905_9176_1_425

@[reducible] noncomputable def ec99905_9176_1_515 :
    Nat :=
  Nat.add ec99905_9176_1_435 ec99905_9176_1_427

@[reducible] noncomputable def ec99905_9176_1_518 :
    Nat :=
  ec99905_9176_1_5 ec99905_9176_1_515

@[reducible] noncomputable def ec99905_9176_1_519 :
    Nat :=
  Nat.add ec99905_9176_1_352 ec99905_9176_1_482

@[reducible] noncomputable def ec99905_9176_1_520 :
    Nat :=
  ec99905_9176_1_14 ec99905_9176_1_519

@[reducible] noncomputable def ec99905_9176_1_521 :
    Nat :=
  Nat.add ec99905_9176_1_426 ec99905_9176_1_471

@[reducible] noncomputable def ec99905_9176_1_522 :
    Nat :=
  ec99905_9176_1_14 ec99905_9176_1_521

@[reducible] noncomputable def ec99905_9176_1_523 :
    Nat :=
  Nat.add ec99905_9176_1_364 ec99905_9176_1_497

@[reducible] noncomputable def ec99905_9176_1_524 :
    Nat :=
  Nat.add ec99905_9176_1_431 ec99905_9176_1_475

@[reducible] noncomputable def ec99905_9176_1_526 :
    Nat :=
  ec99905_9176_1_14 ec99905_9176_1_523

@[reducible] noncomputable def ec99905_9176_1_527 :
    Nat :=
  Nat.add ec99905_9176_1_496 ec99905_9176_1_385

@[reducible] noncomputable def ec99905_9176_1_528 :
    Nat :=
  Nat.add ec99905_9176_1_359 ec99905_9176_1_501

@[reducible] noncomputable def ec99905_9176_1_529 :
    Nat :=
  ec99905_9176_1_14 ec99905_9176_1_527

@[reducible] noncomputable def ec99905_9176_1_530 :
    Nat :=
  ec99905_9176_1_14 ec99905_9176_1_528

@[reducible] noncomputable def ec99905_9176_1_532 :
    Nat :=
  Nat.add ec99905_9176_1_394 ec99905_9176_1_507

@[reducible] noncomputable def ec99905_9176_1_533 :
    Nat :=
  ec99905_9176_1_14 ec99905_9176_1_532

@[reducible] noncomputable def ec99905_9176_1_536 :
    Nat :=
  Nat.add ec99905_9176_1_400 ec99905_9176_1_514

@[reducible] noncomputable def ec99905_9176_1_537 :
    Nat :=
  ec99905_9176_1_14 ec99905_9176_1_536

@[reducible] noncomputable def ec99905_9176_1_538 :
    Nat :=
  Nat.add ec99905_9176_1_522 ec99905_9176_1_347

@[reducible] noncomputable def ec99905_9176_1_539 :
    Nat :=
  Nat.add ec99905_9176_1_499 ec99905_9176_1_476

@[reducible] noncomputable def ec99905_9176_1_545 :
    Nat :=
  Nat.add ec99905_9176_1_493 ec99905_9176_1_502

@[reducible] noncomputable def ec99905_9176_1_546 :
    Nat :=
  Nat.add ec99905_9176_1_495 ec99905_9176_1_506

@[reducible] noncomputable def ec99905_9176_1_548 :
    Nat :=
  Nat.add ec99905_9176_1_484 ec99905_9176_1_518

@[reducible] noncomputable def ec99905_9176_1_553 :
    Nat :=
  Nat.add ec99905_9176_1_533 ec99905_9176_1_485

@[reducible] noncomputable def ec99905_9176_1_554 :
    Nat :=
  Nat.add ec99905_9176_1_509 ec99905_9176_1_530

@[reducible] noncomputable def ec99905_9176_1_559 :
    Nat :=
  Nat.add ec99905_9176_1_469 ec99905_9176_1_548

@[reducible] noncomputable def ec99905_9176_1_561 :
    Nat :=
  Nat.add ec99905_9176_1_520 ec99905_9176_1_539

@[reducible] noncomputable def ec99905_9176_1_563 :
    Nat :=
  Nat.add ec99905_9176_1_512 ec99905_9176_1_545

@[reducible] noncomputable def ec99905_9176_1_564 :
    Nat :=
  Nat.add ec99905_9176_1_529 ec99905_9176_1_537

@[reducible] noncomputable def ec99905_9176_1_566 :
    Nat :=
  Nat.add ec99905_9176_1_513 ec99905_9176_1_546

@[reducible] noncomputable def ec99905_9176_1_568 :
    Nat :=
  Nat.add ec99905_9176_1_472 ec99905_9176_1_553

@[reducible] noncomputable def ec99905_9176_1_574 :
    Nat :=
  Nat.add ec99905_9176_1_524 ec99905_9176_1_554

@[reducible] noncomputable def ec99905_9176_1_579 :
    Nat :=
  Nat.add ec99905_9176_1_526 ec99905_9176_1_564

@[reducible] noncomputable def ec99905_9176_1_580 :
    Nat :=
  Nat.add ec99905_9176_1_538 ec99905_9176_1_559

@[reducible] noncomputable def ec99905_9176_1_586 :
    Nat :=
  Nat.add ec99905_9176_1_563 ec99905_9176_1_568

@[reducible] noncomputable def ec99905_9176_1_588 :
    Nat :=
  Nat.add ec99905_9176_1_566 ec99905_9176_1_574

@[reducible] noncomputable def ec99905_9176_1_591 :
    Nat :=
  Nat.add ec99905_9176_1_579 ec99905_9176_1_561

@[reducible] noncomputable def ec99905_9176_1_608 :
    Nat :=
  Nat.add ec99905_9176_1_580 ec99905_9176_1_586

@[reducible] noncomputable def ec99905_9176_1_609 :
    Nat :=
  Nat.add ec99905_9176_1_588 ec99905_9176_1_591

@[reducible] noncomputable def ec99905_9416_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 260) (nat_lit 1)

@[reducible] noncomputable def ec99905_9416_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 812) (nat_lit 1)

@[reducible] noncomputable def ec99905_9416_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1106804644422573106560) (nat_lit 1)

@[reducible] noncomputable def ec99905_9416_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23400) (nat_lit 1)

@[reducible] noncomputable def ec99905_9416_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81476) (nat_lit 1)

@[reducible] noncomputable def ec99905_9416_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17120) (nat_lit 1)

@[reducible] noncomputable def ec99905_9416_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23200) (nat_lit 1)

@[reducible] noncomputable def ec99905_9416_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23000) (nat_lit 1)

@[reducible] noncomputable def ec99905_9416_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17120) ec99905_9416_1_17

@[reducible] noncomputable def ec99905_9416_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 812) ec99905_9416_1_4

@[reducible] noncomputable def ec99905_9416_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 260) ec99905_9416_1_1

@[reducible] noncomputable def ec99905_9416_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23000) ec99905_9416_1_27

@[reducible] noncomputable def ec99905_9416_1_43 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23400) ec99905_9416_1_8

@[reducible] noncomputable def ec99905_9416_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23200) ec99905_9416_1_20

@[reducible] noncomputable def ec99905_9416_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81476) ec99905_9416_1_16

@[reducible] noncomputable def ec99905_9416_1_49 :
    Real → Real :=
  fun (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec99905_9416_1_0 a)

@[reducible] noncomputable def ec99905_9416_1_50 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1106804644422573106560) ec99905_9416_1_6

@[reducible] noncomputable def ec99905_9416_1_55 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9416_1_40

@[reducible] noncomputable def ec99905_9416_1_56 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9416_1_37

@[reducible] noncomputable def ec99905_9416_1_57 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9416_1_46

@[reducible] noncomputable def ec99905_9416_1_59 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9416_1_39

@[reducible] noncomputable def ec99905_9416_1_60 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9416_1_39

@[reducible] noncomputable def ec99905_9416_1_61 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9416_1_40

@[reducible] noncomputable def ec99905_9416_1_64 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9416_1_46

@[reducible] noncomputable def ec99905_9416_1_65 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9416_1_37

@[reducible] noncomputable def ec99905_9416_1_67 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23200) ec99905_9416_1_44

@[reducible] noncomputable def ec99905_9416_1_69 :
    Nat :=
  ec99905_9416_1_57 (nat_lit 1)

@[reducible] noncomputable def ec99905_9416_1_71 :
    Nat :=
  ec99905_9416_1_55 (nat_lit 1)

@[reducible] noncomputable def ec99905_9416_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1066760) ec99905_9416_1_41

@[reducible] noncomputable def ec99905_9416_1_73 :
    Nat :=
  ec99905_9416_1_65 (nat_lit 1)

@[reducible] noncomputable def ec99905_9416_1_74 :
    Nat :=
  ec99905_9416_1_64 (nat_lit 1)

@[reducible] noncomputable def ec99905_9416_1_77 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 812) ec99905_9416_1_36

@[reducible] noncomputable def ec99905_9416_1_79 :
    Nat :=
  ec99905_9416_1_60 (nat_lit 1)

@[reducible] noncomputable def ec99905_9416_1_82 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1106804644422573106560) ec99905_9416_1_50

@[reducible] noncomputable def ec99905_9416_1_83 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17120) ec99905_9416_1_35

@[reducible] noncomputable def ec99905_9416_1_84 :
    Nat :=
  ec99905_9416_1_56 (nat_lit 1)

@[reducible] noncomputable def ec99905_9416_1_85 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23400) ec99905_9416_1_43

@[reducible] noncomputable def ec99905_9416_1_87 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23000) ec99905_9416_1_42

@[reducible] noncomputable def ec99905_9416_1_90 :
    Nat :=
  ec99905_9416_1_61 (nat_lit 1)

@[reducible] noncomputable def ec99905_9416_1_91 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81476) ec99905_9416_1_48

@[reducible] noncomputable def ec99905_9416_1_93 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9416_1_88

@[reducible] noncomputable def ec99905_9416_1_98 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9416_1_88

@[reducible] noncomputable def ec99905_9416_1_103 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9416_1_77

@[reducible] noncomputable def ec99905_9416_1_104 :
    Real :=
  @ec99905_9416_1_2 (@ec99905_9416_1_31 (⟨by decide⟩ : Nat.AtLeastTwo (1 + 1)))

@[reducible] noncomputable def ec99905_9416_1_109 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9416_1_77

@[reducible] noncomputable def ec99905_9416_1_111 :
    Nat :=
  ec99905_9416_1_93 (nat_lit 1)

@[reducible] noncomputable def ec99905_9416_1_112 :
    Nat :=
  ec99905_9416_1_60 ec99905_9416_1_1

@[reducible] noncomputable def ec99905_9416_1_113 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_9416_1_73

@[reducible] noncomputable def ec99905_9416_1_115 :
    Nat :=
  ec99905_9416_1_65 ec99905_9416_1_19

@[reducible] noncomputable def ec99905_9416_1_119 :
    Nat :=
  ec99905_9416_1_98 (nat_lit 1)

@[reducible] noncomputable def ec99905_9416_1_120 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_9416_1_69

@[reducible] noncomputable def ec99905_9416_1_121 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17120) ec99905_9416_1_83

@[reducible] noncomputable def ec99905_9416_1_122 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1106804644422573106560) ec99905_9416_1_82

@[reducible] noncomputable def ec99905_9416_1_123 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23400) ec99905_9416_1_85

@[reducible] noncomputable def ec99905_9416_1_124 :
    Nat :=
  Nat.mul (nat_lit 70) ec99905_9416_1_71

@[reducible] noncomputable def ec99905_9416_1_125 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23000) ec99905_9416_1_87

@[reducible] noncomputable def ec99905_9416_1_126 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81476) ec99905_9416_1_91

@[reducible] noncomputable def ec99905_9416_1_127 :
    Nat :=
  ec99905_9416_1_64 ec99905_9416_1_10

@[reducible] noncomputable def ec99905_9416_1_128 :
    Nat :=
  ec99905_9416_1_109 (nat_lit 1)

@[reducible] noncomputable def ec99905_9416_1_129 :
    Nat :=
  ec99905_9416_1_56 ec99905_9416_1_19

@[reducible] noncomputable def ec99905_9416_1_132 :
    Nat :=
  ec99905_9416_1_59 ec99905_9416_1_1

@[reducible] noncomputable def ec99905_9416_1_133 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23200) ec99905_9416_1_67

@[reducible] noncomputable def ec99905_9416_1_135 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_9416_1_74

@[reducible] noncomputable def ec99905_9416_1_140 :
    Nat :=
  ec99905_9416_1_61 ec99905_9416_1_25

@[reducible] noncomputable def ec99905_9416_1_141 :
    Nat :=
  ec99905_9416_1_55 ec99905_9416_1_25

@[reducible] noncomputable def ec99905_9416_1_142 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1066760) ec99905_9416_1_72

@[reducible] noncomputable def ec99905_9416_1_143 :
    Nat :=
  Nat.mul (nat_lit 64) ec99905_9416_1_79

@[reducible] noncomputable def ec99905_9416_1_144 :
    Nat :=
  Nat.mul (nat_lit 2) ec99905_9416_1_84

@[reducible] noncomputable def ec99905_9416_1_149 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9416_1_142

@[reducible] noncomputable def ec99905_9416_1_150 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9416_1_142

@[reducible] noncomputable def ec99905_9416_1_152 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9416_1_126

@[reducible] noncomputable def ec99905_9416_1_153 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9416_1_126

@[reducible] noncomputable def ec99905_9416_1_156 :
    Nat :=
  ec99905_9416_1_153 (nat_lit 1)

@[reducible] noncomputable def ec99905_9416_1_157 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23200) ec99905_9416_1_133

@[reducible] noncomputable def ec99905_9416_1_158 :
    Nat :=
  ec99905_9416_1_98 ec99905_9416_1_14

@[reducible] noncomputable def ec99905_9416_1_159 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1106804644422573106560) ec99905_9416_1_122

@[reducible] noncomputable def ec99905_9416_1_160 :
    Nat :=
  ec99905_9416_1_150 (nat_lit 1)

@[reducible] noncomputable def ec99905_9416_1_161 :
    Nat :=
  ec99905_9416_1_103 ec99905_9416_1_4

@[reducible] noncomputable def ec99905_9416_1_162 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_9416_1_140

@[reducible] noncomputable def ec99905_9416_1_163 :
    Nat :=
  Nat.mul (nat_lit 69) ec99905_9416_1_111

@[reducible] noncomputable def ec99905_9416_1_164 :
    Nat :=
  ec99905_9416_1_149 (nat_lit 1)

@[reducible] noncomputable def ec99905_9416_1_166 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23000) ec99905_9416_1_125

@[reducible] noncomputable def ec99905_9416_1_167 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_9416_1_112

@[reducible] noncomputable def ec99905_9416_1_170 :
    Nat :=
  ec99905_9416_1_109 ec99905_9416_1_4

@[reducible] noncomputable def ec99905_9416_1_172 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23400) ec99905_9416_1_123

@[reducible] noncomputable def ec99905_9416_1_173 :
    Nat :=
  Nat.mul (nat_lit 69) ec99905_9416_1_119

@[reducible] noncomputable def ec99905_9416_1_175 :
    Nat :=
  ec99905_9416_1_93 ec99905_9416_1_14

@[reducible] noncomputable def ec99905_9416_1_176 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17120) ec99905_9416_1_121

@[reducible] noncomputable def ec99905_9416_1_177 :
    Nat :=
  ec99905_9416_1_152 (nat_lit 1)

@[reducible] noncomputable def ec99905_9416_1_178 :
    Nat :=
  ec99905_9416_1_12 ec99905_9416_1_113

@[reducible] noncomputable def ec99905_9416_1_179 :
    Nat :=
  ec99905_9416_1_9 ec99905_9416_1_135

@[reducible] noncomputable def ec99905_9416_1_180 :
    Nat :=
  ec99905_9416_1_150 ec99905_9416_1_15

@[reducible] noncomputable def ec99905_9416_1_181 :
    Nat :=
  ec99905_9416_1_109 ec99905_9416_1_36

@[reducible] noncomputable def ec99905_9416_1_182 :
    Nat :=
  Nat.mul (nat_lit 20069) ec99905_9416_1_164

@[reducible] noncomputable def ec99905_9416_1_183 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_9416_1_160

@[reducible] noncomputable def ec99905_9416_1_184 :
    Nat :=
  ec99905_9416_1_149 ec99905_9416_1_15

@[reducible] noncomputable def ec99905_9416_1_185 :
    Nat :=
  Nat.mul (nat_lit 200) ec99905_9416_1_177

@[reducible] noncomputable def ec99905_9416_1_186 :
    Nat :=
  Nat.mul (nat_lit 7) ec99905_9416_1_160

@[reducible] noncomputable def ec99905_9416_1_187 :
    Nat :=
  ec99905_9416_1_98 ec99905_9416_1_53

@[reducible] noncomputable def ec99905_9416_1_188 :
    Nat :=
  Nat.mul (nat_lit 69) ec99905_9416_1_177

@[reducible] noncomputable def ec99905_9416_1_189 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23400) ec99905_9416_1_172

@[reducible] noncomputable def ec99905_9416_1_190 :
    Nat :=
  ec99905_9416_1_93 ec99905_9416_1_53

@[reducible] noncomputable def ec99905_9416_1_191 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_9416_1_161

@[reducible] noncomputable def ec99905_9416_1_192 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1106804644422573106560) ec99905_9416_1_159

@[reducible] noncomputable def ec99905_9416_1_193 :
    Nat :=
  ec99905_9416_1_152 ec99905_9416_1_16

@[reducible] noncomputable def ec99905_9416_1_194 :
    Nat :=
  ec99905_9416_1_103 ec99905_9416_1_36

@[reducible] noncomputable def ec99905_9416_1_195 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23200) ec99905_9416_1_157

@[reducible] noncomputable def ec99905_9416_1_196 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23000) ec99905_9416_1_166

@[reducible] noncomputable def ec99905_9416_1_197 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_9416_1_158

@[reducible] noncomputable def ec99905_9416_1_198 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17120) ec99905_9416_1_176

@[reducible] noncomputable def ec99905_9416_1_199 :
    Nat :=
  ec99905_9416_1_153 ec99905_9416_1_16

@[reducible] noncomputable def ec99905_9416_1_201 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23400) ec99905_9416_1_189

@[reducible] noncomputable def ec99905_9416_1_202 :
    Nat :=
  ec99905_9416_1_152 ec99905_9416_1_48

@[reducible] noncomputable def ec99905_9416_1_203 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_9416_1_190

@[reducible] noncomputable def ec99905_9416_1_204 :
    Nat :=
  Nat.mul (nat_lit 2) ec99905_9416_1_194

@[reducible] noncomputable def ec99905_9416_1_205 :
    Nat :=
  ec99905_9416_1_150 ec99905_9416_1_41

@[reducible] noncomputable def ec99905_9416_1_206 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23200) ec99905_9416_1_195

@[reducible] noncomputable def ec99905_9416_1_207 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1106804644422573106560) ec99905_9416_1_192

@[reducible] noncomputable def ec99905_9416_1_208 :
    Nat :=
  ec99905_9416_1_149 ec99905_9416_1_41

@[reducible] noncomputable def ec99905_9416_1_210 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23000) ec99905_9416_1_196

@[reducible] noncomputable def ec99905_9416_1_211 :
    Nat :=
  ec99905_9416_1_153 ec99905_9416_1_48

@[reducible] noncomputable def ec99905_9416_1_212 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17120) ec99905_9416_1_198

@[reducible] noncomputable def ec99905_9416_1_213 :
    Nat :=
  Nat.add ec99905_9416_1_184 (nat_lit 0)

@[reducible] noncomputable def ec99905_9416_1_215 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 155889)) ec99905_9416_1_183

@[reducible] noncomputable def ec99905_9416_1_217 :
    Nat :=
  ec99905_9416_1_150 ec99905_9416_1_72

@[reducible] noncomputable def ec99905_9416_1_219 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23400) ec99905_9416_1_201

@[reducible] noncomputable def ec99905_9416_1_220 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23200) ec99905_9416_1_206

@[reducible] noncomputable def ec99905_9416_1_221 :
    Nat :=
  ec99905_9416_1_153 ec99905_9416_1_91

@[reducible] noncomputable def ec99905_9416_1_222 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17120) ec99905_9416_1_212

@[reducible] noncomputable def ec99905_9416_1_223 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_9416_1_211

@[reducible] noncomputable def ec99905_9416_1_225 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23000) ec99905_9416_1_210

@[reducible] noncomputable def ec99905_9416_1_226 :
    Nat :=
  Nat.mul (nat_lit 10) ec99905_9416_1_208

@[reducible] noncomputable def ec99905_9416_1_227 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1106804644422573106560) ec99905_9416_1_207

@[reducible] noncomputable def ec99905_9416_1_228 :
    Nat :=
  ec99905_9416_1_152 ec99905_9416_1_91

@[reducible] noncomputable def ec99905_9416_1_230 :
    Nat :=
  Nat.mul (nat_lit 64) ec99905_9416_1_205

@[reducible] noncomputable def ec99905_9416_1_233 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9416_1_222

@[reducible] noncomputable def ec99905_9416_1_234 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9416_1_222

@[reducible] noncomputable def ec99905_9416_1_236 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999)) ec99905_9416_1_213

@[reducible] noncomputable def ec99905_9416_1_238 :
    Nat :=
  Nat.add ec99905_9416_1_132 ec99905_9416_1_143

@[reducible] noncomputable def ec99905_9416_1_240 :
    Nat :=
  ec99905_9416_1_233 (nat_lit 1)

@[reducible] noncomputable def ec99905_9416_1_241 :
    Nat :=
  Nat.add ec99905_9416_1_120 ec99905_9416_1_127

@[reducible] noncomputable def ec99905_9416_1_242 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_9416_1_217

@[reducible] noncomputable def ec99905_9416_1_243 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1106804644422573106560) ec99905_9416_1_227

@[reducible] noncomputable def ec99905_9416_1_244 :
    Nat :=
  ec99905_9416_1_234 (nat_lit 1)

@[reducible] noncomputable def ec99905_9416_1_246 :
    Nat :=
  Nat.add ec99905_9416_1_144 ec99905_9416_1_115

@[reducible] noncomputable def ec99905_9416_1_247 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23400) ec99905_9416_1_219

@[reducible] noncomputable def ec99905_9416_1_248 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23000) ec99905_9416_1_225

@[reducible] noncomputable def ec99905_9416_1_252 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23200) ec99905_9416_1_220

@[reducible] noncomputable def ec99905_9416_1_260 :
    Nat :=
  ec99905_9416_1_233 ec99905_9416_1_17

@[reducible] noncomputable def ec99905_9416_1_261 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23000) ec99905_9416_1_248

@[reducible] noncomputable def ec99905_9416_1_263 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1106804644422573106560) ec99905_9416_1_243

@[reducible] noncomputable def ec99905_9416_1_264 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23400) ec99905_9416_1_247

@[reducible] noncomputable def ec99905_9416_1_265 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23200) ec99905_9416_1_252

@[reducible] noncomputable def ec99905_9416_1_266 :
    Nat :=
  ec99905_9416_1_234 ec99905_9416_1_17

@[reducible] noncomputable def ec99905_9416_1_267 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9416_1_261

@[reducible] noncomputable def ec99905_9416_1_269 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9416_1_265

@[reducible] noncomputable def ec99905_9416_1_270 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9416_1_265

@[reducible] noncomputable def ec99905_9416_1_272 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9416_1_261

@[reducible] noncomputable def ec99905_9416_1_273 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23400) ec99905_9416_1_264

@[reducible] noncomputable def ec99905_9416_1_274 :
    Nat :=
  ec99905_9416_1_269 (nat_lit 1)

@[reducible] noncomputable def ec99905_9416_1_275 :
    Nat :=
  ec99905_9416_1_234 ec99905_9416_1_35

@[reducible] noncomputable def ec99905_9416_1_276 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) ec99905_9416_1_262

@[reducible] noncomputable def ec99905_9416_1_277 :
    Nat :=
  Nat.mul (nat_lit 70) ec99905_9416_1_260

@[reducible] noncomputable def ec99905_9416_1_278 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec99905_9416_1_262

@[reducible] noncomputable def ec99905_9416_1_279 :
    Nat :=
  ec99905_9416_1_233 ec99905_9416_1_35

@[reducible] noncomputable def ec99905_9416_1_280 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_9416_1_266

@[reducible] noncomputable def ec99905_9416_1_281 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_9416_1_260

@[reducible] noncomputable def ec99905_9416_1_283 :
    Nat :=
  ec99905_9416_1_267 (nat_lit 1)

@[reducible] noncomputable def ec99905_9416_1_284 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1106804644422573106560) ec99905_9416_1_263

@[reducible] noncomputable def ec99905_9416_1_285 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec99905_9416_1_262

@[reducible] noncomputable def ec99905_9416_1_286 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec99905_9416_1_262

@[reducible] noncomputable def ec99905_9416_1_287 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec99905_9416_1_262

@[reducible] noncomputable def ec99905_9416_1_288 :
    Nat :=
  ec99905_9416_1_272 (nat_lit 1)

@[reducible] noncomputable def ec99905_9416_1_289 :
    Nat :=
  ec99905_9416_1_270 (nat_lit 1)

@[reducible] noncomputable def ec99905_9416_1_291 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_9416_1_262

@[reducible] noncomputable def ec99905_9416_1_299 :
    Nat :=
  ec99905_9416_1_270 ec99905_9416_1_20

@[reducible] noncomputable def ec99905_9416_1_300 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23400) ec99905_9416_1_273

@[reducible] noncomputable def ec99905_9416_1_301 :
    Nat :=
  Nat.add ec99905_9416_1_187 ec99905_9416_1_175

@[reducible] noncomputable def ec99905_9416_1_302 :
    Nat :=
  ec99905_9416_1_272 ec99905_9416_1_27

@[reducible] noncomputable def ec99905_9416_1_303 :
    Nat :=
  ec99905_9416_1_269 ec99905_9416_1_20

@[reducible] noncomputable def ec99905_9416_1_304 :
    Nat :=
  ec99905_9416_1_267 ec99905_9416_1_27

@[reducible] noncomputable def ec99905_9416_1_305 :
    Nat :=
  ec99905_9416_1_234 ec99905_9416_1_83

@[reducible] noncomputable def ec99905_9416_1_307 :
    Nat :=
  Nat.add ec99905_9416_1_204 ec99905_9416_1_128

@[reducible] noncomputable def ec99905_9416_1_308 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1106804644422573106560) ec99905_9416_1_284

@[reducible] noncomputable def ec99905_9416_1_309 :
    Nat :=
  ec99905_9416_1_233 ec99905_9416_1_83

@[reducible] noncomputable def ec99905_9416_1_315 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9416_1_300

@[reducible] noncomputable def ec99905_9416_1_317 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3929)) ec99905_9416_1_281

@[reducible] noncomputable def ec99905_9416_1_318 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9416_1_300

@[reducible] noncomputable def ec99905_9416_1_319 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_9416_1_304

@[reducible] noncomputable def ec99905_9416_1_320 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_9416_1_299

@[reducible] noncomputable def ec99905_9416_1_321 :
    Nat :=
  ec99905_9416_1_315 (nat_lit 1)

@[reducible] noncomputable def ec99905_9416_1_322 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_9416_1_303

@[reducible] noncomputable def ec99905_9416_1_323 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_9416_1_302

@[reducible] noncomputable def ec99905_9416_1_324 :
    Nat :=
  Nat.mul (nat_lit 5) ec99905_9416_1_309

@[reducible] noncomputable def ec99905_9416_1_325 :
    Nat :=
  Nat.add ec99905_9416_1_191 ec99905_9416_1_181

@[reducible] noncomputable def ec99905_9416_1_326 :
    Nat :=
  ec99905_9416_1_269 ec99905_9416_1_44

@[reducible] noncomputable def ec99905_9416_1_327 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1106804644422573106560) ec99905_9416_1_308

@[reducible] noncomputable def ec99905_9416_1_328 :
    Nat :=
  ec99905_9416_1_318 (nat_lit 1)

@[reducible] noncomputable def ec99905_9416_1_329 :
    Nat :=
  Nat.add ec99905_9416_1_185 ec99905_9416_1_199

@[reducible] noncomputable def ec99905_9416_1_330 :
    Nat :=
  Nat.add ec99905_9416_1_173 ec99905_9416_1_203

@[reducible] noncomputable def ec99905_9416_1_331 :
    Nat :=
  Nat.mul (nat_lit 70) ec99905_9416_1_299

@[reducible] noncomputable def ec99905_9416_1_332 :
    Nat :=
  ec99905_9416_1_234 ec99905_9416_1_121

@[reducible] noncomputable def ec99905_9416_1_334 :
    Nat :=
  ec99905_9416_1_272 ec99905_9416_1_42

@[reducible] noncomputable def ec99905_9416_1_335 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_9416_1_305

@[reducible] noncomputable def ec99905_9416_1_336 :
    Nat :=
  ec99905_9416_1_233 ec99905_9416_1_121

@[reducible] noncomputable def ec99905_9416_1_337 :
    Nat :=
  Nat.mul (nat_lit 70) ec99905_9416_1_302

@[reducible] noncomputable def ec99905_9416_1_338 :
    Nat :=
  ec99905_9416_1_270 ec99905_9416_1_44

@[reducible] noncomputable def ec99905_9416_1_339 :
    Nat :=
  ec99905_9416_1_267 ec99905_9416_1_42

@[reducible] noncomputable def ec99905_9416_1_340 :
    Nat :=
  ec99905_9416_1_9 ec99905_9416_1_301

@[reducible] noncomputable def ec99905_9416_1_341 :
    Nat :=
  ec99905_9416_1_233 ec99905_9416_1_176

@[reducible] noncomputable def ec99905_9416_1_342 :
    Nat :=
  ec99905_9416_1_234 ec99905_9416_1_176

@[reducible] noncomputable def ec99905_9416_1_343 :
    Nat :=
  ec99905_9416_1_272 ec99905_9416_1_87

@[reducible] noncomputable def ec99905_9416_1_344 :
    Nat :=
  Nat.add ec99905_9416_1_193 ec99905_9416_1_202

@[reducible] noncomputable def ec99905_9416_1_346 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1106804644422573106560) ec99905_9416_1_327

@[reducible] noncomputable def ec99905_9416_1_347 :
    Nat :=
  ec99905_9416_1_269 ec99905_9416_1_67

@[reducible] noncomputable def ec99905_9416_1_348 :
    Nat :=
  ec99905_9416_1_315 ec99905_9416_1_8

@[reducible] noncomputable def ec99905_9416_1_349 :
    Nat :=
  ec99905_9416_1_318 ec99905_9416_1_8

@[reducible] noncomputable def ec99905_9416_1_350 :
    Nat :=
  ec99905_9416_1_267 ec99905_9416_1_87

@[reducible] noncomputable def ec99905_9416_1_351 :
    Nat :=
  ec99905_9416_1_270 ec99905_9416_1_67

@[reducible] noncomputable def ec99905_9416_1_352 :
    Nat :=
  Nat.mul (nat_lit 2) ec99905_9416_1_332

@[reducible] noncomputable def ec99905_9416_1_353 :
    Nat :=
  ec99905_9416_1_9 ec99905_9416_1_329

@[reducible] noncomputable def ec99905_9416_1_356 :
    Nat :=
  ec99905_9416_1_26 ec99905_9416_1_320

@[reducible] noncomputable def ec99905_9416_1_358 :
    Nat :=
  ec99905_9416_1_12 ec99905_9416_1_325

@[reducible] noncomputable def ec99905_9416_1_359 :
    Nat :=
  ec99905_9416_1_26 ec99905_9416_1_323

@[reducible] noncomputable def ec99905_9416_1_365 :
    Nat :=
  ec99905_9416_1_234 ec99905_9416_1_198

@[reducible] noncomputable def ec99905_9416_1_366 :
    Nat :=
  ec99905_9416_1_270 ec99905_9416_1_133

@[reducible] noncomputable def ec99905_9416_1_367 :
    Nat :=
  ec99905_9416_1_267 ec99905_9416_1_125

@[reducible] noncomputable def ec99905_9416_1_368 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_9416_1_349

@[reducible] noncomputable def ec99905_9416_1_369 :
    Nat :=
  ec99905_9416_1_318 ec99905_9416_1_43

@[reducible] noncomputable def ec99905_9416_1_370 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_9416_1_348

@[reducible] noncomputable def ec99905_9416_1_371 :
    Nat :=
  ec99905_9416_1_315 ec99905_9416_1_43

@[reducible] noncomputable def ec99905_9416_1_372 :
    Nat :=
  Nat.add ec99905_9416_1_188 ec99905_9416_1_223

@[reducible] noncomputable def ec99905_9416_1_375 :
    Nat :=
  ec99905_9416_1_272 ec99905_9416_1_125

@[reducible] noncomputable def ec99905_9416_1_376 :
    Nat :=
  Nat.mul (nat_lit 70) ec99905_9416_1_349

@[reducible] noncomputable def ec99905_9416_1_377 :
    Nat :=
  Nat.mul (nat_lit 6) ec99905_9416_1_343

@[reducible] noncomputable def ec99905_9416_1_379 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_9416_1_350

@[reducible] noncomputable def ec99905_9416_1_380 :
    Nat :=
  ec99905_9416_1_233 ec99905_9416_1_198

@[reducible] noncomputable def ec99905_9416_1_381 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1106804644422573106560) ec99905_9416_1_346

@[reducible] noncomputable def ec99905_9416_1_382 :
    Nat :=
  ec99905_9416_1_269 ec99905_9416_1_133

@[reducible] noncomputable def ec99905_9416_1_383 :
    Nat :=
  Nat.add ec99905_9416_1_226 ec99905_9416_1_186

@[reducible] noncomputable def ec99905_9416_1_386 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_9416_1_94 ec99905_9416_1_286

@[reducible] noncomputable def ec99905_9416_1_389 :
    Nat :=
  Nat.mul (nat_lit 2) ec99905_9416_1_367

@[reducible] noncomputable def ec99905_9416_1_390 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1106804644422573106560) ec99905_9416_1_381

@[reducible] noncomputable def ec99905_9416_1_392 :
    Nat :=
  Nat.mul (nat_lit 7) ec99905_9416_1_366

@[reducible] noncomputable def ec99905_9416_1_393 :
    Nat :=
  ec99905_9416_1_272 ec99905_9416_1_166

@[reducible] noncomputable def ec99905_9416_1_394 :
    Nat :=
  Nat.add ec99905_9416_1_182 ec99905_9416_1_242

@[reducible] noncomputable def ec99905_9416_1_395 :
    Nat :=
  ec99905_9416_1_318 ec99905_9416_1_85

@[reducible] noncomputable def ec99905_9416_1_396 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_9416_1_382

@[reducible] noncomputable def ec99905_9416_1_397 :
    Nat :=
  ec99905_9416_1_270 ec99905_9416_1_157

@[reducible] noncomputable def ec99905_9416_1_398 :
    Nat :=
  ec99905_9416_1_234 ec99905_9416_1_212

@[reducible] noncomputable def ec99905_9416_1_399 :
    Nat :=
  ec99905_9416_1_233 ec99905_9416_1_212

@[reducible] noncomputable def ec99905_9416_1_400 :
    Nat :=
  ec99905_9416_1_315 ec99905_9416_1_85

@[reducible] noncomputable def ec99905_9416_1_401 :
    Nat :=
  ec99905_9416_1_267 ec99905_9416_1_166

@[reducible] noncomputable def ec99905_9416_1_402 :
    Nat :=
  ec99905_9416_1_269 ec99905_9416_1_157

@[reducible] noncomputable def ec99905_9416_1_404 :
    Nat :=
  ec99905_9416_1_26 ec99905_9416_1_368

@[reducible] noncomputable def ec99905_9416_1_406 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 6399)) ec99905_9416_1_383

@[reducible] noncomputable def ec99905_9416_1_409 :
    Nat :=
  Nat.mul (nat_lit 2) ec99905_9416_1_402

@[reducible] noncomputable def ec99905_9416_1_410 :
    Nat :=
  ec99905_9416_1_267 ec99905_9416_1_196

@[reducible] noncomputable def ec99905_9416_1_411 :
    Nat :=
  ec99905_9416_1_272 ec99905_9416_1_196

@[reducible] noncomputable def ec99905_9416_1_413 :
    Nat :=
  ec99905_9416_1_270 ec99905_9416_1_195

@[reducible] noncomputable def ec99905_9416_1_415 :
    Nat :=
  ec99905_9416_1_315 ec99905_9416_1_123

@[reducible] noncomputable def ec99905_9416_1_416 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1106804644422573106560) ec99905_9416_1_390

@[reducible] noncomputable def ec99905_9416_1_417 :
    Nat :=
  ec99905_9416_1_318 ec99905_9416_1_123

@[reducible] noncomputable def ec99905_9416_1_419 :
    Nat :=
  ec99905_9416_1_269 ec99905_9416_1_195

@[reducible] noncomputable def ec99905_9416_1_421 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9)) ec99905_9416_1_394

@[reducible] noncomputable def ec99905_9416_1_422 :
    Nat :=
  ec99905_9416_1_318 ec99905_9416_1_172

@[reducible] noncomputable def ec99905_9416_1_423 :
    Nat :=
  ec99905_9416_1_269 ec99905_9416_1_206

@[reducible] noncomputable def ec99905_9416_1_424 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1106804644422573106560) ec99905_9416_1_416

@[reducible] noncomputable def ec99905_9416_1_425 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_9416_1_415

@[reducible] noncomputable def ec99905_9416_1_427 :
    Nat :=
  ec99905_9416_1_272 ec99905_9416_1_210

@[reducible] noncomputable def ec99905_9416_1_428 :
    Nat :=
  ec99905_9416_1_270 ec99905_9416_1_206

@[reducible] noncomputable def ec99905_9416_1_429 :
    Nat :=
  Nat.mul (nat_lit 6) ec99905_9416_1_417

@[reducible] noncomputable def ec99905_9416_1_430 :
    Nat :=
  ec99905_9416_1_267 ec99905_9416_1_210

@[reducible] noncomputable def ec99905_9416_1_431 :
    Nat :=
  ec99905_9416_1_315 ec99905_9416_1_172

@[reducible] noncomputable def ec99905_9416_1_434 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9416_1_424

@[reducible] noncomputable def ec99905_9416_1_435 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9416_1_424

@[reducible] noncomputable def ec99905_9416_1_437 :
    Nat :=
  Nat.mul (nat_lit 2) ec99905_9416_1_431

@[reducible] noncomputable def ec99905_9416_1_440 :
    Nat :=
  ec99905_9416_1_318 ec99905_9416_1_189

@[reducible] noncomputable def ec99905_9416_1_441 :
    Nat :=
  ec99905_9416_1_272 ec99905_9416_1_225

@[reducible] noncomputable def ec99905_9416_1_444 :
    Nat :=
  ec99905_9416_1_269 ec99905_9416_1_220

@[reducible] noncomputable def ec99905_9416_1_445 :
    Nat :=
  ec99905_9416_1_315 ec99905_9416_1_189

@[reducible] noncomputable def ec99905_9416_1_447 :
    Nat :=
  ec99905_9416_1_270 ec99905_9416_1_220

@[reducible] noncomputable def ec99905_9416_1_448 :
    Nat :=
  ec99905_9416_1_435 (nat_lit 1)

@[reducible] noncomputable def ec99905_9416_1_450 :
    Nat :=
  ec99905_9416_1_267 ec99905_9416_1_225

@[reducible] noncomputable def ec99905_9416_1_452 :
    Nat :=
  ec99905_9416_1_434 (nat_lit 1)

@[reducible] noncomputable def ec99905_9416_1_458 :
    Nat :=
  ec99905_9416_1_315 ec99905_9416_1_201

@[reducible] noncomputable def ec99905_9416_1_460 :
    Nat :=
  ec99905_9416_1_272 ec99905_9416_1_248

@[reducible] noncomputable def ec99905_9416_1_462 :
    Nat :=
  ec99905_9416_1_434 ec99905_9416_1_6

@[reducible] noncomputable def ec99905_9416_1_465 :
    Nat :=
  ec99905_9416_1_435 ec99905_9416_1_6

@[reducible] noncomputable def ec99905_9416_1_467 :
    Nat :=
  ec99905_9416_1_318 ec99905_9416_1_201

@[reducible] noncomputable def ec99905_9416_1_470 :
    Nat :=
  ec99905_9416_1_270 ec99905_9416_1_252

@[reducible] noncomputable def ec99905_9416_1_481 :
    Nat :=
  ec99905_9416_1_434 ec99905_9416_1_50

@[reducible] noncomputable def ec99905_9416_1_482 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_9416_1_462

@[reducible] noncomputable def ec99905_9416_1_483 :
    Nat :=
  Nat.add ec99905_9416_1_244 ec99905_9416_1_275

@[reducible] noncomputable def ec99905_9416_1_484 :
    Nat :=
  ec99905_9416_1_315 ec99905_9416_1_219

@[reducible] noncomputable def ec99905_9416_1_485 :
    Nat :=
  ec99905_9416_1_318 ec99905_9416_1_219

@[reducible] noncomputable def ec99905_9416_1_486 :
    Nat :=
  ec99905_9416_1_435 ec99905_9416_1_50

@[reducible] noncomputable def ec99905_9416_1_487 :
    Nat :=
  Nat.mul (nat_lit 2) ec99905_9416_1_462

@[reducible] noncomputable def ec99905_9416_1_488 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec99905_9416_1_465

@[reducible] noncomputable def ec99905_9416_1_495 :
    Nat :=
  ec99905_9416_1_435 ec99905_9416_1_82

@[reducible] noncomputable def ec99905_9416_1_496 :
    Nat :=
  ec99905_9416_1_315 ec99905_9416_1_247

@[reducible] noncomputable def ec99905_9416_1_498 :
    Nat :=
  ec99905_9416_1_318 ec99905_9416_1_247

@[reducible] noncomputable def ec99905_9416_1_499 :
    Nat :=
  ec99905_9416_1_434 ec99905_9416_1_82

@[reducible] noncomputable def ec99905_9416_1_500 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 276701161105643273983)) ec99905_9416_1_482

@[reducible] noncomputable def ec99905_9416_1_501 :
    Nat :=
  Nat.add ec99905_9416_1_344 ec99905_9416_1_221

@[reducible] noncomputable def ec99905_9416_1_502 :
    Nat :=
  Nat.mul (nat_lit 64) ec99905_9416_1_495

@[reducible] noncomputable def ec99905_9416_1_503 :
    Nat :=
  ec99905_9416_1_435 ec99905_9416_1_122

@[reducible] noncomputable def ec99905_9416_1_504 :
    Nat :=
  ec99905_9416_1_318 ec99905_9416_1_264

@[reducible] noncomputable def ec99905_9416_1_505 :
    Nat :=
  ec99905_9416_1_315 ec99905_9416_1_264

@[reducible] noncomputable def ec99905_9416_1_506 :
    Nat :=
  ec99905_9416_1_434 ec99905_9416_1_122

@[reducible] noncomputable def ec99905_9416_1_508 :
    Nat :=
  ec99905_9416_1_315 ec99905_9416_1_273

@[reducible] noncomputable def ec99905_9416_1_509 :
    Nat :=
  ec99905_9416_1_435 ec99905_9416_1_159

@[reducible] noncomputable def ec99905_9416_1_510 :
    Nat :=
  Nat.add ec99905_9416_1_352 ec99905_9416_1_240

@[reducible] noncomputable def ec99905_9416_1_511 :
    Nat :=
  ec99905_9416_1_434 ec99905_9416_1_159

@[reducible] noncomputable def ec99905_9416_1_512 :
    Nat :=
  ec99905_9416_1_318 ec99905_9416_1_273

@[reducible] noncomputable def ec99905_9416_1_513 :
    Nat :=
  ec99905_9416_1_9 ec99905_9416_1_501

@[reducible] noncomputable def ec99905_9416_1_514 :
    Nat :=
  ec99905_9416_1_434 ec99905_9416_1_192

@[reducible] noncomputable def ec99905_9416_1_517 :
    Nat :=
  Nat.add ec99905_9416_1_274 ec99905_9416_1_326

@[reducible] noncomputable def ec99905_9416_1_519 :
    Nat :=
  ec99905_9416_1_435 ec99905_9416_1_192

@[reducible] noncomputable def ec99905_9416_1_520 :
    Nat :=
  Nat.mul (nat_lit 64) ec99905_9416_1_509

@[reducible] noncomputable def ec99905_9416_1_521 :
    Nat :=
  Nat.add ec99905_9416_1_335 ec99905_9416_1_277

@[reducible] noncomputable def ec99905_9416_1_522 :
    Nat :=
  Nat.add ec99905_9416_1_279 ec99905_9416_1_324

@[reducible] noncomputable def ec99905_9416_1_523 :
    Nat :=
  Nat.add ec99905_9416_1_283 ec99905_9416_1_339

@[reducible] noncomputable def ec99905_9416_1_527 :
    Nat :=
  ec99905_9416_1_23 ec99905_9416_1_510

@[reducible] noncomputable def ec99905_9416_1_530 :
    Nat :=
  ec99905_9416_1_434 ec99905_9416_1_207

@[reducible] noncomputable def ec99905_9416_1_531 :
    Nat :=
  Nat.mul (nat_lit 2) ec99905_9416_1_514

@[reducible] noncomputable def ec99905_9416_1_533 :
    Nat :=
  Nat.mul (nat_lit 128) ec99905_9416_1_519

@[reducible] noncomputable def ec99905_9416_1_534 :
    Nat :=
  Nat.add ec99905_9416_1_421 ec99905_9416_1_215

@[reducible] noncomputable def ec99905_9416_1_535 :
    Nat :=
  Nat.add ec99905_9416_1_236 ec99905_9416_1_406

@[reducible] noncomputable def ec99905_9416_1_537 :
    Nat :=
  ec99905_9416_1_435 ec99905_9416_1_207

@[reducible] noncomputable def ec99905_9416_1_538 :
    Nat :=
  ec99905_9416_1_434 ec99905_9416_1_227

@[reducible] noncomputable def ec99905_9416_1_539 :
    Nat :=
  ec99905_9416_1_435 ec99905_9416_1_227

@[reducible] noncomputable def ec99905_9416_1_540 :
    Nat :=
  Nat.add ec99905_9416_1_280 ec99905_9416_1_380

@[reducible] noncomputable def ec99905_9416_1_544 :
    Nat :=
  Nat.add ec99905_9416_1_330 ec99905_9416_1_340

@[reducible] noncomputable def ec99905_9416_1_545 :
    Nat :=
  ec99905_9416_1_434 ec99905_9416_1_243

@[reducible] noncomputable def ec99905_9416_1_546 :
    Nat :=
  ec99905_9416_1_435 ec99905_9416_1_243

@[reducible] noncomputable def ec99905_9416_1_550 :
    Nat :=
  Nat.add ec99905_9416_1_342 ec99905_9416_1_336

@[reducible] noncomputable def ec99905_9416_1_553 :
    Nat :=
  Nat.add ec99905_9416_1_389 ec99905_9416_1_288

@[reducible] noncomputable def ec99905_9416_1_554 :
    Nat :=
  Nat.add ec99905_9416_1_347 ec99905_9416_1_338

@[reducible] noncomputable def ec99905_9416_1_556 :
    Nat :=
  ec99905_9416_1_5 ec99905_9416_1_540

@[reducible] noncomputable def ec99905_9416_1_559 :
    Nat :=
  ec99905_9416_1_435 ec99905_9416_1_263

@[reducible] noncomputable def ec99905_9416_1_560 :
    Nat :=
  ec99905_9416_1_434 ec99905_9416_1_263

@[reducible] noncomputable def ec99905_9416_1_561 :
    Nat :=
  Nat.add ec99905_9416_1_379 ec99905_9416_1_337

@[reducible] noncomputable def ec99905_9416_1_562 :
    Nat :=
  Nat.add ec99905_9416_1_409 ec99905_9416_1_289

@[reducible] noncomputable def ec99905_9416_1_563 :
    Nat :=
  Nat.add ec99905_9416_1_321 ec99905_9416_1_371

@[reducible] noncomputable def ec99905_9416_1_564 :
    Nat :=
  ec99905_9416_1_21 ec99905_9416_1_553

@[reducible] noncomputable def ec99905_9416_1_565 :
    Nat :=
  ec99905_9416_1_21 ec99905_9416_1_554

@[reducible] noncomputable def ec99905_9416_1_567 :
    Nat :=
  ec99905_9416_1_5 ec99905_9416_1_550

@[reducible] noncomputable def ec99905_9416_1_568 :
    Nat :=
  Nat.add ec99905_9416_1_365 ec99905_9416_1_341

@[reducible] noncomputable def ec99905_9416_1_569 :
    Nat :=
  Nat.add ec99905_9416_1_382 ec99905_9416_1_351

@[reducible] noncomputable def ec99905_9416_1_570 :
    Nat :=
  Nat.add ec99905_9416_1_393 ec99905_9416_1_334

@[reducible] noncomputable def ec99905_9416_1_571 :
    Nat :=
  ec99905_9416_1_435 ec99905_9416_1_284

@[reducible] noncomputable def ec99905_9416_1_572 :
    Nat :=
  Nat.add ec99905_9416_1_396 ec99905_9416_1_331

@[reducible] noncomputable def ec99905_9416_1_573 :
    Nat :=
  ec99905_9416_1_434 ec99905_9416_1_284

@[reducible] noncomputable def ec99905_9416_1_574 :
    Nat :=
  ec99905_9416_1_11 ec99905_9416_1_561

@[reducible] noncomputable def ec99905_9416_1_575 :
    Nat :=
  ec99905_9416_1_21 ec99905_9416_1_562

@[reducible] noncomputable def ec99905_9416_1_577 :
    Nat :=
  ec99905_9416_1_434 ec99905_9416_1_308

@[reducible] noncomputable def ec99905_9416_1_579 :
    Nat :=
  ec99905_9416_1_435 ec99905_9416_1_308

@[reducible] noncomputable def ec99905_9416_1_580 :
    Nat :=
  ec99905_9416_1_5 ec99905_9416_1_568

@[reducible] noncomputable def ec99905_9416_1_582 :
    Nat :=
  ec99905_9416_1_11 ec99905_9416_1_572

@[reducible] noncomputable def ec99905_9416_1_585 :
    Nat :=
  ec99905_9416_1_21 ec99905_9416_1_569

@[reducible] noncomputable def ec99905_9416_1_587 :
    Nat :=
  Nat.add ec99905_9416_1_400 ec99905_9416_1_369

@[reducible] noncomputable def ec99905_9416_1_590 :
    Nat :=
  Nat.add ec99905_9416_1_401 ec99905_9416_1_375

@[reducible] noncomputable def ec99905_9416_1_591 :
    Nat :=
  ec99905_9416_1_434 ec99905_9416_1_327

@[reducible] noncomputable def ec99905_9416_1_594 :
    Nat :=
  Nat.mul (nat_lit 4) ec99905_9416_1_577

@[reducible] noncomputable def ec99905_9416_1_596 :
    Nat :=
  ec99905_9416_1_435 ec99905_9416_1_327

@[reducible] noncomputable def ec99905_9416_1_601 :
    Nat :=
  Nat.add ec99905_9416_1_319 ec99905_9416_1_441

@[reducible] noncomputable def ec99905_9416_1_602 :
    Nat :=
  Nat.add ec99905_9416_1_437 ec99905_9416_1_328

@[reducible] noncomputable def ec99905_9416_1_603 :
    Nat :=
  ec99905_9416_1_435 ec99905_9416_1_346

@[reducible] noncomputable def ec99905_9416_1_604 :
    Nat :=
  ec99905_9416_1_434 ec99905_9416_1_346

@[reducible] noncomputable def ec99905_9416_1_605 :
    Nat :=
  Nat.add ec99905_9416_1_322 ec99905_9416_1_447

@[reducible] noncomputable def ec99905_9416_1_606 :
    Nat :=
  ec99905_9416_1_21 ec99905_9416_1_587

@[reducible] noncomputable def ec99905_9416_1_607 :
    Nat :=
  ec99905_9416_1_21 ec99905_9416_1_590

@[reducible] noncomputable def ec99905_9416_1_608 :
    Nat :=
  ec99905_9416_1_434 ec99905_9416_1_381

@[reducible] noncomputable def ec99905_9416_1_609 :
    Nat :=
  ec99905_9416_1_435 ec99905_9416_1_381

@[reducible] noncomputable def ec99905_9416_1_610 :
    Nat :=
  Nat.add ec99905_9416_1_425 ec99905_9416_1_376

@[reducible] noncomputable def ec99905_9416_1_611 :
    Nat :=
  Nat.add ec99905_9416_1_419 ec99905_9416_1_397

@[reducible] noncomputable def ec99905_9416_1_612 :
    Nat :=
  Nat.add ec99905_9416_1_430 ec99905_9416_1_375

@[reducible] noncomputable def ec99905_9416_1_613 :
    Nat :=
  ec99905_9416_1_21 ec99905_9416_1_601

@[reducible] noncomputable def ec99905_9416_1_614 :
    Nat :=
  ec99905_9416_1_21 ec99905_9416_1_605

@[reducible] noncomputable def ec99905_9416_1_615 :
    Nat :=
  ec99905_9416_1_21 ec99905_9416_1_602

@[reducible] noncomputable def ec99905_9416_1_616 :
    Nat :=
  Nat.add ec99905_9416_1_423 ec99905_9416_1_397

@[reducible] noncomputable def ec99905_9416_1_617 :
    Nat :=
  ec99905_9416_1_435 ec99905_9416_1_390

@[reducible] noncomputable def ec99905_9416_1_618 :
    Nat :=
  ec99905_9416_1_434 ec99905_9416_1_390

@[reducible] noncomputable def ec99905_9416_1_619 :
    Nat :=
  ec99905_9416_1_21 ec99905_9416_1_612

@[reducible] noncomputable def ec99905_9416_1_620 :
    Nat :=
  ec99905_9416_1_11 ec99905_9416_1_610

@[reducible] noncomputable def ec99905_9416_1_621 :
    Nat :=
  ec99905_9416_1_21 ec99905_9416_1_611

@[reducible] noncomputable def ec99905_9416_1_622 :
    Nat :=
  ec99905_9416_1_434 ec99905_9416_1_416

@[reducible] noncomputable def ec99905_9416_1_623 :
    Nat :=
  ec99905_9416_1_435 ec99905_9416_1_416

@[reducible] noncomputable def ec99905_9416_1_624 :
    Nat :=
  ec99905_9416_1_21 ec99905_9416_1_616

@[reducible] noncomputable def ec99905_9416_1_625 :
    Nat :=
  Nat.mul (nat_lit 6) ec99905_9416_1_622

@[reducible] noncomputable def ec99905_9416_1_626 :
    Nat :=
  Nat.add ec99905_9416_1_444 ec99905_9416_1_428

@[reducible] noncomputable def ec99905_9416_1_627 :
    Nat :=
  Nat.add ec99905_9416_1_483 ec99905_9416_1_399

@[reducible] noncomputable def ec99905_9416_1_629 :
    Nat :=
  Nat.add ec99905_9416_1_445 ec99905_9416_1_422

@[reducible] noncomputable def ec99905_9416_1_630 :
    Nat :=
  Nat.add ec99905_9416_1_370 ec99905_9416_1_498

@[reducible] noncomputable def ec99905_9416_1_631 :
    Nat :=
  Nat.add ec99905_9416_1_450 ec99905_9416_1_427

@[reducible] noncomputable def ec99905_9416_1_632 :
    Nat :=
  Nat.add ec99905_9416_1_458 ec99905_9416_1_422

@[reducible] noncomputable def ec99905_9416_1_633 :
    Nat :=
  ec99905_9416_1_21 ec99905_9416_1_631

@[reducible] noncomputable def ec99905_9416_1_634 :
    Nat :=
  ec99905_9416_1_23 ec99905_9416_1_627

@[reducible] noncomputable def ec99905_9416_1_635 :
    Nat :=
  ec99905_9416_1_21 ec99905_9416_1_629

@[reducible] noncomputable def ec99905_9416_1_636 :
    Nat :=
  ec99905_9416_1_21 ec99905_9416_1_630

@[reducible] noncomputable def ec99905_9416_1_637 :
    Nat :=
  ec99905_9416_1_21 ec99905_9416_1_626

@[reducible] noncomputable def ec99905_9416_1_638 :
    Nat :=
  Nat.add ec99905_9416_1_485 ec99905_9416_1_429

@[reducible] noncomputable def ec99905_9416_1_640 :
    Nat :=
  Nat.add ec99905_9416_1_505 ec99905_9416_1_395

@[reducible] noncomputable def ec99905_9416_1_642 :
    Nat :=
  Nat.add ec99905_9416_1_372 ec99905_9416_1_513

@[reducible] noncomputable def ec99905_9416_1_644 :
    Nat :=
  ec99905_9416_1_21 ec99905_9416_1_632

@[reducible] noncomputable def ec99905_9416_1_645 :
    Nat :=
  Nat.add ec99905_9416_1_452 ec99905_9416_1_481

@[reducible] noncomputable def ec99905_9416_1_646 :
    Nat :=
  ec99905_9416_1_21 ec99905_9416_1_640

@[reducible] noncomputable def ec99905_9416_1_647 :
    Nat :=
  Nat.add ec99905_9416_1_398 ec99905_9416_1_522

@[reducible] noncomputable def ec99905_9416_1_648 :
    Nat :=
  Nat.add ec99905_9416_1_496 ec99905_9416_1_467

@[reducible] noncomputable def ec99905_9416_1_649 :
    Nat :=
  Nat.add ec99905_9416_1_567 ec99905_9416_1_317

@[reducible] noncomputable def ec99905_9416_1_650 :
    Nat :=
  Nat.add ec99905_9416_1_440 ec99905_9416_1_504

@[reducible] noncomputable def ec99905_9416_1_651 :
    Nat :=
  ec99905_9416_1_23 ec99905_9416_1_647

@[reducible] noncomputable def ec99905_9416_1_652 :
    Nat :=
  ec99905_9416_1_21 ec99905_9416_1_648

@[reducible] noncomputable def ec99905_9416_1_653 :
    Nat :=
  Nat.add ec99905_9416_1_503 ec99905_9416_1_487

@[reducible] noncomputable def ec99905_9416_1_655 :
    Nat :=
  Nat.add ec99905_9416_1_517 ec99905_9416_1_470

@[reducible] noncomputable def ec99905_9416_1_657 :
    Nat :=
  Nat.add ec99905_9416_1_523 ec99905_9416_1_460

@[reducible] noncomputable def ec99905_9416_1_658 :
    Nat :=
  ec99905_9416_1_7 ec99905_9416_1_653

@[reducible] noncomputable def ec99905_9416_1_660 :
    Nat :=
  Nat.add ec99905_9416_1_499 ec99905_9416_1_511

@[reducible] noncomputable def ec99905_9416_1_661 :
    Nat :=
  ec99905_9416_1_21 ec99905_9416_1_655

@[reducible] noncomputable def ec99905_9416_1_663 :
    Nat :=
  ec99905_9416_1_21 ec99905_9416_1_657

@[reducible] noncomputable def ec99905_9416_1_666 :
    Nat :=
  Nat.add ec99905_9416_1_486 ec99905_9416_1_531

@[reducible] noncomputable def ec99905_9416_1_667 :
    Nat :=
  Nat.add ec99905_9416_1_410 ec99905_9416_1_570

@[reducible] noncomputable def ec99905_9416_1_668 :
    Nat :=
  ec99905_9416_1_21 ec99905_9416_1_667

@[reducible] noncomputable def ec99905_9416_1_669 :
    Nat :=
  ec99905_9416_1_22 ec99905_9416_1_666

@[reducible] noncomputable def ec99905_9416_1_672 :
    Nat :=
  Nat.add ec99905_9416_1_619 ec99905_9416_1_359

@[reducible] noncomputable def ec99905_9416_1_673 :
    Nat :=
  Nat.add ec99905_9416_1_488 ec99905_9416_1_560

@[reducible] noncomputable def ec99905_9416_1_682 :
    Nat :=
  Nat.add ec99905_9416_1_624 ec99905_9416_1_356

@[reducible] noncomputable def ec99905_9416_1_692 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 14)) ec99905_9416_1_673

@[reducible] noncomputable def ec99905_9416_1_696 :
    Nat :=
  Nat.add ec99905_9416_1_404 ec99905_9416_1_620

@[reducible] noncomputable def ec99905_9416_1_698 :
    Nat :=
  Nat.add ec99905_9416_1_502 ec99905_9416_1_560

@[reducible] noncomputable def ec99905_9416_1_699 :
    Nat :=
  Nat.add ec99905_9416_1_537 ec99905_9416_1_538

@[reducible] noncomputable def ec99905_9416_1_700 :
    Nat :=
  Nat.add ec99905_9416_1_563 ec99905_9416_1_512

@[reducible] noncomputable def ec99905_9416_1_701 :
    Nat :=
  ec99905_9416_1_11 ec99905_9416_1_698

@[reducible] noncomputable def ec99905_9416_1_702 :
    Nat :=
  Nat.add ec99905_9416_1_556 ec99905_9416_1_527

@[reducible] noncomputable def ec99905_9416_1_703 :
    Nat :=
  Nat.add ec99905_9416_1_520 ec99905_9416_1_560

@[reducible] noncomputable def ec99905_9416_1_704 :
    Nat :=
  Nat.add ec99905_9416_1_545 ec99905_9416_1_530

@[reducible] noncomputable def ec99905_9416_1_705 :
    Nat :=
  ec99905_9416_1_21 ec99905_9416_1_700

@[reducible] noncomputable def ec99905_9416_1_706 :
    Nat :=
  ec99905_9416_1_7 ec99905_9416_1_699

@[reducible] noncomputable def ec99905_9416_1_707 :
    Nat :=
  Nat.add ec99905_9416_1_591 ec99905_9416_1_506

@[reducible] noncomputable def ec99905_9416_1_708 :
    Nat :=
  Nat.add ec99905_9416_1_533 ec99905_9416_1_560

@[reducible] noncomputable def ec99905_9416_1_709 :
    Nat :=
  Nat.add ec99905_9416_1_539 ec99905_9416_1_545

@[reducible] noncomputable def ec99905_9416_1_710 :
    Nat :=
  ec99905_9416_1_11 ec99905_9416_1_703

@[reducible] noncomputable def ec99905_9416_1_711 :
    Nat :=
  ec99905_9416_1_11 ec99905_9416_1_708

@[reducible] noncomputable def ec99905_9416_1_712 :
    Nat :=
  ec99905_9416_1_7 ec99905_9416_1_709

@[reducible] noncomputable def ec99905_9416_1_713 :
    Nat :=
  Nat.add ec99905_9416_1_521 ec99905_9416_1_580

@[reducible] noncomputable def ec99905_9416_1_718 :
    Nat :=
  Nat.add ec99905_9416_1_559 ec99905_9416_1_573

@[reducible] noncomputable def ec99905_9416_1_722 :
    Nat :=
  ec99905_9416_1_24 ec99905_9416_1_718

@[reducible] noncomputable def ec99905_9416_1_723 :
    Nat :=
  Nat.add ec99905_9416_1_575 ec99905_9416_1_585

@[reducible] noncomputable def ec99905_9416_1_724 :
    Nat :=
  Nat.add ec99905_9416_1_508 ec99905_9416_1_638

@[reducible] noncomputable def ec99905_9416_1_725 :
    Nat :=
  Nat.add ec99905_9416_1_613 ec99905_9416_1_564

@[reducible] noncomputable def ec99905_9416_1_726 :
    Nat :=
  Nat.add ec99905_9416_1_484 ec99905_9416_1_650

@[reducible] noncomputable def ec99905_9416_1_727 :
    Nat :=
  ec99905_9416_1_21 ec99905_9416_1_724

@[reducible] noncomputable def ec99905_9416_1_728 :
    Nat :=
  ec99905_9416_1_21 ec99905_9416_1_726

@[reducible] noncomputable def ec99905_9416_1_729 :
    Nat :=
  Nat.add ec99905_9416_1_448 ec99905_9416_1_660

@[reducible] noncomputable def ec99905_9416_1_731 :
    Nat :=
  Nat.add ec99905_9416_1_609 ec99905_9416_1_594

@[reducible] noncomputable def ec99905_9416_1_732 :
    Nat :=
  Nat.add ec99905_9416_1_604 ec99905_9416_1_608

@[reducible] noncomputable def ec99905_9416_1_734 :
    Nat :=
  ec99905_9416_1_24 ec99905_9416_1_731

@[reducible] noncomputable def ec99905_9416_1_735 :
    Nat :=
  ec99905_9416_1_22 ec99905_9416_1_729

@[reducible] noncomputable def ec99905_9416_1_736 :
    Nat :=
  Nat.add ec99905_9416_1_603 ec99905_9416_1_618

@[reducible] noncomputable def ec99905_9416_1_737 :
    Nat :=
  ec99905_9416_1_24 ec99905_9416_1_736

@[reducible] noncomputable def ec99905_9416_1_740 :
    Nat :=
  Nat.add ec99905_9416_1_574 ec99905_9416_1_633

@[reducible] noncomputable def ec99905_9416_1_741 :
    Nat :=
  Nat.add ec99905_9416_1_617 ec99905_9416_1_625

@[reducible] noncomputable def ec99905_9416_1_742 :
    Nat :=
  ec99905_9416_1_24 ec99905_9416_1_741

@[reducible] noncomputable def ec99905_9416_1_743 :
    Nat :=
  Nat.add ec99905_9416_1_637 ec99905_9416_1_614

@[reducible] noncomputable def ec99905_9416_1_744 :
    Nat :=
  Nat.add ec99905_9416_1_636 ec99905_9416_1_615

@[reducible] noncomputable def ec99905_9416_1_746 :
    Nat :=
  Nat.add ec99905_9416_1_623 ec99905_9416_1_645

@[reducible] noncomputable def ec99905_9416_1_747 :
    Nat :=
  Nat.add ec99905_9416_1_706 ec99905_9416_1_500

@[reducible] noncomputable def ec99905_9416_1_748 :
    Nat :=
  ec99905_9416_1_22 ec99905_9416_1_746

@[reducible] noncomputable def ec99905_9416_1_753 :
    Nat :=
  Nat.add ec99905_9416_1_634 ec99905_9416_1_651

@[reducible] noncomputable def ec99905_9416_1_754 :
    Nat :=
  Nat.add ec99905_9416_1_668 ec99905_9416_1_607

@[reducible] noncomputable def ec99905_9416_1_755 :
    Nat :=
  Nat.add ec99905_9416_1_661 ec99905_9416_1_621

@[reducible] noncomputable def ec99905_9416_1_756 :
    Nat :=
  Nat.add ec99905_9416_1_579 ec99905_9416_1_707

@[reducible] noncomputable def ec99905_9416_1_757 :
    Nat :=
  Nat.add ec99905_9416_1_596 ec99905_9416_1_704

@[reducible] noncomputable def ec99905_9416_1_758 :
    Nat :=
  ec99905_9416_1_7 ec99905_9416_1_756

@[reducible] noncomputable def ec99905_9416_1_759 :
    Nat :=
  ec99905_9416_1_7 ec99905_9416_1_757

@[reducible] noncomputable def ec99905_9416_1_764 :
    Nat :=
  Nat.add ec99905_9416_1_644 ec99905_9416_1_696

@[reducible] noncomputable def ec99905_9416_1_766 :
    Nat :=
  Nat.add ec99905_9416_1_705 ec99905_9416_1_635

@[reducible] noncomputable def ec99905_9416_1_768 :
    Nat :=
  Nat.add ec99905_9416_1_571 ec99905_9416_1_732

@[reducible] noncomputable def ec99905_9416_1_769 :
    Nat :=
  ec99905_9416_1_24 ec99905_9416_1_768

@[reducible] noncomputable def ec99905_9416_1_770 :
    Nat :=
  Nat.add ec99905_9416_1_649 ec99905_9416_1_713

@[reducible] noncomputable def ec99905_9416_1_771 :
    Nat :=
  Nat.add ec99905_9416_1_669 ec99905_9416_1_692

@[reducible] noncomputable def ec99905_9416_1_773 :
    Nat :=
  Nat.add ec99905_9416_1_582 ec99905_9416_1_743

@[reducible] noncomputable def ec99905_9416_1_775 :
    Nat :=
  Nat.add ec99905_9416_1_727 ec99905_9416_1_646

@[reducible] noncomputable def ec99905_9416_1_778 :
    Nat :=
  Nat.add ec99905_9416_1_710 ec99905_9416_1_701

@[reducible] noncomputable def ec99905_9416_1_780 :
    Nat :=
  Nat.add ec99905_9416_1_565 ec99905_9416_1_755

@[reducible] noncomputable def ec99905_9416_1_795 :
    Nat :=
  Nat.add ec99905_9416_1_712 ec99905_9416_1_722

@[reducible] noncomputable def ec99905_9416_1_796 :
    Nat :=
  Nat.add ec99905_9416_1_652 ec99905_9416_1_744

@[reducible] noncomputable def ec99905_9416_1_797 :
    Nat :=
  Nat.add ec99905_9416_1_672 ec99905_9416_1_740

@[reducible] noncomputable def ec99905_9416_1_800 :
    Nat :=
  Nat.add ec99905_9416_1_606 ec99905_9416_1_766

@[reducible] noncomputable def ec99905_9416_1_801 :
    Nat :=
  Nat.add ec99905_9416_1_663 ec99905_9416_1_754

@[reducible] noncomputable def ec99905_9416_1_803 :
    Nat :=
  Nat.add ec99905_9416_1_658 ec99905_9416_1_758

@[reducible] noncomputable def ec99905_9416_1_804 :
    Nat :=
  Nat.add ec99905_9416_1_702 ec99905_9416_1_753

@[reducible] noncomputable def ec99905_9416_1_808 :
    Nat :=
  Nat.add ec99905_9416_1_734 ec99905_9416_1_742

@[reducible] noncomputable def ec99905_9416_1_822 :
    Nat :=
  Nat.add ec99905_9416_1_748 ec99905_9416_1_735

@[reducible] noncomputable def ec99905_9416_1_838 :
    Nat :=
  Nat.add ec99905_9416_1_682 ec99905_9416_1_773

@[reducible] noncomputable def ec99905_9416_1_839 :
    Nat :=
  Nat.add ec99905_9416_1_711 ec99905_9416_1_778

@[reducible] noncomputable def ec99905_9416_1_841 :
    Nat :=
  Nat.add ec99905_9416_1_769 ec99905_9416_1_737

@[reducible] noncomputable def ec99905_9416_1_842 :
    Nat :=
  Nat.add ec99905_9416_1_728 ec99905_9416_1_775

@[reducible] noncomputable def ec99905_9416_1_843 :
    Nat :=
  Nat.add ec99905_9416_1_723 ec99905_9416_1_780

@[reducible] noncomputable def ec99905_9416_1_858 :
    Nat :=
  Nat.add ec99905_9416_1_725 ec99905_9416_1_801

@[reducible] noncomputable def ec99905_9416_1_859 :
    Nat :=
  Nat.add ec99905_9416_1_747 ec99905_9416_1_795

@[reducible] noncomputable def ec99905_9416_1_860 :
    Nat :=
  Nat.add ec99905_9416_1_764 ec99905_9416_1_796

@[reducible] noncomputable def ec99905_9416_1_865 :
    Nat :=
  Nat.add ec99905_9416_1_759 ec99905_9416_1_841

@[reducible] noncomputable def ec99905_9416_1_866 :
    Nat :=
  Nat.add ec99905_9416_1_771 ec99905_9416_1_839

@[reducible] noncomputable def ec99905_9416_1_869 :
    Nat :=
  Nat.add ec99905_9416_1_808 ec99905_9416_1_822

@[reducible] noncomputable def ec99905_9416_1_871 :
    Nat :=
  Nat.add ec99905_9416_1_800 ec99905_9416_1_842

@[reducible] noncomputable def ec99905_9416_1_877 :
    Nat :=
  Nat.add ec99905_9416_1_803 ec99905_9416_1_865

@[reducible] noncomputable def ec99905_9416_1_897 :
    Nat :=
  Nat.add ec99905_9416_1_869 ec99905_9416_1_866

@[reducible] noncomputable def ec99905_9416_1_901 :
    Nat :=
  Nat.add ec99905_9416_1_859 ec99905_9416_1_877

@[reducible] noncomputable def ec99905_9642_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81003282480) (nat_lit 1)

@[reducible] noncomputable def ec99905_9642_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81003282480) ec99905_9642_1_1

@[reducible] noncomputable def ec99905_9642_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81003282480) ec99905_9642_1_9

@[reducible] noncomputable def ec99905_9642_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81003282480) ec99905_9642_1_15

@[reducible] noncomputable def ec99905_9642_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81003282480) ec99905_9642_1_19

@[reducible] noncomputable def ec99905_9642_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81003282480) ec99905_9642_1_20

@[reducible] noncomputable def ec99905_9642_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81003282480) ec99905_9642_1_22

@[reducible] noncomputable def ec99905_9642_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81003282480) ec99905_9642_1_23

@[reducible] noncomputable def ec99905_9642_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81003282480) ec99905_9642_1_25

@[reducible] noncomputable def ec99905_9642_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81003282480) ec99905_9642_1_27

@[reducible] noncomputable def ec99905_9642_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81003282480) ec99905_9642_1_30

@[reducible] noncomputable def ec99905_9642_1_36 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9642_1_34

@[reducible] noncomputable def ec99905_9642_1_37 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9642_1_34

@[reducible] noncomputable def ec99905_9642_1_40 :
    Nat :=
  ec99905_9642_1_36 (nat_lit 1)

@[reducible] noncomputable def ec99905_9642_1_41 :
    Nat :=
  ec99905_9642_1_37 (nat_lit 1)

@[reducible] noncomputable def ec99905_9642_1_45 :
    Nat :=
  ec99905_9642_1_36 ec99905_9642_1_1

@[reducible] noncomputable def ec99905_9642_1_46 :
    Nat :=
  ec99905_9642_1_37 ec99905_9642_1_1

@[reducible] noncomputable def ec99905_9642_1_48 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec99905_9642_1_45

@[reducible] noncomputable def ec99905_9642_1_49 :
    Nat :=
  ec99905_9642_1_36 ec99905_9642_1_9

@[reducible] noncomputable def ec99905_9642_1_50 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_9642_1_46

@[reducible] noncomputable def ec99905_9642_1_51 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_9642_1_45

@[reducible] noncomputable def ec99905_9642_1_52 :
    Nat :=
  ec99905_9642_1_37 ec99905_9642_1_9

@[reducible] noncomputable def ec99905_9642_1_54 :
    Nat :=
  ec99905_9642_1_36 ec99905_9642_1_15

@[reducible] noncomputable def ec99905_9642_1_55 :
    Nat :=
  ec99905_9642_1_37 ec99905_9642_1_15

@[reducible] noncomputable def ec99905_9642_1_56 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 19657654271)) ec99905_9642_1_51

@[reducible] noncomputable def ec99905_9642_1_57 :
    Nat :=
  ec99905_9642_1_36 ec99905_9642_1_19

@[reducible] noncomputable def ec99905_9642_1_58 :
    Nat :=
  Nat.mul (nat_lit 65536) ec99905_9642_1_55

@[reducible] noncomputable def ec99905_9642_1_59 :
    Nat :=
  ec99905_9642_1_37 ec99905_9642_1_19

@[reducible] noncomputable def ec99905_9642_1_61 :
    Nat :=
  ec99905_9642_1_37 ec99905_9642_1_20

@[reducible] noncomputable def ec99905_9642_1_62 :
    Nat :=
  Nat.mul (nat_lit 1000) ec99905_9642_1_59

@[reducible] noncomputable def ec99905_9642_1_64 :
    Nat :=
  ec99905_9642_1_36 ec99905_9642_1_20

@[reducible] noncomputable def ec99905_9642_1_65 :
    Nat :=
  ec99905_9642_1_36 ec99905_9642_1_22

@[reducible] noncomputable def ec99905_9642_1_66 :
    Nat :=
  ec99905_9642_1_37 ec99905_9642_1_22

@[reducible] noncomputable def ec99905_9642_1_67 :
    Nat :=
  Nat.mul (nat_lit 3) ec99905_9642_1_61

@[reducible] noncomputable def ec99905_9642_1_68 :
    Nat :=
  ec99905_9642_1_37 ec99905_9642_1_23

@[reducible] noncomputable def ec99905_9642_1_69 :
    Nat :=
  ec99905_9642_1_36 ec99905_9642_1_23

@[reducible] noncomputable def ec99905_9642_1_70 :
    Nat :=
  ec99905_9642_1_36 ec99905_9642_1_25

@[reducible] noncomputable def ec99905_9642_1_71 :
    Nat :=
  ec99905_9642_1_37 ec99905_9642_1_25

@[reducible] noncomputable def ec99905_9642_1_73 :
    Nat :=
  ec99905_9642_1_37 ec99905_9642_1_27

@[reducible] noncomputable def ec99905_9642_1_74 :
    Nat :=
  ec99905_9642_1_36 ec99905_9642_1_27

@[reducible] noncomputable def ec99905_9642_1_75 :
    Nat :=
  ec99905_9642_1_36 ec99905_9642_1_30

@[reducible] noncomputable def ec99905_9642_1_76 :
    Nat :=
  ec99905_9642_1_37 ec99905_9642_1_30

@[reducible] noncomputable def ec99905_9642_1_78 :
    Nat :=
  Nat.add ec99905_9642_1_41 ec99905_9642_1_52

@[reducible] noncomputable def ec99905_9642_1_79 :
    Nat :=
  Nat.add ec99905_9642_1_67 ec99905_9642_1_40

@[reducible] noncomputable def ec99905_9642_1_80 :
    Nat :=
  Nat.add ec99905_9642_1_62 ec99905_9642_1_54

@[reducible] noncomputable def ec99905_9642_1_81 :
    Nat :=
  Nat.add ec99905_9642_1_50 ec99905_9642_1_69

@[reducible] noncomputable def ec99905_9642_1_82 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 196607)) ec99905_9642_1_80

@[reducible] noncomputable def ec99905_9642_1_83 :
    Nat :=
  Nat.add ec99905_9642_1_66 ec99905_9642_1_57

@[reducible] noncomputable def ec99905_9642_1_84 :
    Nat :=
  ec99905_9642_1_0 ec99905_9642_1_81

@[reducible] noncomputable def ec99905_9642_1_85 :
    Nat :=
  Nat.add ec99905_9642_1_74 ec99905_9642_1_48

@[reducible] noncomputable def ec99905_9642_1_86 :
    Nat :=
  ec99905_9642_1_0 ec99905_9642_1_83

@[reducible] noncomputable def ec99905_9642_1_87 :
    Nat :=
  Nat.add ec99905_9642_1_76 ec99905_9642_1_49

@[reducible] noncomputable def ec99905_9642_1_88 :
    Nat :=
  Nat.add ec99905_9642_1_68 ec99905_9642_1_65

@[reducible] noncomputable def ec99905_9642_1_89 :
    Nat :=
  Nat.add ec99905_9642_1_71 ec99905_9642_1_64

@[reducible] noncomputable def ec99905_9642_1_90 :
    Nat :=
  ec99905_9642_1_0 ec99905_9642_1_88

@[reducible] noncomputable def ec99905_9642_1_91 :
    Nat :=
  ec99905_9642_1_2 ec99905_9642_1_89

@[reducible] noncomputable def ec99905_9642_1_92 :
    Nat :=
  Nat.add ec99905_9642_1_73 ec99905_9642_1_70

@[reducible] noncomputable def ec99905_9642_1_94 :
    Nat :=
  ec99905_9642_1_2 ec99905_9642_1_92

@[reducible] noncomputable def ec99905_9642_1_95 :
    Nat :=
  Nat.add ec99905_9642_1_78 ec99905_9642_1_75

@[reducible] noncomputable def ec99905_9642_1_97 :
    Nat :=
  Nat.add ec99905_9642_1_58 ec99905_9642_1_85

@[reducible] noncomputable def ec99905_9642_1_98 :
    Nat :=
  Nat.add ec99905_9642_1_87 ec99905_9642_1_56

@[reducible] noncomputable def ec99905_9642_1_99 :
    Nat :=
  ec99905_9642_1_2 ec99905_9642_1_97

@[reducible] noncomputable def ec99905_9642_1_102 :
    Nat :=
  Nat.add ec99905_9642_1_79 ec99905_9642_1_86

@[reducible] noncomputable def ec99905_9642_1_103 :
    Nat :=
  Nat.add ec99905_9642_1_94 ec99905_9642_1_84

@[reducible] noncomputable def ec99905_9642_1_106 :
    Nat :=
  Nat.add ec99905_9642_1_82 ec99905_9642_1_102

@[reducible] noncomputable def ec99905_9642_1_107 :
    Nat :=
  Nat.add ec99905_9642_1_99 ec99905_9642_1_95

@[reducible] noncomputable def ec99905_9642_1_108 :
    Nat :=
  Nat.add ec99905_9642_1_90 ec99905_9642_1_103

@[reducible] noncomputable def ec99905_9642_1_111 :
    Nat :=
  Nat.add ec99905_9642_1_91 ec99905_9642_1_107

@[reducible] noncomputable def ec99905_9642_1_113 :
    Nat :=
  Nat.add ec99905_9642_1_98 ec99905_9642_1_108

@[reducible] noncomputable def ec99905_9642_1_125 :
    Nat :=
  Nat.add ec99905_9642_1_106 ec99905_9642_1_111

@[reducible] noncomputable def ec99905_9724_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6912280094753200) (nat_lit 1)

@[reducible] noncomputable def ec99905_9724_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)

@[reducible] noncomputable def ec99905_9724_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec99905_9724_1_6

@[reducible] noncomputable def ec99905_9724_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6912280094753200) ec99905_9724_1_0

@[reducible] noncomputable def ec99905_9724_1_21 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9724_1_15

@[reducible] noncomputable def ec99905_9724_1_23 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9724_1_15

@[reducible] noncomputable def ec99905_9724_1_25 :
    Nat :=
  ec99905_9724_1_21 (nat_lit 1)

@[reducible] noncomputable def ec99905_9724_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6912280094753200) ec99905_9724_1_18

@[reducible] noncomputable def ec99905_9724_1_35 :
    Nat :=
  ec99905_9724_1_21 ec99905_9724_1_6

@[reducible] noncomputable def ec99905_9724_1_36 :
    Nat :=
  Nat.mul (nat_lit 10) ec99905_9724_1_25

@[reducible] noncomputable def ec99905_9724_1_37 :
    Nat :=
  ec99905_9724_1_23 ec99905_9724_1_6

@[reducible] noncomputable def ec99905_9724_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6912280094753200) ec99905_9724_1_26

@[reducible] noncomputable def ec99905_9724_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6912280094753200) ec99905_9724_1_38

@[reducible] noncomputable def ec99905_9724_1_44 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_9724_1_35

@[reducible] noncomputable def ec99905_9724_1_46 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6912280094753200) ec99905_9724_1_41

@[reducible] noncomputable def ec99905_9724_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6912280094753200) ec99905_9724_1_46

@[reducible] noncomputable def ec99905_9724_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6912280094753200) ec99905_9724_1_48

@[reducible] noncomputable def ec99905_9724_1_54 :
    Nat :=
  Nat.add ec99905_9724_1_37 ec99905_9724_1_36

@[reducible] noncomputable def ec99905_9724_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6912280094753200) ec99905_9724_1_52

@[reducible] noncomputable def ec99905_9724_1_60 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec99905_9724_1_61 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6912280094753200) ec99905_9724_1_55

@[reducible] noncomputable def ec99905_9724_1_68 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6912280094753200) ec99905_9724_1_61

@[reducible] noncomputable def ec99905_9724_1_75 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6912280094753200) ec99905_9724_1_68

@[reducible] noncomputable def ec99905_9724_1_80 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6912280094753200) ec99905_9724_1_75

@[reducible] noncomputable def ec99905_9724_1_81 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6912280094753200) ec99905_9724_1_80

@[reducible] noncomputable def ec99905_9724_1_82 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6912280094753200) ec99905_9724_1_81

@[reducible] noncomputable def ec99905_9724_1_86 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6912280094753200) ec99905_9724_1_82

@[reducible] noncomputable def ec99905_9724_1_89 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6912280094753200) ec99905_9724_1_86

@[reducible] noncomputable def ec99905_9724_1_91 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6912280094753200) ec99905_9724_1_89

@[reducible] noncomputable def ec99905_9724_1_93 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9724_1_91

@[reducible] noncomputable def ec99905_9724_1_94 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9724_1_91

@[reducible] noncomputable def ec99905_9724_1_95 :
    Nat :=
  ec99905_9724_1_94 (nat_lit 1)

@[reducible] noncomputable def ec99905_9724_1_96 :
    Nat :=
  ec99905_9724_1_93 (nat_lit 1)

@[reducible] noncomputable def ec99905_9724_1_97 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_9724_1_96

@[reducible] noncomputable def ec99905_9724_1_98 :
    Nat :=
  ec99905_9724_1_93 ec99905_9724_1_0

@[reducible] noncomputable def ec99905_9724_1_99 :
    Nat :=
  Nat.mul (nat_lit 70) ec99905_9724_1_95

@[reducible] noncomputable def ec99905_9724_1_100 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_9724_1_95

@[reducible] noncomputable def ec99905_9724_1_101 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec99905_9724_1_95

@[reducible] noncomputable def ec99905_9724_1_102 :
    Nat :=
  ec99905_9724_1_94 ec99905_9724_1_0

@[reducible] noncomputable def ec99905_9724_1_103 :
    Nat :=
  ec99905_9724_1_94 ec99905_9724_1_18

@[reducible] noncomputable def ec99905_9724_1_104 :
    Nat :=
  ec99905_9724_1_93 ec99905_9724_1_18

@[reducible] noncomputable def ec99905_9724_1_105 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1677453161924429)) ec99905_9724_1_100

@[reducible] noncomputable def ec99905_9724_1_106 :
    Nat :=
  ec99905_9724_1_94 ec99905_9724_1_26

@[reducible] noncomputable def ec99905_9724_1_107 :
    Nat :=
  Nat.mul (nat_lit 595) ec99905_9724_1_103

@[reducible] noncomputable def ec99905_9724_1_108 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_9724_1_104

@[reducible] noncomputable def ec99905_9724_1_109 :
    Nat :=
  ec99905_9724_1_93 ec99905_9724_1_26

@[reducible] noncomputable def ec99905_9724_1_110 :
    Nat :=
  ec99905_9724_1_94 ec99905_9724_1_38

@[reducible] noncomputable def ec99905_9724_1_112 :
    Nat :=
  ec99905_9724_1_93 ec99905_9724_1_38

@[reducible] noncomputable def ec99905_9724_1_115 :
    Nat :=
  Nat.mul (nat_lit 1) ec99905_9724_1_110

@[reducible] noncomputable def ec99905_9724_1_116 :
    Nat :=
  ec99905_9724_1_93 ec99905_9724_1_41

@[reducible] noncomputable def ec99905_9724_1_117 :
    Nat :=
  ec99905_9724_1_94 ec99905_9724_1_41

@[reducible] noncomputable def ec99905_9724_1_119 :
    Nat :=
  ec99905_9724_1_93 ec99905_9724_1_46

@[reducible] noncomputable def ec99905_9724_1_120 :
    Nat :=
  ec99905_9724_1_94 ec99905_9724_1_46

@[reducible] noncomputable def ec99905_9724_1_121 :
    Nat :=
  Nat.mul (nat_lit 256) ec99905_9724_1_116

@[reducible] noncomputable def ec99905_9724_1_122 :
    Nat :=
  ec99905_9724_1_93 ec99905_9724_1_48

@[reducible] noncomputable def ec99905_9724_1_123 :
    Nat :=
  ec99905_9724_1_94 ec99905_9724_1_48

@[reducible] noncomputable def ec99905_9724_1_124 :
    Nat :=
  ec99905_9724_1_94 ec99905_9724_1_52

@[reducible] noncomputable def ec99905_9724_1_127 :
    Nat :=
  ec99905_9724_1_93 ec99905_9724_1_52

@[reducible] noncomputable def ec99905_9724_1_130 :
    Nat :=
  ec99905_9724_1_94 ec99905_9724_1_55

@[reducible] noncomputable def ec99905_9724_1_131 :
    Nat :=
  ec99905_9724_1_93 ec99905_9724_1_55

@[reducible] noncomputable def ec99905_9724_1_132 :
    Nat :=
  ec99905_9724_1_93 ec99905_9724_1_61

@[reducible] noncomputable def ec99905_9724_1_133 :
    Nat :=
  ec99905_9724_1_94 ec99905_9724_1_61

@[reducible] noncomputable def ec99905_9724_1_135 :
    Nat :=
  ec99905_9724_1_93 ec99905_9724_1_68

@[reducible] noncomputable def ec99905_9724_1_136 :
    Nat :=
  ec99905_9724_1_94 ec99905_9724_1_68

@[reducible] noncomputable def ec99905_9724_1_137 :
    Nat :=
  ec99905_9724_1_93 ec99905_9724_1_75

@[reducible] noncomputable def ec99905_9724_1_138 :
    Nat :=
  ec99905_9724_1_94 ec99905_9724_1_75

@[reducible] noncomputable def ec99905_9724_1_139 :
    Nat :=
  Nat.mul (nat_lit 65536) ec99905_9724_1_137

@[reducible] noncomputable def ec99905_9724_1_140 :
    Nat :=
  ec99905_9724_1_94 ec99905_9724_1_80

@[reducible] noncomputable def ec99905_9724_1_141 :
    Nat :=
  ec99905_9724_1_93 ec99905_9724_1_80

@[reducible] noncomputable def ec99905_9724_1_142 :
    Nat :=
  Nat.mul (nat_lit 1000) ec99905_9724_1_141

@[reducible] noncomputable def ec99905_9724_1_143 :
    Nat :=
  ec99905_9724_1_93 ec99905_9724_1_81

@[reducible] noncomputable def ec99905_9724_1_144 :
    Nat :=
  ec99905_9724_1_94 ec99905_9724_1_81

@[reducible] noncomputable def ec99905_9724_1_145 :
    Nat :=
  ec99905_9724_1_93 ec99905_9724_1_82

@[reducible] noncomputable def ec99905_9724_1_146 :
    Nat :=
  Nat.mul (nat_lit 10) ec99905_9724_1_143

@[reducible] noncomputable def ec99905_9724_1_147 :
    Nat :=
  ec99905_9724_1_94 ec99905_9724_1_82

@[reducible] noncomputable def ec99905_9724_1_148 :
    Nat :=
  ec99905_9724_1_94 ec99905_9724_1_86

@[reducible] noncomputable def ec99905_9724_1_149 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_9724_1_147

@[reducible] noncomputable def ec99905_9724_1_150 :
    Nat :=
  ec99905_9724_1_93 ec99905_9724_1_86

@[reducible] noncomputable def ec99905_9724_1_151 :
    Nat :=
  ec99905_9724_1_93 ec99905_9724_1_89

@[reducible] noncomputable def ec99905_9724_1_152 :
    Nat :=
  ec99905_9724_1_94 ec99905_9724_1_89

@[reducible] noncomputable def ec99905_9724_1_153 :
    Nat :=
  ec99905_9724_1_7 ec99905_9724_1_149

@[reducible] noncomputable def ec99905_9724_1_155 :
    Nat :=
  Nat.add ec99905_9724_1_108 ec99905_9724_1_99

@[reducible] noncomputable def ec99905_9724_1_156 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 850)) ec99905_9724_1_155

@[reducible] noncomputable def ec99905_9724_1_158 :
    Nat :=
  Nat.add ec99905_9724_1_112 ec99905_9724_1_103

@[reducible] noncomputable def ec99905_9724_1_159 :
    Nat :=
  ec99905_9724_1_7 ec99905_9724_1_158

@[reducible] noncomputable def ec99905_9724_1_160 :
    Nat :=
  Nat.add ec99905_9724_1_97 ec99905_9724_1_123

@[reducible] noncomputable def ec99905_9724_1_161 :
    Nat :=
  Nat.add ec99905_9724_1_121 ec99905_9724_1_107

@[reducible] noncomputable def ec99905_9724_1_162 :
    Nat :=
  ec99905_9724_1_1 ec99905_9724_1_160

@[reducible] noncomputable def ec99905_9724_1_163 :
    Nat :=
  Nat.add ec99905_9724_1_130 ec99905_9724_1_101

@[reducible] noncomputable def ec99905_9724_1_164 :
    Nat :=
  Nat.add ec99905_9724_1_115 ec99905_9724_1_117

@[reducible] noncomputable def ec99905_9724_1_165 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 99)) ec99905_9724_1_161

@[reducible] noncomputable def ec99905_9724_1_166 :
    Nat :=
  Nat.add ec99905_9724_1_122 ec99905_9724_1_120

@[reducible] noncomputable def ec99905_9724_1_168 :
    Nat :=
  ec99905_9724_1_1 ec99905_9724_1_166

@[reducible] noncomputable def ec99905_9724_1_169 :
    Nat :=
  Nat.add ec99905_9724_1_140 ec99905_9724_1_106

@[reducible] noncomputable def ec99905_9724_1_170 :
    Nat :=
  Nat.add ec99905_9724_1_131 ec99905_9724_1_124

@[reducible] noncomputable def ec99905_9724_1_171 :
    Nat :=
  Nat.add ec99905_9724_1_151 ec99905_9724_1_102

@[reducible] noncomputable def ec99905_9724_1_172 :
    Nat :=
  ec99905_9724_1_3 ec99905_9724_1_170

@[reducible] noncomputable def ec99905_9724_1_173 :
    Nat :=
  Nat.add ec99905_9724_1_119 ec99905_9724_1_140

@[reducible] noncomputable def ec99905_9724_1_174 :
    Nat :=
  ec99905_9724_1_7 ec99905_9724_1_171

@[reducible] noncomputable def ec99905_9724_1_175 :
    Nat :=
  ec99905_9724_1_1 ec99905_9724_1_173

@[reducible] noncomputable def ec99905_9724_1_176 :
    Nat :=
  Nat.add ec99905_9724_1_135 ec99905_9724_1_133

@[reducible] noncomputable def ec99905_9724_1_177 :
    Nat :=
  Nat.add ec99905_9724_1_127 ec99905_9724_1_144

@[reducible] noncomputable def ec99905_9724_1_179 :
    Nat :=
  ec99905_9724_1_7 ec99905_9724_1_176

@[reducible] noncomputable def ec99905_9724_1_180 :
    Nat :=
  ec99905_9724_1_3 ec99905_9724_1_177

@[reducible] noncomputable def ec99905_9724_1_181 :
    Nat :=
  Nat.add ec99905_9724_1_142 ec99905_9724_1_138

@[reducible] noncomputable def ec99905_9724_1_182 :
    Nat :=
  Nat.add ec99905_9724_1_132 ec99905_9724_1_152

@[reducible] noncomputable def ec99905_9724_1_183 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 16777215999)) ec99905_9724_1_181

@[reducible] noncomputable def ec99905_9724_1_184 :
    Nat :=
  ec99905_9724_1_7 ec99905_9724_1_182

@[reducible] noncomputable def ec99905_9724_1_185 :
    Nat :=
  Nat.add ec99905_9724_1_146 ec99905_9724_1_148

@[reducible] noncomputable def ec99905_9724_1_186 :
    Nat :=
  Nat.add ec99905_9724_1_145 ec99905_9724_1_150

@[reducible] noncomputable def ec99905_9724_1_187 :
    Nat :=
  ec99905_9724_1_7 ec99905_9724_1_185

@[reducible] noncomputable def ec99905_9724_1_188 :
    Nat :=
  Nat.add ec99905_9724_1_109 ec99905_9724_1_164

@[reducible] noncomputable def ec99905_9724_1_189 :
    Nat :=
  Nat.add ec99905_9724_1_165 ec99905_9724_1_105

@[reducible] noncomputable def ec99905_9724_1_190 :
    Nat :=
  ec99905_9724_1_7 ec99905_9724_1_188

@[reducible] noncomputable def ec99905_9724_1_191 :
    Nat :=
  Nat.add ec99905_9724_1_98 ec99905_9724_1_169

@[reducible] noncomputable def ec99905_9724_1_193 :
    Nat :=
  ec99905_9724_1_7 ec99905_9724_1_191

@[reducible] noncomputable def ec99905_9724_1_195 :
    Nat :=
  Nat.add ec99905_9724_1_139 ec99905_9724_1_163

@[reducible] noncomputable def ec99905_9724_1_196 :
    Nat :=
  ec99905_9724_1_3 ec99905_9724_1_195

@[reducible] noncomputable def ec99905_9724_1_198 :
    Nat :=
  Nat.add ec99905_9724_1_156 ec99905_9724_1_168

@[reducible] noncomputable def ec99905_9724_1_199 :
    Nat :=
  Nat.add ec99905_9724_1_186 ec99905_9724_1_136

@[reducible] noncomputable def ec99905_9724_1_200 :
    Nat :=
  ec99905_9724_1_7 ec99905_9724_1_199

@[reducible] noncomputable def ec99905_9724_1_201 :
    Nat :=
  Nat.add ec99905_9724_1_153 ec99905_9724_1_184

@[reducible] noncomputable def ec99905_9724_1_202 :
    Nat :=
  Nat.add ec99905_9724_1_172 ec99905_9724_1_179

@[reducible] noncomputable def ec99905_9724_1_204 :
    Nat :=
  Nat.add ec99905_9724_1_175 ec99905_9724_1_180

@[reducible] noncomputable def ec99905_9724_1_206 :
    Nat :=
  Nat.add ec99905_9724_1_174 ec99905_9724_1_196

@[reducible] noncomputable def ec99905_9724_1_207 :
    Nat :=
  Nat.add ec99905_9724_1_187 ec99905_9724_1_190

@[reducible] noncomputable def ec99905_9724_1_208 :
    Nat :=
  Nat.add ec99905_9724_1_183 ec99905_9724_1_200

@[reducible] noncomputable def ec99905_9724_1_209 :
    Nat :=
  Nat.add ec99905_9724_1_159 ec99905_9724_1_204

@[reducible] noncomputable def ec99905_9724_1_211 :
    Nat :=
  Nat.add ec99905_9724_1_189 ec99905_9724_1_198

@[reducible] noncomputable def ec99905_9724_1_212 :
    Nat :=
  Nat.add ec99905_9724_1_193 ec99905_9724_1_201

@[reducible] noncomputable def ec99905_9724_1_214 :
    Nat :=
  Nat.add ec99905_9724_1_162 ec99905_9724_1_208

@[reducible] noncomputable def ec99905_9724_1_219 :
    Nat :=
  Nat.add ec99905_9724_1_207 ec99905_9724_1_209

@[reducible] noncomputable def ec99905_9724_1_221 :
    Nat :=
  Nat.add ec99905_9724_1_206 ec99905_9724_1_212

@[reducible] noncomputable def ec99905_9724_1_222 :
    Nat :=
  Nat.add ec99905_9724_1_202 ec99905_9724_1_214

@[reducible] noncomputable def ec99905_9724_1_240 :
    Nat :=
  Nat.add ec99905_9724_1_211 ec99905_9724_1_222

@[reducible] noncomputable def ec99905_9724_1_241 :
    Nat :=
  Nat.add ec99905_9724_1_219 ec99905_9724_1_221

@[reducible] noncomputable def ec99905_9818_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26731083214500) ec99905_9818_1_10

@[reducible] noncomputable def ec99905_9818_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26731083214500) ec99905_9818_1_15

@[reducible] noncomputable def ec99905_9818_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26731083214500) ec99905_9818_1_21

@[reducible] noncomputable def ec99905_9818_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26731083214500) ec99905_9818_1_23

@[reducible] noncomputable def ec99905_9818_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26731083214500) ec99905_9818_1_25

@[reducible] noncomputable def ec99905_9818_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26731083214500) ec99905_9818_1_26

@[reducible] noncomputable def ec99905_9818_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26731083214500) ec99905_9818_1_29

@[reducible] noncomputable def ec99905_9818_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26731083214500) ec99905_9818_1_31

@[reducible] noncomputable def ec99905_9818_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26731083214500) ec99905_9818_1_35

@[reducible] noncomputable def ec99905_9818_1_46 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26731083214500) ec99905_9818_1_39

@[reducible] noncomputable def ec99905_9818_1_49 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26731083214500) ec99905_9818_1_46

@[reducible] noncomputable def ec99905_9818_1_50 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9818_1_49

@[reducible] noncomputable def ec99905_9818_1_52 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9818_1_49

@[reducible] noncomputable def ec99905_9818_1_53 :
    Nat :=
  ec99905_9818_1_50 (nat_lit 1)

@[reducible] noncomputable def ec99905_9818_1_54 :
    Nat :=
  ec99905_9818_1_52 (nat_lit 1)

@[reducible] noncomputable def ec99905_9818_1_56 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec99905_9818_1_54

@[reducible] noncomputable def ec99905_9818_1_57 :
    Nat :=
  ec99905_9818_1_52 ec99905_9818_1_3

@[reducible] noncomputable def ec99905_9818_1_58 :
    Nat :=
  Nat.add (nat_lit 0) ec99905_9818_1_54

@[reducible] noncomputable def ec99905_9818_1_59 :
    Nat :=
  Nat.mul (nat_lit 100) ec99905_9818_1_53

@[reducible] noncomputable def ec99905_9818_1_60 :
    Nat :=
  ec99905_9818_1_50 ec99905_9818_1_3

@[reducible] noncomputable def ec99905_9818_1_62 :
    Nat :=
  ec99905_9818_1_52 ec99905_9818_1_10

@[reducible] noncomputable def ec99905_9818_1_63 :
    Nat :=
  ec99905_9818_1_50 ec99905_9818_1_10

@[reducible] noncomputable def ec99905_9818_1_65 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 6487025909759)) ec99905_9818_1_58

@[reducible] noncomputable def ec99905_9818_1_66 :
    Nat :=
  ec99905_9818_1_52 ec99905_9818_1_15

@[reducible] noncomputable def ec99905_9818_1_69 :
    Nat :=
  ec99905_9818_1_50 ec99905_9818_1_15

@[reducible] noncomputable def ec99905_9818_1_70 :
    Nat :=
  ec99905_9818_1_52 ec99905_9818_1_21

@[reducible] noncomputable def ec99905_9818_1_71 :
    Nat :=
  ec99905_9818_1_50 ec99905_9818_1_21

@[reducible] noncomputable def ec99905_9818_1_73 :
    Nat :=
  ec99905_9818_1_52 ec99905_9818_1_23

@[reducible] noncomputable def ec99905_9818_1_74 :
    Nat :=
  ec99905_9818_1_50 ec99905_9818_1_23

@[reducible] noncomputable def ec99905_9818_1_75 :
    Nat :=
  ec99905_9818_1_52 ec99905_9818_1_25

@[reducible] noncomputable def ec99905_9818_1_76 :
    Nat :=
  ec99905_9818_1_50 ec99905_9818_1_25

@[reducible] noncomputable def ec99905_9818_1_77 :
    Nat :=
  ec99905_9818_1_52 ec99905_9818_1_26

@[reducible] noncomputable def ec99905_9818_1_78 :
    Nat :=
  ec99905_9818_1_50 ec99905_9818_1_26

@[reducible] noncomputable def ec99905_9818_1_79 :
    Nat :=
  ec99905_9818_1_50 ec99905_9818_1_29

@[reducible] noncomputable def ec99905_9818_1_80 :
    Nat :=
  ec99905_9818_1_52 ec99905_9818_1_29

@[reducible] noncomputable def ec99905_9818_1_81 :
    Nat :=
  ec99905_9818_1_50 ec99905_9818_1_31

@[reducible] noncomputable def ec99905_9818_1_82 :
    Nat :=
  ec99905_9818_1_52 ec99905_9818_1_31

@[reducible] noncomputable def ec99905_9818_1_83 :
    Nat :=
  ec99905_9818_1_50 ec99905_9818_1_35

@[reducible] noncomputable def ec99905_9818_1_84 :
    Nat :=
  ec99905_9818_1_52 ec99905_9818_1_35

@[reducible] noncomputable def ec99905_9818_1_85 :
    Nat :=
  ec99905_9818_1_50 ec99905_9818_1_39

@[reducible] noncomputable def ec99905_9818_1_86 :
    Nat :=
  Nat.mul (nat_lit 65536) ec99905_9818_1_83

@[reducible] noncomputable def ec99905_9818_1_87 :
    Nat :=
  ec99905_9818_1_52 ec99905_9818_1_39

@[reducible] noncomputable def ec99905_9818_1_88 :
    Nat :=
  ec99905_9818_1_52 ec99905_9818_1_46

@[reducible] noncomputable def ec99905_9818_1_89 :
    Nat :=
  Nat.mul (nat_lit 1000) ec99905_9818_1_85

@[reducible] noncomputable def ec99905_9818_1_90 :
    Nat :=
  ec99905_9818_1_50 ec99905_9818_1_46

@[reducible] noncomputable def ec99905_9818_1_91 :
    Nat :=
  Nat.mul (nat_lit 1000) ec99905_9818_1_90

@[reducible] noncomputable def ec99905_9818_1_92 :
    Nat :=
  Nat.mul (nat_lit 10) ec99905_9818_1_88

@[reducible] noncomputable def ec99905_9818_1_94 :
    Nat :=
  Nat.add ec99905_9818_1_59 ec99905_9818_1_62

@[reducible] noncomputable def ec99905_9818_1_95 :
    Nat :=
  Nat.add ec99905_9818_1_63 ec99905_9818_1_57

@[reducible] noncomputable def ec99905_9818_1_96 :
    Nat :=
  ec99905_9818_1_1 ec99905_9818_1_94

@[reducible] noncomputable def ec99905_9818_1_97 :
    Nat :=
  ec99905_9818_1_1 ec99905_9818_1_95

@[reducible] noncomputable def ec99905_9818_1_98 :
    Nat :=
  Nat.add ec99905_9818_1_70 ec99905_9818_1_56

@[reducible] noncomputable def ec99905_9818_1_99 :
    Nat :=
  Nat.add ec99905_9818_1_71 ec99905_9818_1_66

@[reducible] noncomputable def ec99905_9818_1_100 :
    Nat :=
  ec99905_9818_1_0 ec99905_9818_1_99

@[reducible] noncomputable def ec99905_9818_1_101 :
    Nat :=
  Nat.add ec99905_9818_1_60 ec99905_9818_1_87

@[reducible] noncomputable def ec99905_9818_1_102 :
    Nat :=
  Nat.add ec99905_9818_1_76 ec99905_9818_1_78

@[reducible] noncomputable def ec99905_9818_1_103 :
    Nat :=
  Nat.add ec99905_9818_1_74 ec99905_9818_1_80

@[reducible] noncomputable def ec99905_9818_1_104 :
    Nat :=
  ec99905_9818_1_1 ec99905_9818_1_101

@[reducible] noncomputable def ec99905_9818_1_105 :
    Nat :=
  Nat.add ec99905_9818_1_69 ec99905_9818_1_88

@[reducible] noncomputable def ec99905_9818_1_106 :
    Nat :=
  Nat.add ec99905_9818_1_82 ec99905_9818_1_77

@[reducible] noncomputable def ec99905_9818_1_107 :
    Nat :=
  ec99905_9818_1_0 ec99905_9818_1_105

@[reducible] noncomputable def ec99905_9818_1_108 :
    Nat :=
  Nat.add ec99905_9818_1_91 ec99905_9818_1_75

@[reducible] noncomputable def ec99905_9818_1_110 :
    Nat :=
  Nat.add ec99905_9818_1_65 ec99905_9818_1_97

@[reducible] noncomputable def ec99905_9818_1_111 :
    Nat :=
  Nat.add ec99905_9818_1_81 ec99905_9818_1_92

@[reducible] noncomputable def ec99905_9818_1_112 :
    Nat :=
  Nat.add ec99905_9818_1_89 ec99905_9818_1_84

@[reducible] noncomputable def ec99905_9818_1_113 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 64880639)) ec99905_9818_1_112

@[reducible] noncomputable def ec99905_9818_1_114 :
    Nat :=
  Nat.add ec99905_9818_1_86 ec99905_9818_1_98

@[reducible] noncomputable def ec99905_9818_1_116 :
    Nat :=
  ec99905_9818_1_0 ec99905_9818_1_114

@[reducible] noncomputable def ec99905_9818_1_117 :
    Nat :=
  Nat.add ec99905_9818_1_102 ec99905_9818_1_73

@[reducible] noncomputable def ec99905_9818_1_119 :
    Nat :=
  Nat.add ec99905_9818_1_79 ec99905_9818_1_106

@[reducible] noncomputable def ec99905_9818_1_120 :
    Nat :=
  Nat.add ec99905_9818_1_96 ec99905_9818_1_113

@[reducible] noncomputable def ec99905_9818_1_122 :
    Nat :=
  Nat.add ec99905_9818_1_103 ec99905_9818_1_110

@[reducible] noncomputable def ec99905_9818_1_123 :
    Nat :=
  Nat.add ec99905_9818_1_111 ec99905_9818_1_104

@[reducible] noncomputable def ec99905_9818_1_124 :
    Nat :=
  Nat.add ec99905_9818_1_107 ec99905_9818_1_116

@[reducible] noncomputable def ec99905_9818_1_127 :
    Nat :=
  Nat.add ec99905_9818_1_100 ec99905_9818_1_120

@[reducible] noncomputable def ec99905_9818_1_128 :
    Nat :=
  Nat.add ec99905_9818_1_117 ec99905_9818_1_119

@[reducible] noncomputable def ec99905_9818_1_129 :
    Nat :=
  Nat.add ec99905_9818_1_108 ec99905_9818_1_123

@[reducible] noncomputable def ec99905_9818_1_134 :
    Nat :=
  Nat.add ec99905_9818_1_122 ec99905_9818_1_127

@[reducible] noncomputable def ec99905_9818_1_136 :
    Nat :=
  Nat.add ec99905_9818_1_124 ec99905_9818_1_128

@[reducible] noncomputable def ec99905_9818_1_151 :
    Nat :=
  Nat.add ec99905_9818_1_129 ec99905_9818_1_136

/-! ## Terminal compilation -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Mobile_Steps
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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
open PolyAction MatrixApprox Compiler
open Real (exp log)
open Arith

variable {t r : ℝ}
  {K : Type}
  [NormedField K]
  [CharZero K]

@[reducible] noncomputable def ec48820_1754_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3459462894000) (nat_lit 1)

@[reducible] noncomputable def ec48820_1754_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3459462894000) ec48820_1754_1_3

@[reducible] noncomputable def ec48820_1754_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3459462894000) ec48820_1754_1_11

@[reducible] noncomputable def ec48820_1754_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3459462894000) ec48820_1754_1_16

@[reducible] noncomputable def ec48820_1754_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3459462894000) ec48820_1754_1_19

@[reducible] noncomputable def ec48820_1754_1_21 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3459462894000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3459462894000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3459462894000) (nat_lit 1) ec48820_1754_1_12 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3459462894000))

@[reducible] noncomputable def ec48820_1754_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3459462894000) ec48820_1754_1_20

@[reducible] noncomputable def ec48820_1754_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3459462894000) ec48820_1754_1_23

@[reducible] noncomputable def ec48820_1754_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3459462894000) ec48820_1754_1_25

@[reducible] noncomputable def ec48820_1754_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3459462894000) ec48820_1754_1_26

@[reducible] noncomputable def ec48820_1754_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3459462894000) ec48820_1754_1_28

@[reducible] noncomputable def ec48820_1754_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3459462894000) ec48820_1754_1_32

@[reducible] noncomputable def ec48820_1754_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3459462894000) ec48820_1754_1_34

@[reducible] noncomputable def ec48820_1754_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3459462894000) ec48820_1754_1_39

@[reducible] noncomputable def ec48820_1754_1_43 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3459462894000) ec48820_1754_1_41

@[reducible] noncomputable def ec48820_1754_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3459462894000) ec48820_1754_1_43

@[reducible] noncomputable def ec48820_1754_1_46 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3459462894000) ec48820_1754_1_45

@[reducible] noncomputable def ec48820_1754_1_47 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48820_1754_1_46

@[reducible] noncomputable def ec48820_1754_1_48 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_1754_1_46

@[reducible] noncomputable def ec48820_1754_1_49 :
    Nat :=
  ec48820_1754_1_48 (nat_lit 1)

@[reducible] noncomputable def ec48820_1754_1_50 :
    Nat :=
  ec48820_1754_1_47 (nat_lit 1)

@[reducible] noncomputable def ec48820_1754_1_51 :
    Nat :=
  Nat.mul (nat_lit 100) ec48820_1754_1_50

@[reducible] noncomputable def ec48820_1754_1_52 :
    Nat :=
  Nat.mul (nat_lit 70) ec48820_1754_1_49

@[reducible] noncomputable def ec48820_1754_1_53 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3459462894000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3459462894000) ec48820_1754_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3459462894000) ec48820_1754_1_3 ec48820_1754_1_31 ec48820_1754_1_21

@[reducible] noncomputable def ec48820_1754_1_54 :
    Nat :=
  ec48820_1754_1_48 ec48820_1754_1_3

@[reducible] noncomputable def ec48820_1754_1_55 :
    Nat :=
  ec48820_1754_1_47 ec48820_1754_1_3

@[reducible] noncomputable def ec48820_1754_1_56 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec48820_1754_1_49

@[reducible] noncomputable def ec48820_1754_1_57 :
    Nat :=
  Nat.add (nat_lit 0) ec48820_1754_1_49

@[reducible] noncomputable def ec48820_1754_1_59 :
    Nat :=
  Nat.mul (nat_lit 100) ec48820_1754_1_55

@[reducible] noncomputable def ec48820_1754_1_60 :
    Nat :=
  ec48820_1754_1_47 ec48820_1754_1_11

@[reducible] noncomputable def ec48820_1754_1_61 :
    Nat :=
  Nat.mul (nat_lit 595) ec48820_1754_1_54

@[reducible] noncomputable def ec48820_1754_1_62 :
    Nat :=
  ec48820_1754_1_48 ec48820_1754_1_11

@[reducible] noncomputable def ec48820_1754_1_63 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 825438967629)) ec48820_1754_1_57

@[reducible] noncomputable def ec48820_1754_1_64 :
    Nat :=
  ec48820_1754_1_47 ec48820_1754_1_16

@[reducible] noncomputable def ec48820_1754_1_65 :
    Nat :=
  ec48820_1754_1_48 ec48820_1754_1_16

@[reducible] noncomputable def ec48820_1754_1_67 :
    Nat :=
  ec48820_1754_1_47 ec48820_1754_1_19

@[reducible] noncomputable def ec48820_1754_1_68 :
    Nat :=
  ec48820_1754_1_48 ec48820_1754_1_19

@[reducible] noncomputable def ec48820_1754_1_69 :
    Nat :=
  ec48820_1754_1_47 ec48820_1754_1_20

@[reducible] noncomputable def ec48820_1754_1_71 :
    Nat :=
  ec48820_1754_1_48 ec48820_1754_1_20

@[reducible] noncomputable def ec48820_1754_1_72 :
    Nat :=
  ec48820_1754_1_48 ec48820_1754_1_23

@[reducible] noncomputable def ec48820_1754_1_73 :
    Nat :=
  ec48820_1754_1_47 ec48820_1754_1_23

@[reducible] noncomputable def ec48820_1754_1_74 :
    Nat :=
  ec48820_1754_1_47 ec48820_1754_1_25

@[reducible] noncomputable def ec48820_1754_1_75 :
    Nat :=
  ec48820_1754_1_48 ec48820_1754_1_25

@[reducible] noncomputable def ec48820_1754_1_76 :
    Nat :=
  ec48820_1754_1_47 ec48820_1754_1_26

@[reducible] noncomputable def ec48820_1754_1_77 :
    Nat :=
  ec48820_1754_1_48 ec48820_1754_1_26

@[reducible] noncomputable def ec48820_1754_1_78 :
    Nat :=
  Nat.mul (nat_lit 65536) ec48820_1754_1_76

@[reducible] noncomputable def ec48820_1754_1_79 :
    Nat :=
  ec48820_1754_1_48 ec48820_1754_1_28

@[reducible] noncomputable def ec48820_1754_1_80 :
    Nat :=
  ec48820_1754_1_47 ec48820_1754_1_28

@[reducible] noncomputable def ec48820_1754_1_81 :
    Nat :=
  ec48820_1754_1_48 ec48820_1754_1_32

@[reducible] noncomputable def ec48820_1754_1_82 :
    Nat :=
  ec48820_1754_1_47 ec48820_1754_1_32

@[reducible] noncomputable def ec48820_1754_1_83 :
    Nat :=
  Nat.mul (nat_lit 10) ec48820_1754_1_80

@[reducible] noncomputable def ec48820_1754_1_84 :
    Nat :=
  ec48820_1754_1_47 ec48820_1754_1_34

@[reducible] noncomputable def ec48820_1754_1_85 :
    Nat :=
  ec48820_1754_1_48 ec48820_1754_1_34

@[reducible] noncomputable def ec48820_1754_1_86 :
    Nat :=
  ec48820_1754_1_47 ec48820_1754_1_39

@[reducible] noncomputable def ec48820_1754_1_87 :
    Nat :=
  ec48820_1754_1_48 ec48820_1754_1_39

@[reducible] noncomputable def ec48820_1754_1_88 :
    Nat :=
  ec48820_1754_1_48 ec48820_1754_1_41

@[reducible] noncomputable def ec48820_1754_1_89 :
    Nat :=
  ec48820_1754_1_47 ec48820_1754_1_41

@[reducible] noncomputable def ec48820_1754_1_90 :
    Nat :=
  Nat.mul (nat_lit 2) ec48820_1754_1_88

@[reducible] noncomputable def ec48820_1754_1_91 :
    Nat :=
  ec48820_1754_1_48 ec48820_1754_1_43

@[reducible] noncomputable def ec48820_1754_1_92 :
    Nat :=
  ec48820_1754_1_47 ec48820_1754_1_43

@[reducible] noncomputable def ec48820_1754_1_93 :
    Nat :=
  ec48820_1754_1_48 ec48820_1754_1_45

@[reducible] noncomputable def ec48820_1754_1_94 :
    Nat :=
  ec48820_1754_1_47 ec48820_1754_1_45

@[reducible] noncomputable def ec48820_1754_1_95 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3459462894000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3459462894000) ec48820_1754_1_11) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3459462894000) ec48820_1754_1_11 ec48820_1754_1_33 ec48820_1754_1_53

@[reducible] noncomputable def ec48820_1754_1_96 :
    Nat :=
  Nat.mul (nat_lit 2) ec48820_1754_1_93

@[reducible] noncomputable def ec48820_1754_1_97 :
    Nat :=
  Nat.mul (nat_lit 256) ec48820_1754_1_94

@[reducible] noncomputable def ec48820_1754_1_98 :
    Nat :=
  Nat.add ec48820_1754_1_59 ec48820_1754_1_52

@[reducible] noncomputable def ec48820_1754_1_99 :
    Nat :=
  Nat.add ec48820_1754_1_51 ec48820_1754_1_65

@[reducible] noncomputable def ec48820_1754_1_100 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 850)) ec48820_1754_1_98

@[reducible] noncomputable def ec48820_1754_1_101 :
    Nat :=
  Nat.add ec48820_1754_1_64 ec48820_1754_1_62

@[reducible] noncomputable def ec48820_1754_1_102 :
    Nat :=
  ec48820_1754_1_1 ec48820_1754_1_99

@[reducible] noncomputable def ec48820_1754_1_103 :
    Nat :=
  ec48820_1754_1_1 ec48820_1754_1_101

@[reducible] noncomputable def ec48820_1754_1_105 :
    Nat :=
  Nat.add ec48820_1754_1_75 ec48820_1754_1_56

@[reducible] noncomputable def ec48820_1754_1_106 :
    Nat :=
  Nat.add ec48820_1754_1_69 ec48820_1754_1_73

@[reducible] noncomputable def ec48820_1754_1_107 :
    Nat :=
  Nat.add ec48820_1754_1_60 ec48820_1754_1_79

@[reducible] noncomputable def ec48820_1754_1_108 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3459462894000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3459462894000) ec48820_1754_1_16) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3459462894000) ec48820_1754_1_16 ec48820_1754_1_27 ec48820_1754_1_95

@[reducible] noncomputable def ec48820_1754_1_109 :
    Nat :=
  Nat.add ec48820_1754_1_74 ec48820_1754_1_71

@[reducible] noncomputable def ec48820_1754_1_110 :
    Nat :=
  ec48820_1754_1_1 ec48820_1754_1_107

@[reducible] noncomputable def ec48820_1754_1_111 :
    Nat :=
  ec48820_1754_1_2 ec48820_1754_1_109

@[reducible] noncomputable def ec48820_1754_1_112 :
    Nat :=
  Nat.add ec48820_1754_1_89 ec48820_1754_1_54

@[reducible] noncomputable def ec48820_1754_1_113 :
    Nat :=
  Nat.add ec48820_1754_1_67 ec48820_1754_1_85

@[reducible] noncomputable def ec48820_1754_1_114 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 25599)) ec48820_1754_1_112

@[reducible] noncomputable def ec48820_1754_1_115 :
    Nat :=
  Nat.add ec48820_1754_1_82 ec48820_1754_1_72

@[reducible] noncomputable def ec48820_1754_1_116 :
    Nat :=
  ec48820_1754_1_2 ec48820_1754_1_113

@[reducible] noncomputable def ec48820_1754_1_117 :
    Nat :=
  ec48820_1754_1_2 ec48820_1754_1_115

@[reducible] noncomputable def ec48820_1754_1_118 :
    Nat :=
  Nat.add ec48820_1754_1_97 ec48820_1754_1_61

@[reducible] noncomputable def ec48820_1754_1_119 :
    Nat :=
  Nat.add ec48820_1754_1_83 ec48820_1754_1_77

@[reducible] noncomputable def ec48820_1754_1_120 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 99)) ec48820_1754_1_118

@[reducible] noncomputable def ec48820_1754_1_121 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 838860799)) ec48820_1754_1_119

@[reducible] noncomputable def ec48820_1754_1_122 :
    Nat :=
  Nat.add ec48820_1754_1_81 ec48820_1754_1_87

@[reducible] noncomputable def ec48820_1754_1_123 :
    Nat :=
  Nat.add ec48820_1754_1_90 ec48820_1754_1_91

@[reducible] noncomputable def ec48820_1754_1_124 :
    Nat :=
  Nat.add ec48820_1754_1_92 ec48820_1754_1_96

@[reducible] noncomputable def ec48820_1754_1_125 :
    Nat :=
  ec48820_1754_1_2 ec48820_1754_1_124

@[reducible] noncomputable def ec48820_1754_1_126 :
    Nat :=
  Nat.add ec48820_1754_1_106 ec48820_1754_1_68

@[reducible] noncomputable def ec48820_1754_1_127 :
    Nat :=
  ec48820_1754_1_2 ec48820_1754_1_126

@[reducible] noncomputable def ec48820_1754_1_128 :
    Nat :=
  Nat.add ec48820_1754_1_78 ec48820_1754_1_105

@[reducible] noncomputable def ec48820_1754_1_129 :
    Nat :=
  ec48820_1754_1_2 ec48820_1754_1_128

@[reducible] noncomputable def ec48820_1754_1_131 :
    Nat :=
  Nat.add ec48820_1754_1_120 ec48820_1754_1_63

@[reducible] noncomputable def ec48820_1754_1_132 :
    Nat :=
  Nat.add ec48820_1754_1_100 ec48820_1754_1_103

@[reducible] noncomputable def ec48820_1754_1_133 :
    Nat :=
  Nat.add ec48820_1754_1_84 ec48820_1754_1_122

@[reducible] noncomputable def ec48820_1754_1_134 :
    Nat :=
  ec48820_1754_1_2 ec48820_1754_1_133

@[reducible] noncomputable def ec48820_1754_1_135 :
    Nat :=
  Nat.add ec48820_1754_1_102 ec48820_1754_1_111

@[reducible] noncomputable def ec48820_1754_1_136 :
    Nat :=
  Nat.add ec48820_1754_1_86 ec48820_1754_1_123

@[reducible] noncomputable def ec48820_1754_1_138 :
    Nat :=
  ec48820_1754_1_2 ec48820_1754_1_136

@[reducible] noncomputable def ec48820_1754_1_139 :
    Nat :=
  Nat.add ec48820_1754_1_110 ec48820_1754_1_117

@[reducible] noncomputable def ec48820_1754_1_141 :
    Nat :=
  Nat.add ec48820_1754_1_114 ec48820_1754_1_125

@[reducible] noncomputable def ec48820_1754_1_142 :
    Nat :=
  Nat.add ec48820_1754_1_116 ec48820_1754_1_127

@[reducible] noncomputable def ec48820_1754_1_144 :
    Nat :=
  Nat.add ec48820_1754_1_121 ec48820_1754_1_138

@[reducible] noncomputable def ec48820_1754_1_146 :
    Nat :=
  Nat.add ec48820_1754_1_131 ec48820_1754_1_132

@[reducible] noncomputable def ec48820_1754_1_147 :
    Nat :=
  Nat.add ec48820_1754_1_129 ec48820_1754_1_134

@[reducible] noncomputable def ec48820_1754_1_151 :
    Nat :=
  Nat.add ec48820_1754_1_141 ec48820_1754_1_139

@[reducible] noncomputable def ec48820_1754_1_154 :
    Nat :=
  Nat.add ec48820_1754_1_135 ec48820_1754_1_144

@[reducible] noncomputable def ec48820_1754_1_157 :
    Nat :=
  Nat.add ec48820_1754_1_147 ec48820_1754_1_142

@[reducible] noncomputable def ec48820_1754_1_173 :
    Nat :=
  Nat.add ec48820_1754_1_146 ec48820_1754_1_154

@[reducible] noncomputable def ec48820_1754_1_174 :
    Nat :=
  Nat.add ec48820_1754_1_151 ec48820_1754_1_157

@[reducible] noncomputable def ec48820_2358_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6640) (nat_lit 1)

@[reducible] noncomputable def ec48820_2358_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) (nat_lit 1)

@[reducible] noncomputable def ec48820_2358_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820649000) (nat_lit 1)

@[reducible] noncomputable def ec48820_2358_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec48820_2358_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1401952549601925923024) (nat_lit 1)

@[reducible] noncomputable def ec48820_2358_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) (nat_lit 1)

@[reducible] noncomputable def ec48820_2358_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1401952549601925923024) ec48820_2358_1_13

@[reducible] noncomputable def ec48820_2358_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec48820_2358_1_12

@[reducible] noncomputable def ec48820_2358_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec48820_2358_1_5

@[reducible] noncomputable def ec48820_2358_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820649000) ec48820_2358_1_11

@[reducible] noncomputable def ec48820_2358_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec48820_2358_1_15

@[reducible] noncomputable def ec48820_2358_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6640) ec48820_2358_1_3

@[reducible] noncomputable def ec48820_2358_1_33 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48820_2358_1_23

@[reducible] noncomputable def ec48820_2358_1_36 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_2358_1_23

@[reducible] noncomputable def ec48820_2358_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6640) ec48820_2358_1_28

@[reducible] noncomputable def ec48820_2358_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820649000) ec48820_2358_1_26

@[reducible] noncomputable def ec48820_2358_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) ec48820_2358_1_24

@[reducible] noncomputable def ec48820_2358_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec48820_2358_1_27

@[reducible] noncomputable def ec48820_2358_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1401952549601925923024) ec48820_2358_1_21

@[reducible] noncomputable def ec48820_2358_1_43 :
    Nat :=
  ec48820_2358_1_36 (nat_lit 1)

@[reducible] noncomputable def ec48820_2358_1_46 :
    Nat :=
  ec48820_2358_1_33 (nat_lit 1)

@[reducible] noncomputable def ec48820_2358_1_55 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48820_2358_1_40

@[reducible] noncomputable def ec48820_2358_1_56 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_2358_1_40

@[reducible] noncomputable def ec48820_2358_1_58 :
    Nat :=
  ec48820_2358_1_56 (nat_lit 1)

@[reducible] noncomputable def ec48820_2358_1_59 :
    Nat :=
  ec48820_2358_1_36 ec48820_2358_1_12

@[reducible] noncomputable def ec48820_2358_1_60 :
    Nat :=
  ec48820_2358_1_33 ec48820_2358_1_12

@[reducible] noncomputable def ec48820_2358_1_62 :
    Nat :=
  ec48820_2358_1_55 (nat_lit 1)

@[reducible] noncomputable def ec48820_2358_1_64 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6640) ec48820_2358_1_37

@[reducible] noncomputable def ec48820_2358_1_65 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820649000) ec48820_2358_1_38

@[reducible] noncomputable def ec48820_2358_1_66 :
    Nat :=
  Nat.mul (nat_lit 70) ec48820_2358_1_43

@[reducible] noncomputable def ec48820_2358_1_67 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1401952549601925923024) ec48820_2358_1_42

@[reducible] noncomputable def ec48820_2358_1_68 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec48820_2358_1_41

@[reducible] noncomputable def ec48820_2358_1_69 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_2358_1_68

@[reducible] noncomputable def ec48820_2358_1_71 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_2358_1_64

@[reducible] noncomputable def ec48820_2358_1_72 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48820_2358_1_64

@[reducible] noncomputable def ec48820_2358_1_73 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48820_2358_1_68

@[reducible] noncomputable def ec48820_2358_1_75 :
    Nat :=
  ec48820_2358_1_72 (nat_lit 1)

@[reducible] noncomputable def ec48820_2358_1_76 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec48820_2358_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec48820_2358_1_77 :
    Nat :=
  Nat.mul (nat_lit 100) ec48820_2358_1_62

@[reducible] noncomputable def ec48820_2358_1_78 :
    Nat :=
  Nat.mul (nat_lit 100) ec48820_2358_1_60

@[reducible] noncomputable def ec48820_2358_1_79 :
    Nat :=
  ec48820_2358_1_71 (nat_lit 1)

@[reducible] noncomputable def ec48820_2358_1_80 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820649000) ec48820_2358_1_65

@[reducible] noncomputable def ec48820_2358_1_81 :
    Nat :=
  ec48820_2358_1_73 (nat_lit 1)

@[reducible] noncomputable def ec48820_2358_1_82 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6640) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6640) (nat_lit 1) ec48820_2358_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6640))

@[reducible] noncomputable def ec48820_2358_1_83 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1401952549601925923024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1401952549601925923024) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1401952549601925923024) (nat_lit 1) ec48820_2358_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1401952549601925923024))

@[reducible] noncomputable def ec48820_2358_1_84 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) (nat_lit 1) ec48820_2358_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4002640))

@[reducible] noncomputable def ec48820_2358_1_86 :
    Nat :=
  ec48820_2358_1_56 ec48820_2358_1_5

@[reducible] noncomputable def ec48820_2358_1_87 :
    Nat :=
  ec48820_2358_1_69 (nat_lit 1)

@[reducible] noncomputable def ec48820_2358_1_88 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) (nat_lit 1) ec48820_2358_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004))

@[reducible] noncomputable def ec48820_2358_1_89 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1401952549601925923024) ec48820_2358_1_67

@[reducible] noncomputable def ec48820_2358_1_92 :
    Nat :=
  Nat.mul (nat_lit 7) ec48820_2358_1_79

@[reducible] noncomputable def ec48820_2358_1_93 :
    Nat :=
  ec48820_2358_1_72 ec48820_2358_1_3

@[reducible] noncomputable def ec48820_2358_1_94 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1401952549601925923024) ec48820_2358_1_89

@[reducible] noncomputable def ec48820_2358_1_95 :
    Nat :=
  ec48820_2358_1_55 ec48820_2358_1_24

@[reducible] noncomputable def ec48820_2358_1_97 :
    Nat :=
  ec48820_2358_1_69 ec48820_2358_1_15

@[reducible] noncomputable def ec48820_2358_1_98 :
    Nat :=
  ec48820_2358_1_71 ec48820_2358_1_3

@[reducible] noncomputable def ec48820_2358_1_99 :
    Nat :=
  Nat.mul (nat_lit 7) ec48820_2358_1_87

@[reducible] noncomputable def ec48820_2358_1_100 :
    Nat :=
  ec48820_2358_1_56 ec48820_2358_1_24

@[reducible] noncomputable def ec48820_2358_1_101 :
    Nat :=
  Nat.add (nat_lit 0) ec48820_2358_1_79

@[reducible] noncomputable def ec48820_2358_1_102 :
    Nat :=
  Nat.add (nat_lit 0) ec48820_2358_1_87

@[reducible] noncomputable def ec48820_2358_1_103 :
    Nat :=
  Nat.mul (nat_lit 100) ec48820_2358_1_75

@[reducible] noncomputable def ec48820_2358_1_104 :
    Nat :=
  ec48820_2358_1_73 ec48820_2358_1_15

@[reducible] noncomputable def ec48820_2358_1_105 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820649000) ec48820_2358_1_80

@[reducible] noncomputable def ec48820_2358_1_106 :
    Nat :=
  Nat.mul (nat_lit 100000) ec48820_2358_1_81

@[reducible] noncomputable def ec48820_2358_1_107 :
    Nat :=
  Nat.mul (nat_lit 1000) ec48820_2358_1_95

@[reducible] noncomputable def ec48820_2358_1_108 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820649000) ec48820_2358_1_105

@[reducible] noncomputable def ec48820_2358_1_109 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1401952549601925923024) ec48820_2358_1_94

@[reducible] noncomputable def ec48820_2358_1_110 :
    Nat :=
  ec48820_2358_1_71 ec48820_2358_1_28

@[reducible] noncomputable def ec48820_2358_1_111 :
    Nat :=
  ec48820_2358_1_72 ec48820_2358_1_28

@[reducible] noncomputable def ec48820_2358_1_112 :
    Nat :=
  ec48820_2358_1_73 ec48820_2358_1_27

@[reducible] noncomputable def ec48820_2358_1_113 :
    Nat :=
  ec48820_2358_1_69 ec48820_2358_1_27

@[reducible] noncomputable def ec48820_2358_1_114 :
    Nat :=
  Nat.add ec48820_2358_1_104 (nat_lit 0)

@[reducible] noncomputable def ec48820_2358_1_115 :
    Nat :=
  Nat.add ec48820_2358_1_93 (nat_lit 0)

@[reducible] noncomputable def ec48820_2358_1_117 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 551)) ec48820_2358_1_101

@[reducible] noncomputable def ec48820_2358_1_120 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999551)) ec48820_2358_1_102

@[reducible] noncomputable def ec48820_2358_1_123 :
    Nat :=
  Nat.mul (nat_lit 64) ec48820_2358_1_110

@[reducible] noncomputable def ec48820_2358_1_124 :
    Nat :=
  Nat.mul (nat_lit 64) ec48820_2358_1_113

@[reducible] noncomputable def ec48820_2358_1_126 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1401952549601925923024) ec48820_2358_1_109

@[reducible] noncomputable def ec48820_2358_1_127 :
    Nat :=
  Nat.mul (nat_lit 10) ec48820_2358_1_111

@[reducible] noncomputable def ec48820_2358_1_128 :
    Nat :=
  ec48820_2358_1_69 ec48820_2358_1_41

@[reducible] noncomputable def ec48820_2358_1_129 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820649000) ec48820_2358_1_108

@[reducible] noncomputable def ec48820_2358_1_130 :
    Nat :=
  Nat.mul (nat_lit 10) ec48820_2358_1_112

@[reducible] noncomputable def ec48820_2358_1_131 :
    Nat :=
  ec48820_2358_1_71 ec48820_2358_1_37

@[reducible] noncomputable def ec48820_2358_1_132 :
    Nat :=
  ec48820_2358_1_14 ec48820_2358_1_115

@[reducible] noncomputable def ec48820_2358_1_134 :
    Nat :=
  ec48820_2358_1_14 ec48820_2358_1_114

@[reducible] noncomputable def ec48820_2358_1_137 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1401952549601925923024) ec48820_2358_1_126

@[reducible] noncomputable def ec48820_2358_1_139 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820649000) ec48820_2358_1_129

@[reducible] noncomputable def ec48820_2358_1_142 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_2358_1_139

@[reducible] noncomputable def ec48820_2358_1_143 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48820_2358_1_139

@[reducible] noncomputable def ec48820_2358_1_145 :
    Nat :=
  ec48820_2358_1_142 (nat_lit 1)

@[reducible] noncomputable def ec48820_2358_1_146 :
    Nat :=
  ec48820_2358_1_143 (nat_lit 1)

@[reducible] noncomputable def ec48820_2358_1_148 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1401952549601925923024) ec48820_2358_1_137

@[reducible] noncomputable def ec48820_2358_1_149 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48820_2358_1_148

@[reducible] noncomputable def ec48820_2358_1_151 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_2358_1_148

@[reducible] noncomputable def ec48820_2358_1_155 :
    Nat :=
  ec48820_2358_1_142 ec48820_2358_1_11

@[reducible] noncomputable def ec48820_2358_1_157 :
    Nat :=
  ec48820_2358_1_149 (nat_lit 1)

@[reducible] noncomputable def ec48820_2358_1_159 :
    Nat :=
  ec48820_2358_1_143 ec48820_2358_1_11

@[reducible] noncomputable def ec48820_2358_1_160 :
    Nat :=
  ec48820_2358_1_151 (nat_lit 1)

@[reducible] noncomputable def ec48820_2358_1_162 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec48820_2358_1_15) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) ec48820_2358_1_15 ec48820_2358_1_54 ec48820_2358_1_84

@[reducible] noncomputable def ec48820_2358_1_163 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6640) ec48820_2358_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6640) ec48820_2358_1_3 ec48820_2358_1_54 ec48820_2358_1_82

@[reducible] noncomputable def ec48820_2358_1_167 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec48820_2358_1_159

@[reducible] noncomputable def ec48820_2358_1_168 :
    Nat :=
  ec48820_2358_1_151 ec48820_2358_1_13

@[reducible] noncomputable def ec48820_2358_1_169 :
    Nat :=
  ec48820_2358_1_149 ec48820_2358_1_13

@[reducible] noncomputable def ec48820_2358_1_170 :
    Nat :=
  ec48820_2358_1_143 ec48820_2358_1_26

@[reducible] noncomputable def ec48820_2358_1_172 :
    Nat :=
  Nat.add (nat_lit 0) ec48820_2358_1_155

@[reducible] noncomputable def ec48820_2358_1_174 :
    Nat :=
  ec48820_2358_1_142 ec48820_2358_1_26

@[reducible] noncomputable def ec48820_2358_1_175 :
    Nat :=
  Nat.add (nat_lit 0) ec48820_2358_1_160

@[reducible] noncomputable def ec48820_2358_1_176 :
    Nat :=
  Nat.add ec48820_2358_1_77 ec48820_2358_1_100

@[reducible] noncomputable def ec48820_2358_1_177 :
    Nat :=
  Nat.mul (nat_lit 70) ec48820_2358_1_155

@[reducible] noncomputable def ec48820_2358_1_178 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec48820_2358_1_157

@[reducible] noncomputable def ec48820_2358_1_181 :
    Nat :=
  ec48820_2358_1_143 ec48820_2358_1_38

@[reducible] noncomputable def ec48820_2358_1_182 :
    Nat :=
  ec48820_2358_1_151 ec48820_2358_1_21

@[reducible] noncomputable def ec48820_2358_1_183 :
    Nat :=
  Nat.add ec48820_2358_1_107 ec48820_2358_1_86

@[reducible] noncomputable def ec48820_2358_1_184 :
    Nat :=
  ec48820_2358_1_149 ec48820_2358_1_21

@[reducible] noncomputable def ec48820_2358_1_185 :
    Nat :=
  ec48820_2358_1_142 ec48820_2358_1_38

@[reducible] noncomputable def ec48820_2358_1_186 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 350488137400481480703)) ec48820_2358_1_175

@[reducible] noncomputable def ec48820_2358_1_187 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1844674407370955161529)) ec48820_2358_1_172

@[reducible] noncomputable def ec48820_2358_1_188 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999)) ec48820_2358_1_176

@[reducible] noncomputable def ec48820_2358_1_190 :
    Nat :=
  Nat.mul (nat_lit 10) ec48820_2358_1_184

@[reducible] noncomputable def ec48820_2358_1_191 :
    Nat :=
  ec48820_2358_1_149 ec48820_2358_1_42

@[reducible] noncomputable def ec48820_2358_1_192 :
    Nat :=
  ec48820_2358_1_151 ec48820_2358_1_42

@[reducible] noncomputable def ec48820_2358_1_193 :
    Nat :=
  ec48820_2358_1_143 ec48820_2358_1_65

@[reducible] noncomputable def ec48820_2358_1_194 :
    Nat :=
  ec48820_2358_1_142 ec48820_2358_1_65

@[reducible] noncomputable def ec48820_2358_1_196 :
    Nat :=
  ec48820_2358_1_143 ec48820_2358_1_80

@[reducible] noncomputable def ec48820_2358_1_197 :
    Nat :=
  Nat.add ec48820_2358_1_106 ec48820_2358_1_128

@[reducible] noncomputable def ec48820_2358_1_198 :
    Nat :=
  Nat.mul (nat_lit 2) ec48820_2358_1_194

@[reducible] noncomputable def ec48820_2358_1_199 :
    Nat :=
  Nat.mul (nat_lit 100) ec48820_2358_1_193

@[reducible] noncomputable def ec48820_2358_1_200 :
    Nat :=
  ec48820_2358_1_151 ec48820_2358_1_67

@[reducible] noncomputable def ec48820_2358_1_201 :
    Nat :=
  Nat.add ec48820_2358_1_127 ec48820_2358_1_92

@[reducible] noncomputable def ec48820_2358_1_202 :
    Nat :=
  Nat.add ec48820_2358_1_103 ec48820_2358_1_131

@[reducible] noncomputable def ec48820_2358_1_203 :
    Nat :=
  Nat.add ec48820_2358_1_130 ec48820_2358_1_99

@[reducible] noncomputable def ec48820_2358_1_204 :
    Nat :=
  ec48820_2358_1_149 ec48820_2358_1_67

@[reducible] noncomputable def ec48820_2358_1_205 :
    Nat :=
  ec48820_2358_1_142 ec48820_2358_1_80

@[reducible] noncomputable def ec48820_2358_1_209 :
    Nat :=
  ec48820_2358_1_151 ec48820_2358_1_89

@[reducible] noncomputable def ec48820_2358_1_211 :
    Nat :=
  ec48820_2358_1_149 ec48820_2358_1_89

@[reducible] noncomputable def ec48820_2358_1_212 :
    Nat :=
  ec48820_2358_1_143 ec48820_2358_1_105

@[reducible] noncomputable def ec48820_2358_1_213 :
    Nat :=
  ec48820_2358_1_142 ec48820_2358_1_105

@[reducible] noncomputable def ec48820_2358_1_214 :
    Nat :=
  ec48820_2358_1_4 ec48820_2358_1_201

@[reducible] noncomputable def ec48820_2358_1_215 :
    Nat :=
  ec48820_2358_1_14 ec48820_2358_1_202

@[reducible] noncomputable def ec48820_2358_1_216 :
    Nat :=
  ec48820_2358_1_4 ec48820_2358_1_203

@[reducible] noncomputable def ec48820_2358_1_217 :
    Nat :=
  ec48820_2358_1_14 ec48820_2358_1_197

@[reducible] noncomputable def ec48820_2358_1_218 :
    Nat :=
  ec48820_2358_1_149 ec48820_2358_1_94

@[reducible] noncomputable def ec48820_2358_1_219 :
    Nat :=
  ec48820_2358_1_143 ec48820_2358_1_108

@[reducible] noncomputable def ec48820_2358_1_220 :
    Nat :=
  ec48820_2358_1_142 ec48820_2358_1_108

@[reducible] noncomputable def ec48820_2358_1_221 :
    Nat :=
  ec48820_2358_1_151 ec48820_2358_1_94

@[reducible] noncomputable def ec48820_2358_1_223 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1401952549601925923024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1401952549601925923024) ec48820_2358_1_13) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1401952549601925923024) ec48820_2358_1_13 ec48820_2358_1_140 ec48820_2358_1_83

@[reducible] noncomputable def ec48820_2358_1_224 :
    Nat :=
  Nat.mul (nat_lit 3) ec48820_2358_1_219

@[reducible] noncomputable def ec48820_2358_1_225 :
    Nat :=
  ec48820_2358_1_151 ec48820_2358_1_109

@[reducible] noncomputable def ec48820_2358_1_226 :
    Nat :=
  ec48820_2358_1_143 ec48820_2358_1_129

@[reducible] noncomputable def ec48820_2358_1_227 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec48820_2358_1_12) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec48820_2358_1_12 ec48820_2358_1_147 ec48820_2358_1_76

@[reducible] noncomputable def ec48820_2358_1_228 :
    Nat :=
  ec48820_2358_1_149 ec48820_2358_1_109

@[reducible] noncomputable def ec48820_2358_1_229 :
    Nat :=
  ec48820_2358_1_142 ec48820_2358_1_129

@[reducible] noncomputable def ec48820_2358_1_230 :
    Nat :=
  ec48820_2358_1_149 ec48820_2358_1_126

@[reducible] noncomputable def ec48820_2358_1_231 :
    Nat :=
  ec48820_2358_1_149 ec48820_2358_1_137

@[reducible] noncomputable def ec48820_2358_1_232 :
    Nat :=
  ec48820_2358_1_151 ec48820_2358_1_137

@[reducible] noncomputable def ec48820_2358_1_239 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec48820_2358_1_23 ec48820_2358_1_227

@[reducible] noncomputable def ec48820_2358_1_242 :
    Nat :=
  Nat.add ec48820_2358_1_170 ec48820_2358_1_145

@[reducible] noncomputable def ec48820_2358_1_244 :
    Nat :=
  ec48820_2358_1_1 ec48820_2358_1_242

@[reducible] noncomputable def ec48820_2358_1_245 :
    Nat :=
  Nat.add ec48820_2358_1_167 ec48820_2358_1_174

@[reducible] noncomputable def ec48820_2358_1_246 :
    Nat :=
  Nat.add ec48820_2358_1_178 ec48820_2358_1_168

@[reducible] noncomputable def ec48820_2358_1_247 :
    Nat :=
  Nat.add ec48820_2358_1_215 ec48820_2358_1_117

@[reducible] noncomputable def ec48820_2358_1_248 :
    Nat :=
  Nat.add ec48820_2358_1_217 ec48820_2358_1_120

@[reducible] noncomputable def ec48820_2358_1_249 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6640) ec48820_2358_1_28) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6640) ec48820_2358_1_28 ec48820_2358_1_147 ec48820_2358_1_163

@[reducible] noncomputable def ec48820_2358_1_250 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) ec48820_2358_1_27) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) ec48820_2358_1_27 ec48820_2358_1_147 ec48820_2358_1_162

@[reducible] noncomputable def ec48820_2358_1_251 :
    Nat :=
  Nat.add ec48820_2358_1_169 ec48820_2358_1_182

@[reducible] noncomputable def ec48820_2358_1_252 :
    Nat :=
  Nat.add ec48820_2358_1_132 ec48820_2358_1_214

@[reducible] noncomputable def ec48820_2358_1_253 :
    Nat :=
  Nat.add ec48820_2358_1_134 ec48820_2358_1_216

@[reducible] noncomputable def ec48820_2358_1_254 :
    Nat :=
  ec48820_2358_1_1 ec48820_2358_1_245

@[reducible] noncomputable def ec48820_2358_1_255 :
    Nat :=
  ec48820_2358_1_7 ec48820_2358_1_246

@[reducible] noncomputable def ec48820_2358_1_257 :
    Nat :=
  ec48820_2358_1_7 ec48820_2358_1_251

@[reducible] noncomputable def ec48820_2358_1_258 :
    Nat :=
  Nat.add ec48820_2358_1_146 ec48820_2358_1_220

@[reducible] noncomputable def ec48820_2358_1_259 :
    Nat :=
  Nat.add ec48820_2358_1_199 ec48820_2358_1_177

@[reducible] noncomputable def ec48820_2358_1_260 :
    Nat :=
  ec48820_2358_1_1 ec48820_2358_1_258

@[reducible] noncomputable def ec48820_2358_1_262 :
    Nat :=
  Nat.add ec48820_2358_1_190 ec48820_2358_1_209

@[reducible] noncomputable def ec48820_2358_1_265 :
    Nat :=
  Nat.add ec48820_2358_1_196 ec48820_2358_1_212

@[reducible] noncomputable def ec48820_2358_1_269 :
    Nat :=
  Nat.add ec48820_2358_1_228 ec48820_2358_1_182

@[reducible] noncomputable def ec48820_2358_1_270 :
    Nat :=
  Nat.add ec48820_2358_1_211 ec48820_2358_1_200

@[reducible] noncomputable def ec48820_2358_1_271 :
    Nat :=
  ec48820_2358_1_10 ec48820_2358_1_262

@[reducible] noncomputable def ec48820_2358_1_273 :
    Nat :=
  Nat.add ec48820_2358_1_204 ec48820_2358_1_221

@[reducible] noncomputable def ec48820_2358_1_274 :
    Nat :=
  Nat.add ec48820_2358_1_200 ec48820_2358_1_221

@[reducible] noncomputable def ec48820_2358_1_275 :
    Nat :=
  Nat.add ec48820_2358_1_192 ec48820_2358_1_225

@[reducible] noncomputable def ec48820_2358_1_276 :
    Nat :=
  ec48820_2358_1_10 ec48820_2358_1_270

@[reducible] noncomputable def ec48820_2358_1_277 :
    Nat :=
  Nat.add ec48820_2358_1_224 ec48820_2358_1_205

@[reducible] noncomputable def ec48820_2358_1_278 :
    Nat :=
  Nat.add ec48820_2358_1_229 ec48820_2358_1_198

@[reducible] noncomputable def ec48820_2358_1_279 :
    Nat :=
  Nat.add ec48820_2358_1_220 ec48820_2358_1_213

@[reducible] noncomputable def ec48820_2358_1_280 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2)) ec48820_2358_1_273

@[reducible] noncomputable def ec48820_2358_1_282 :
    Nat :=
  ec48820_2358_1_9 ec48820_2358_1_277

@[reducible] noncomputable def ec48820_2358_1_283 :
    Nat :=
  Nat.add ec48820_2358_1_230 ec48820_2358_1_232

@[reducible] noncomputable def ec48820_2358_1_284 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6640) ec48820_2358_1_37) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6640) ec48820_2358_1_37 ec48820_2358_1_150 ec48820_2358_1_249

@[reducible] noncomputable def ec48820_2358_1_287 :
    Nat :=
  Nat.add ec48820_2358_1_265 ec48820_2358_1_185

@[reducible] noncomputable def ec48820_2358_1_288 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6640) ec48820_2358_1_64 ec48820_2358_1_284

@[reducible] noncomputable def ec48820_2358_1_299 :
    Nat :=
  ec48820_2358_1_9 ec48820_2358_1_287

@[reducible] noncomputable def ec48820_2358_1_302 :
    Nat :=
  Nat.add ec48820_2358_1_181 ec48820_2358_1_278

@[reducible] noncomputable def ec48820_2358_1_303 :
    Nat :=
  Nat.add ec48820_2358_1_191 ec48820_2358_1_274

@[reducible] noncomputable def ec48820_2358_1_314 :
    Nat :=
  ec48820_2358_1_9 ec48820_2358_1_302

@[reducible] noncomputable def ec48820_2358_1_315 :
    Nat :=
  Nat.add ec48820_2358_1_226 ec48820_2358_1_279

@[reducible] noncomputable def ec48820_2358_1_316 :
    Nat :=
  Nat.add ec48820_2358_1_259 ec48820_2358_1_244

@[reducible] noncomputable def ec48820_2358_1_317 :
    Nat :=
  Nat.add ec48820_2358_1_231 ec48820_2358_1_275

@[reducible] noncomputable def ec48820_2358_1_318 :
    Nat :=
  Nat.add ec48820_2358_1_283 ec48820_2358_1_186

@[reducible] noncomputable def ec48820_2358_1_319 :
    Nat :=
  ec48820_2358_1_9 ec48820_2358_1_315

@[reducible] noncomputable def ec48820_2358_1_323 :
    Nat :=
  Nat.add ec48820_2358_1_255 ec48820_2358_1_280

@[reducible] noncomputable def ec48820_2358_1_324 :
    Nat :=
  Nat.add ec48820_2358_1_314 ec48820_2358_1_187

@[reducible] noncomputable def ec48820_2358_1_325 :
    Nat :=
  Nat.add ec48820_2358_1_282 ec48820_2358_1_260

@[reducible] noncomputable def ec48820_2358_1_326 :
    Nat :=
  Nat.add ec48820_2358_1_276 ec48820_2358_1_269

@[reducible] noncomputable def ec48820_2358_1_329 :
    Nat :=
  Nat.add ec48820_2358_1_299 ec48820_2358_1_254

@[reducible] noncomputable def ec48820_2358_1_332 :
    Nat :=
  Nat.add ec48820_2358_1_271 ec48820_2358_1_317

@[reducible] noncomputable def ec48820_2358_1_335 :
    Nat :=
  Nat.add ec48820_2358_1_257 ec48820_2358_1_326

@[reducible] noncomputable def ec48820_2358_1_338 :
    Nat :=
  Nat.add ec48820_2358_1_303 ec48820_2358_1_323

@[reducible] noncomputable def ec48820_2358_1_340 :
    Nat :=
  Nat.add ec48820_2358_1_324 ec48820_2358_1_316

@[reducible] noncomputable def ec48820_2358_1_342 :
    Nat :=
  Nat.add ec48820_2358_1_319 ec48820_2358_1_329

@[reducible] noncomputable def ec48820_2358_1_360 :
    Nat :=
  Nat.add ec48820_2358_1_318 ec48820_2358_1_335

@[reducible] noncomputable def ec48820_2358_1_374 :
    Nat :=
  Nat.add ec48820_2358_1_325 ec48820_2358_1_342

@[reducible] noncomputable def ec48820_2358_1_375 :
    Nat :=
  Nat.add ec48820_2358_1_332 ec48820_2358_1_338

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Shared_SpectralBooks_Fermion
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # State labels, fields, channel dimensions and the Pascal inverse

Part of the shifted crossing proof.
-/

section

namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks

section -- Fermion/PascalInverse

/-! # Integral unimodularity of the fermion pairing

Vandermonde and Cauchy--Binet identify the unsigned pairing with the Gram
matrix of Pascal minors. Energy truncation removes only zero columns from
each row. Equal-energy blocks of the Pascal matrix are identity matrices.
-/

namespace Fermion

open Matrix Finset

noncomputable def pascalMatrix (H : ℕ) : Matrix (Label H) (Label H) ℤ :=
  Matrix.of fun i j ↦ pascalMinor i.val j.val

end Fermion

end

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Diagonal_GrammarExpand
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The catalog for a compression round

Let the width parameter be `w`, and write `W = 2*w` for the patch width.

* Parts touching a terminal or having any positive temperature are left
  geometrically alone. They cool by one degree, with zero exponent increment.
* All others use the patch expansion. Deposit heat on the alternatives
  near either extreme of the exponent window. The logarithmic state
  count at temperature `h` stays within a bound linear in `(h+1)*w`.
* Introduce four new charges: volume before replacement, negative previous
  exponent coordinate, scaled low count, and new exponent. On accepted inputs
  of bounded volume the new gate then implements exactly the `Clip` filter.
* The volume accounting ensures shrinkage, to be applied when the high and
  low tails are sparse.

Here we set this up and check all the local bounds. Global (bundle) estimates
are handled separately.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar

open CutDeck

/-! ## Gate extension -/

variable {D : Type}

namespace Params

variable (p : Params)

/-! ## Single-window bounds -/

variable {b : ℕ} {U : CutDeck b D p.rate p.K} {w Z n : ℕ}

def cooled (d : U.Desc) : Alt d where
  W := d.W
  subs := .refl
  bit v := U.bit (d.row v)
  obs := by
    rw [funext d.layout.term]
    symm
    rw [Knit.obs, ← d.tab_row, observations_tab]
    rfl
  heat v := U.heat (d.row v) - 1
  rule := d.rule
  cheap v := U.cheap (d.row v)
  e := 0

section

variable (d : U.Desc) (hd : d.terms = 0)
  (t : Patch.Piece d.k) (ht : t.Bounds p.K p.M p.L p.H (patchBits w))

def fresh : Alt d where
  W := {
    V := Fin t.n
    finite := inferInstance
    nonempty := ⟨(t.leg ⟨0,d.k_pos hd⟩).1⟩
    G := t.G
    conn := t.preconn
    stub := t.leg
    inj := t.inj
    fixed := t.fixed
    terminal _ := none
    term_fixed := by simp
    sep := by simp
  }
  subs := .replace _ (d.terms_zero.mp hd) (fun _ => rfl) d.layout.lift t.disk
  bit _ := false
  obs := by
    refine Eq.trans ((observations_eq_zero ..).mpr (fun _ _ => rfl)) ?_
    exact (Multiset.card_eq_zero.mp hd).symm
  heat _ := if p.low w t.e + p.high w t.e = 0 then 0 else p.K
  rule := t.rule
  cheap v := (ht.wide v).wt
  e := t.e

end

/-! ## Catalog assembly -/

/-! ## Updating local invariants -/

/-! ## Joint use of local bounds -/

end Params

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Diagonal_PhaseBProfile
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Second cut of the tensor diagonal: factoring a soup

For phase B in `Final`. Compare *Exponential approximate stabilizer
rank and Pauli tests for product states*, "Diagonal assembly" (map
packing into short programs). Here, the second spatial cut shrinks
a multiset of rows.

* Group configurations by a profile: distinct keys, each with
  **net** charges, serialized sparsely. This profile must have
  small volume by hypothesis and pass the public conditions on the input.
* At a fixed profile, the sum factors. Each factor will be a small
  slab with few terminals, exposing just that key and summary.
* Since the total profile description budget is well below host
  bandwidth, we'll use slab compression, then repackage the result
  as the value of a new smaller soup.

Important: We sum over profiles passing only **simple** public checks.
Thus profiles can represent impossible key groups or even noncanonical
serializations. Their contributions are exactly zero at this stage.
Compression later deals with all profiles (not necessarily preserving
these zeros).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut

open Classical

set_option exponentiation.threshold 6000

/-! ## Canonical serialization of sparse vectors -/

namespace Sparse

variable {C : Type} {n b : ℕ}

variable [LinearOrder C]

namespace Sorted

variable {f : Fin n → C × Signed b}

/-- The coordinate sequence maps onto the nonzero support. -/
def index (hf : Sorted f) (q : C → ℤ) (hq : summary f = q) :
    Fin n ≃o {a // q a ≠ 0} := by
  let g (i : Fin n) : {a // q a ≠ 0} :=
    ⟨(f i).1, by rw [← hq, hf.read]; exact hf.1 i⟩
  have hg : StrictMono g := fun _ _ h => hf.2 h
  exact hg.orderIsoOfSurjective _ (by
    intro a; by_contra hn
    apply a.property
    rw [← congrFun hq a.val]
    simp only [summary, Finset.sum_apply, postAt_apply]
    exact Finset.sum_eq_zero fun i _ => ite_eq_right fun e => hn ⟨i, Subtype.ext e.symm⟩)

end Sorted

end Sparse

/-! ## Public summary coordinates -/

/-! ## Encoding budget and profile entropy -/

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
end
end
end


