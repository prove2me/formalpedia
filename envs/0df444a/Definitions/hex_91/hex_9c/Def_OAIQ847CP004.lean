-- Prove2me | Definitions.hex_91.hex_9c.Def_OAIQ847CP004
-- name    : OAIQ847CP004
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T22:13:08.65505+00:00
-- url     : https://prove2.me/theorems/919cb19d-e435-5da9-98e7-1b557f9c05b6
-- title:
--   Definitions bundle OAIQ847CP004 of the split of OpenAI, Curve-period approximation and subspace results (openai/math family 382, Lean-only)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.Transcendence.CurvePeriods.irrationality_exponent`, `OAI.NumberTheory.Transcendence.CurvePeriods.polynomial_approximation`, `OAI.NumberTheory.Transcendence.CurvePeriods.simultaneous_approximation`, `OAI.NumberTheory.Transcendence.CurvePeriods.projective_subspace`, `OAI.NumberTheory.Transcendence.CurvePeriods.integer_subspace`, `OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.polynomial_approximation` and `OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.simultaneous_approximation`, carved from OpenAI's openai/math development (OpenAI, *Curve-period approximation and subspace results (openai/math family 382, Lean-only)*, OpenAI Math Release, December 12, 2026, result family 382, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 652 declarations of OpenAI's Lean: 652 definitions. The definitions and types are `MvPolynomial.rootChar`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1337_1_37`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1337_1_55`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1786_1_1`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1786_1_10`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1786_1_107`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1786_1_114`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1786_1_12`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1786_1_15`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1786_1_16`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1786_1_17`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1786_1_187`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1786_1_19`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1786_1_2`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1786_1_22`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1786_1_23`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1786_1_253`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1786_1_254`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1786_1_42`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1786_1_50`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1786_1_54`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1786_1_56`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1786_1_58`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1786_1_6`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1786_1_65`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1786_1_7`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1786_1_8`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1786_1_92`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1786_1_95`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1786_1_96`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_2713_1_11`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_2713_1_118`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_2713_1_12`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_2713_1_15`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_2713_1_164`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_2713_1_17`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_2713_1_177`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_2713_1_21`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_2713_1_35`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_2713_1_36` and 612 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`Transcendence_Mobile_Good`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Mobile/Good.lean), [`Transcendence_Mobile_Scales`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Mobile/Scales.lean), [`Transcendence_Mobile_Steps`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Mobile/Steps.lean), [`Transcendence_Mobile_Transfer`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Mobile/Transfer.lean), [`Transcendence_Shared_MvPolynomial_RootGrid`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Shared/MvPolynomial/RootGrid.lean), [`Transcendence_Tensor_Diagonal_DSLRealize`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/DSLRealize.lean), [`Transcendence_Tensor_Diagonal_DiskRouting`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/DiskRouting.lean).
--
--   **Imports.** It imports no bundle or statement, only Mathlib.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ847CP009` and `OAIQ847CP010`.
-- source:
--   OpenAI, Curve-period approximation and subspace results (openai/math family 382, Lean-only), OpenAI Math Release, December 12, 2026, https://github.com/openai/math (result family 382; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/382.md; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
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
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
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
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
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
import Mathlib.Order.Filter.Basic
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
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Instances.Matrix

section
-- module Solutions.OAIQ847CP.Transcendence_Mobile_Scales
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Scale comparisons, format estimates and terminal compilation -/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open Real (exp log)

@[reducible] noncomputable def ec99905_771_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 655359))

@[reducible] noncomputable def ec99905_771_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535))

@[reducible] noncomputable def ec99905_771_1_5 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec99905_771_1_13 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec99905_771_1_22 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec99905_771_1_29 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec99905_771_1_50 :
    Real :=
  ec99905_771_1_5 ec99905_771_1_22

@[reducible] noncomputable def ec99905_771_1_105 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec99905_1511_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 32767999))

@[reducible] noncomputable def ec99905_1511_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec99905_1511_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def ec99905_1511_1_11 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec99905_1511_1_14 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec99905_1511_1_25 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 250) (instOfNatNat (nat_lit 250))

@[reducible] noncomputable def ec99905_1511_1_30 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec99905_1511_1_50 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec99905_1511_1_55 :
    Nat → Nat → Nat :=
  @HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)

@[reducible] noncomputable def ec99905_1511_1_125 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec99905_1511_1_126 :
    Nat → Nat → Nat :=
  @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid)))

@[reducible] noncomputable def ec99905_1801_1_4 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec99905_1801_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec99905_1801_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 49))

@[reducible] noncomputable def ec99905_1801_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def ec99905_1801_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec99905_1801_1_20 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec99905_1801_1_31 :
    Real → Real → Real :=
  @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd)

@[reducible] noncomputable def ec99905_1892_1_3 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec99905_1892_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 699))

@[reducible] noncomputable def ec99905_1892_1_6 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100))

@[reducible] noncomputable def ec99905_1892_1_7 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec99905_1892_1_10 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec99905_1892_1_13 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec99905_1892_1_28 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec99905_2041_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 25599))

@[reducible] noncomputable def ec99905_2041_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535))

@[reducible] noncomputable def ec99905_2041_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1572863))

@[reducible] noncomputable def ec99905_2041_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 379))

@[reducible] noncomputable def ec99905_2041_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec99905_2041_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec99905_2041_1_23 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 786431))

@[reducible] noncomputable def ec99905_2041_1_31 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 230399))

@[reducible] noncomputable def ec99905_2041_1_34 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 24))

@[reducible] noncomputable def ec99905_2041_1_36 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 19))

@[reducible] noncomputable def ec99905_2041_1_70 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec99905_2041_1_132 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec99905_2041_1_354 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec99905_2041_1_507 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec99905_2545_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12799))

@[reducible] noncomputable def ec99905_2545_1_6 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec99905_2545_1_19 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))

@[reducible] noncomputable def ec99905_2545_1_20 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))

@[reducible] noncomputable def ec99905_2545_1_23 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec99905_2545_1_31 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec99905_2545_1_35 :
    Nat → Nat → Nat :=
  @HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)

@[reducible] noncomputable def ec99905_2545_1_38 :
    Real :=
  ec99905_2545_1_6 ec99905_2545_1_19

@[reducible] noncomputable def ec99905_2545_1_42 :
    Real :=
  ec99905_2545_1_6 ec99905_2545_1_20

@[reducible] noncomputable def ec99905_2639_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1638399))

@[reducible] noncomputable def ec99905_2639_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3276774))

@[reducible] noncomputable def ec99905_2639_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535))

@[reducible] noncomputable def ec99905_2639_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4))

@[reducible] noncomputable def ec99905_2639_1_12 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def ec99905_2639_1_13 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec99905_2639_1_17 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec99905_2639_1_20 :
    [Pow Real Nat] → HPow Real Nat Real :=
  @instHPow Real Nat

@[reducible] noncomputable def ec99905_2639_1_26 :
    Nat → Real :=
  fun (m : Nat) ↦ ec99905_2639_1_17 m

@[reducible] noncomputable def ec99905_2639_1_27 :
    [self : HPow Real Nat Real] → Real → Nat → Real :=
  @HPow.hPow Real Nat Real

@[reducible] noncomputable def ec99905_2639_1_32 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec99905_2639_1_43 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec99905_2639_1_62 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec99905_2639_1_99 :
    Real :=
  ec99905_2639_1_17 ec99905_2639_1_32

@[reducible] noncomputable def ec99905_2639_1_164 :
    Nat → Real → Real :=
  fun (m : Nat) ↦ ec99905_2639_1_62 (ec99905_2639_1_26 m)

@[reducible] noncomputable def ec99905_3645_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1803885215742))

@[reducible] noncomputable def ec99905_3645_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535))

@[reducible] noncomputable def ec99905_3645_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 5119))

@[reducible] noncomputable def ec99905_3645_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec99905_3645_1_11 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def ec99905_3645_1_12 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec99905_3645_1_17 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3))

@[reducible] noncomputable def ec99905_3645_1_18 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127499))

@[reducible] noncomputable def ec99905_3645_1_19 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec99905_3645_1_27 :
    Int → Real :=
  @Int.cast Real Real.instIntCast

@[reducible] noncomputable def ec99905_3645_1_35 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec99905_3645_1_40 :
    Int :=
  @OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))

@[reducible] noncomputable def ec99905_3645_1_45 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec99905_3645_1_58 :
    Real :=
  @OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)

@[reducible] noncomputable def ec99905_3645_1_91 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec99905_3645_1_102 :
    Real :=
  @OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (⟨by decide⟩ : Nat.AtLeastTwo (4 + 1)))

@[reducible] noncomputable def ec99905_3645_1_111 :
    Real :=
  ec99905_3645_1_27 ec99905_3645_1_40

@[reducible] noncomputable def ec99905_3645_1_211 :
    Nat → Nat → Nat :=
  @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid)))

@[reducible] noncomputable def ec99905_3645_1_213 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec99905_5177_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3))

@[reducible] noncomputable def ec99905_5177_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 131070999))

@[reducible] noncomputable def ec99905_5177_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 999))

@[reducible] noncomputable def ec99905_5177_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec99905_5177_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 49849))

@[reducible] noncomputable def ec99905_5177_1_11 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 49))

@[reducible] noncomputable def ec99905_5177_1_13 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec99905_5177_1_15 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535999))

@[reducible] noncomputable def ec99905_5177_1_29 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec99905_5177_1_30 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec99905_5177_1_31 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec99905_5177_1_40 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec99905_5177_1_53 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec99905_5177_1_63 :
    Real :=
  ec99905_5177_1_13 ec99905_5177_1_29

@[reducible] noncomputable def ec99905_5177_1_117 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec99905_5981_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 7))

@[reducible] noncomputable def ec99905_5981_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec99905_5981_1_8 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec99905_5981_1_17 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec99905_5981_1_18 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec99905_5981_1_19 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec99905_5981_1_32 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec99905_5981_1_69 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec99905_6225_1_0 :
    (X : Type) → Fintype X → Nat :=
  fun (X : Type) (ec_h1 : Fintype X) ↦ @Fintype.card X ec_h1

@[reducible] noncomputable def ec99905_6225_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec99905_6225_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 999))

@[reducible] noncomputable def ec99905_6225_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def ec99905_6225_1_13 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 655358999))

@[reducible] noncomputable def ec99905_6225_1_15 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec99905_6225_1_16 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 655359999))

@[reducible] noncomputable def ec99905_6225_1_19 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535999))

@[reducible] noncomputable def ec99905_6225_1_27 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec99905_6225_1_34 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec99905_6225_1_35 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec99905_6225_1_44 :
    (X : Type) → Fintype X → Real :=
  fun (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_15 (ec99905_6225_1_0 X ec_h1)

@[reducible] noncomputable def ec99905_6225_1_63 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec99905_6225_1_81 :
    Real :=
  ec99905_6225_1_15 ec99905_6225_1_27

@[reducible] noncomputable def ec99905_6225_1_143 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec99905_6761_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 19))

@[reducible] noncomputable def ec99905_6761_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4))

@[reducible] noncomputable def ec99905_6761_1_5 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec99905_6761_1_7 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 20) (instOfNatNat (nat_lit 20))

@[reducible] noncomputable def ec99905_6761_1_9 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))

@[reducible] noncomputable def ec99905_6761_1_11 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec99905_6761_1_14 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec99905_6761_1_18 :
    Nat → Nat → Nat :=
  @HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)

@[reducible] noncomputable def ec99905_6761_1_21 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec99905_6761_1_28 :
    Real :=
  ec99905_6761_1_5 ec99905_6761_1_7

@[reducible] noncomputable def ec99905_6761_1_29 :
    Real :=
  ec99905_6761_1_5 ec99905_6761_1_9

@[reducible] noncomputable def ec99905_6761_1_30 :
    Real :=
  ec99905_6761_1_5 ec99905_6761_1_11

@[reducible] noncomputable def ec99905_7019_1_2 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec99905_7019_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535999))

@[reducible] noncomputable def ec99905_7019_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 6553599))

@[reducible] noncomputable def ec99905_7019_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec99905_7019_1_15 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 20) (instOfNatNat (nat_lit 20))

@[reducible] noncomputable def ec99905_7019_1_18 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec99905_7019_1_23 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 101) (instOfNatNat (nat_lit 101))

@[reducible] noncomputable def ec99905_7019_1_26 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec99905_7019_1_27 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec99905_7019_1_36 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec99905_7019_1_87 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

/-! ## Rank losses -/

@[reducible] noncomputable def ec99905_8209_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1174))

@[reducible] noncomputable def ec99905_8209_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec99905_8209_1_11 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 471859199))

@[reducible] noncomputable def ec99905_8209_1_13 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec99905_8209_1_14 :
    Real → Real :=
  @Neg.neg Real Real.instNeg

@[reducible] noncomputable def ec99905_8209_1_15 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1843199))

@[reducible] noncomputable def ec99905_8209_1_21 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 39))

@[reducible] noncomputable def ec99905_8209_1_23 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1399))

@[reducible] noncomputable def ec99905_8209_1_24 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1199))

@[reducible] noncomputable def ec99905_8209_1_25 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4799))

@[reducible] noncomputable def ec99905_8209_1_26 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535))

@[reducible] noncomputable def ec99905_8209_1_28 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3))

@[reducible] noncomputable def ec99905_8209_1_30 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2))

@[reducible] noncomputable def ec99905_8209_1_32 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def ec99905_8209_1_35 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 5))

@[reducible] noncomputable def ec99905_8209_1_39 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 24))

@[reducible] noncomputable def ec99905_8209_1_44 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

@[reducible] noncomputable def ec99905_8209_1_58 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec99905_8209_1_59 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec99905_8209_1_60 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 50) (instOfNatNat (nat_lit 50))

@[reducible] noncomputable def ec99905_8209_1_78 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))

@[reducible] noncomputable def ec99905_8209_1_82 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12))

@[reducible] noncomputable def ec99905_8209_1_111 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec99905_8209_1_302 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec99905_8209_1_427 :
    Real :=
  @OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec99905_8209_1_58 (@Nat.instNeZeroSucc ec99905_8209_1_59)))

/-! ## Precision costs at the sample scale -/

@[reducible] noncomputable def ec99905_8566_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 524287999))

@[reducible] noncomputable def ec99905_8566_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 7))

@[reducible] noncomputable def ec99905_8566_1_5 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec99905_8566_1_8 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec99905_8566_1_9 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec99905_8566_1_10 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec99905_8566_1_16 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec99905_8566_1_25 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec99905_8828_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 393215999))

@[reducible] noncomputable def ec99905_8828_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 32767999))

@[reducible] noncomputable def ec99905_8828_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 56623103))

@[reducible] noncomputable def ec99905_8828_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535))

@[reducible] noncomputable def ec99905_8828_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 11))

@[reducible] noncomputable def ec99905_8828_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec99905_8828_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 294911999))

@[reducible] noncomputable def ec99905_8828_1_12 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec99905_8828_1_14 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535999))

@[reducible] noncomputable def ec99905_8828_1_21 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2))

@[reducible] noncomputable def ec99905_8828_1_24 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3932159))

@[reducible] noncomputable def ec99905_8828_1_25 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1310719))

@[reducible] noncomputable def ec99905_8828_1_26 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3))

@[reducible] noncomputable def ec99905_8828_1_44 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec99905_8828_1_48 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec99905_8828_1_50 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec99905_8828_1_53 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))

@[reducible] noncomputable def ec99905_8828_1_77 :
    Nat → Nat → Nat :=
  @HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)

@[reducible] noncomputable def ec99905_8828_1_78 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec99905_8828_1_79 :
    Real → Real → Real :=
  @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd)

@[reducible] noncomputable def ec99905_8828_1_95 :
    Real :=
  ec99905_8828_1_12 ec99905_8828_1_53

@[reducible] noncomputable def ec99905_8828_1_100 :
    Real :=
  ec99905_8828_1_12 ec99905_8828_1_50

@[reducible] noncomputable def ec99905_8828_1_104 :
    Real :=
  @OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (⟨by decide⟩ : Nat.AtLeastTwo (4 + 1)))

@[reducible] noncomputable def ec99905_8828_1_158 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec99905_8828_1_217 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec99905_8828_1_246 :
    Real :=
  @Inv.inv Real Real.instInv ec99905_8828_1_217

@[reducible] noncomputable def ec99905_9030_1_0 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec99905_9030_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 13421772799999))

@[reducible] noncomputable def ec99905_9030_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 204799))

@[reducible] noncomputable def ec99905_9030_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 25599))

@[reducible] noncomputable def ec99905_9030_1_14 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec99905_9030_1_17 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec99905_9030_1_18 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec99905_9030_1_28 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec99905_9030_1_40 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec99905_9030_1_49 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec99905_9030_1_57 :
    Real :=
  @Inv.inv Real Real.instInv ec99905_9030_1_49

@[reducible] noncomputable def ec99905_9176_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec99905_9176_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 393215999))

@[reducible] noncomputable def ec99905_9176_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535))

@[reducible] noncomputable def ec99905_9176_1_14 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535999))

@[reducible] noncomputable def ec99905_9176_1_15 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec99905_9176_1_30 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec99905_9176_1_33 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))

@[reducible] noncomputable def ec99905_9176_1_39 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec99905_9176_1_43 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec99905_9176_1_58 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec99905_9176_1_69 :
    Nat → Nat → Nat :=
  @HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)

@[reducible] noncomputable def ec99905_9176_1_95 :
    Real :=
  ec99905_9176_1_15 ec99905_9176_1_33

@[reducible] noncomputable def ec99905_9176_1_161 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec99905_9416_1_3 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec99905_9416_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 39))

@[reducible] noncomputable def ec99905_9416_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127))

@[reducible] noncomputable def ec99905_9416_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec99905_9416_1_11 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2))

@[reducible] noncomputable def ec99905_9416_1_12 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def ec99905_9416_1_21 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 49))

@[reducible] noncomputable def ec99905_9416_1_22 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 191))

@[reducible] noncomputable def ec99905_9416_1_23 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 19))

@[reducible] noncomputable def ec99905_9416_1_24 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 31))

@[reducible] noncomputable def ec99905_9416_1_26 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4789))

@[reducible] noncomputable def ec99905_9416_1_34 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))

@[reducible] noncomputable def ec99905_9416_1_38 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec99905_9416_1_52 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec99905_9416_1_75 :
    Real → Real → Real :=
  @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd)

@[reducible] noncomputable def ec99905_9416_1_89 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec99905_9416_1_95 :
    Real :=
  ec99905_9416_1_3 ec99905_9416_1_34

@[reducible] noncomputable def ec99905_9416_1_96 :
    Real :=
  ec99905_9416_1_3 ec99905_9416_1_38

@[reducible] noncomputable def ec99905_9642_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 196607999))

@[reducible] noncomputable def ec99905_9642_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2))

@[reducible] noncomputable def ec99905_9642_1_4 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec99905_9642_1_10 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec99905_9642_1_11 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec99905_9642_1_13 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec99905_9642_1_21 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec99905_9724_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 16777215974399))

@[reducible] noncomputable def ec99905_9724_1_2 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec99905_9724_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255999))

@[reducible] noncomputable def ec99905_9724_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 25599))

@[reducible] noncomputable def ec99905_9724_1_13 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec99905_9724_1_17 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec99905_9724_1_27 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec99905_9724_1_30 :
    Real :=
  ec99905_9724_1_2 ec99905_9724_1_13

@[reducible] noncomputable def ec99905_9724_1_45 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec99905_9724_1_53 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec99905_9818_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 989))

@[reducible] noncomputable def ec99905_9818_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 64880639999))

@[reducible] noncomputable def ec99905_9818_1_5 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec99905_9818_1_8 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec99905_9818_1_9 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec99905_9818_1_16 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec99905_9818_1_24 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

/-! ## Terminal compilation -/

@[reducible] noncomputable def ec99905_10398_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3199))

@[reducible] noncomputable def ec99905_10398_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec99905_10398_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 19999))

@[reducible] noncomputable def ec99905_10398_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec99905_10398_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 19899))

@[reducible] noncomputable def ec99905_10398_1_11 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1226))

@[reducible] noncomputable def ec99905_10398_1_22 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 601599))

@[reducible] noncomputable def ec99905_10398_1_25 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4))

@[reducible] noncomputable def ec99905_10398_1_27 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1990068))

@[reducible] noncomputable def ec99905_10398_1_29 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12799))

@[reducible] noncomputable def ec99905_10398_1_30 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 49))

@[reducible] noncomputable def ec99905_10398_1_31 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def ec99905_10398_1_32 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 319))

@[reducible] noncomputable def ec99905_10398_1_33 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 5))

@[reducible] noncomputable def ec99905_10398_1_38 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 614399))

@[reducible] noncomputable def ec99905_10398_1_40 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

@[reducible] noncomputable def ec99905_10398_1_56 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))

@[reducible] noncomputable def ec99905_10398_1_62 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec99905_10398_1_72 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec99905_10398_1_81 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))

@[reducible] noncomputable def ec99905_10398_1_116 :
    Real → Real → Real :=
  @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd)

@[reducible] noncomputable def ec99905_10398_1_117 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec99905_10398_1_303 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec99905_10398_1_393 :
    Real :=
  @OfNat.ofNat Real (nat_lit 7) (@instOfNatAtLeastTwo Real (nat_lit 7) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec99905_10398_1_56 (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))))

@[reducible] noncomputable def ec99905_10578_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec99905_10578_1_15 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2457599))

@[reducible] noncomputable def ec99905_10578_1_33 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec99905_10578_1_36 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))

@[reducible] noncomputable def ec99905_10578_1_41 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))

@[reducible] noncomputable def ec99905_10578_1_56 :
    Nat → Nat → Nat :=
  @HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)

@[reducible] noncomputable def ec99905_10578_1_67 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec99905_11045_1_0 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def ec99905_11045_1_1 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec99905_11045_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def ec99905_11045_1_4 :
    AddGroupWithOne Real :=
  @Ring.toAddGroupWithOne Real Real.instRing

@[reducible] noncomputable def ec99905_11045_1_7 :
    [self : HSub Real Real Real] → Real → Real → Real :=
  @HSub.hSub Real Real Real

@[reducible] noncomputable def ec99905_11045_1_9 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec99905_11045_1_10 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))

@[reducible] noncomputable def ec99905_11045_1_16 :
    Real → Real → Real :=
  @ec99905_11045_1_7 (@instHSub Real Real.instSub)

@[reducible] noncomputable def ec99905_11045_1_18 :
    Real :=
  ec99905_11045_1_1 ec99905_11045_1_10

@[reducible] noncomputable def ec99905_11045_1_25 :
    Nat → Real :=
  @Nat.cast Real (@AddMonoidWithOne.toNatCast Real (@AddGroupWithOne.toAddMonoidWithOne Real ec99905_11045_1_4))

@[reducible] noncomputable def ec99905_11045_1_36 :
    Real :=
  ec99905_11045_1_25 (Nat.succ ec99905_11045_1_10)

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Mobile_Good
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
open Real (exp log)

section Demo

@[reducible] noncomputable def ec12990_1337_1_37 :
    Nat → Nat → Nat :=
  @HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)

@[reducible] noncomputable def ec12990_1337_1_55 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec12990_1786_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535))

@[reducible] noncomputable def ec12990_1786_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 32767999))

@[reducible] noncomputable def ec12990_1786_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec12990_1786_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2799))

@[reducible] noncomputable def ec12990_1786_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 294911999))

@[reducible] noncomputable def ec12990_1786_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def ec12990_1786_1_12 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec12990_1786_1_15 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535999))

@[reducible] noncomputable def ec12990_1786_1_16 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 294911998))

@[reducible] noncomputable def ec12990_1786_1_17 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127999))

@[reducible] noncomputable def ec12990_1786_1_19 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 999))

@[reducible] noncomputable def ec12990_1786_1_22 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 655359999))

@[reducible] noncomputable def ec12990_1786_1_23 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 655359998))

@[reducible] noncomputable def ec12990_1786_1_42 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec12990_1786_1_50 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec12990_1786_1_54 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))

@[reducible] noncomputable def ec12990_1786_1_56 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 20) (instOfNatNat (nat_lit 20))

@[reducible] noncomputable def ec12990_1786_1_58 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

@[reducible] noncomputable def ec12990_1786_1_65 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec12990_1786_1_92 :
    Nat → Nat → Nat :=
  @HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)

@[reducible] noncomputable def ec12990_1786_1_95 :
    Real → Real → Real :=
  @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd)

@[reducible] noncomputable def ec12990_1786_1_96 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec12990_1786_1_107 :
    Real :=
  ec12990_1786_1_12 ec12990_1786_1_56

@[reducible] noncomputable def ec12990_1786_1_114 :
    Real :=
  ec12990_1786_1_12 ec12990_1786_1_54

@[reducible] noncomputable def ec12990_1786_1_187 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec12990_1786_1_253 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec12990_1786_1_58 (@Nat.instNeZeroSucc ec12990_1786_1_54)))

@[reducible] noncomputable def ec12990_1786_1_254 :
    Real :=
  @OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc ec12990_1786_1_58)))

@[reducible] noncomputable def ec12990_2713_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 98999))

@[reducible] noncomputable def ec12990_2713_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec12990_2713_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2))

@[reducible] noncomputable def ec12990_2713_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 6553599999))

@[reducible] noncomputable def ec12990_2713_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 6553599))

@[reducible] noncomputable def ec12990_2713_1_11 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec12990_2713_1_12 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 97999))

@[reducible] noncomputable def ec12990_2713_1_15 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec12990_2713_1_17 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 24))

@[reducible] noncomputable def ec12990_2713_1_21 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 199))

@[reducible] noncomputable def ec12990_2713_1_35 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec12990_2713_1_36 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 20) (instOfNatNat (nat_lit 20))

@[reducible] noncomputable def ec12990_2713_1_41 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec12990_2713_1_42 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec12990_2713_1_45 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec12990_2713_1_58 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec12990_2713_1_118 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec12990_2713_1_164 :
    Real :=
  @OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec12990_2713_1_42 (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))

@[reducible] noncomputable def ec12990_2713_1_177 :
    Real :=
  @Inv.inv Real Real.instInv ec12990_2713_1_164

@[reducible] noncomputable def ec12990_2926_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

@[reducible] noncomputable def ec12990_2926_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 7))

@[reducible] noncomputable def ec12990_2926_1_5 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec12990_2926_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec12990_2926_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec12990_2926_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 299))

@[reducible] noncomputable def ec12990_2926_1_17 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec12990_2926_1_26 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec12990_2926_1_27 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec12990_2926_1_35 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec12990_2926_1_81 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec12990_2926_1_124 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec12990_3722_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 16383999))

@[reducible] noncomputable def ec12990_3722_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 16383))

@[reducible] noncomputable def ec12990_3722_1_8 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec12990_3722_1_16 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec12990_3722_1_22 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec12990_3722_1_88 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec12990_3847_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3244031999899))

@[reducible] noncomputable def ec12990_3847_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 49))

@[reducible] noncomputable def ec12990_3847_1_4 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec12990_3847_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 49499))

@[reducible] noncomputable def ec12990_3847_1_13 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec12990_3847_1_15 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec12990_3847_1_18 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec12990_3847_1_22 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec12990_3847_1_24 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec12990_3847_1_40 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec12990_3847_1_50 :
    Real :=
  @OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc ec12990_3847_1_13)))

@[reducible] noncomputable def ec12990_3847_1_59 :
    Real :=
  @Inv.inv Real Real.instInv ec12990_3847_1_50

end Demo

/-! ## Amplification -/

variable {F U : ℝ}

@[reducible] noncomputable def ec12990_5829_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec12990_5829_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 23))

@[reducible] noncomputable def ec12990_5829_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 79))

@[reducible] noncomputable def ec12990_5829_1_8 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec12990_5829_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3735551))

@[reducible] noncomputable def ec12990_5829_1_14 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec12990_5829_1_16 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 299))

@[reducible] noncomputable def ec12990_5829_1_17 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 11206655))

@[reducible] noncomputable def ec12990_5829_1_26 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec12990_5829_1_32 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec12990_5829_1_38 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec12990_5829_1_44 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec12990_5829_1_48 :
    Real → Real → Real :=
  @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd)

@[reducible] noncomputable def ec12990_5829_1_94 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec12990_5829_1_131 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec12990_6413_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec12990_6413_1_3 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec12990_6413_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 655359999))

@[reducible] noncomputable def ec12990_6413_1_8 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec12990_6413_1_11 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec12990_6413_1_13 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec12990_6413_1_21 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec12990_6584_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 248))

@[reducible] noncomputable def ec12990_6584_1_5 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 250) (instOfNatNat (nat_lit 250))

@[reducible] noncomputable def ec12990_6584_1_6 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec12990_6844_1_0 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec12990_6844_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec12990_6844_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1999))

@[reducible] noncomputable def ec12990_6844_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2621439999))

@[reducible] noncomputable def ec12990_6844_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 32767999))

@[reducible] noncomputable def ec12990_6844_1_12 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec12990_6844_1_17 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec12990_6844_1_24 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec12990_6844_1_26 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))

@[reducible] noncomputable def ec12990_6844_1_27 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100))

@[reducible] noncomputable def ec12990_6844_1_32 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec12990_6844_1_38 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec12990_6844_1_81 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec12990_7183_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 199))

@[reducible] noncomputable def ec12990_7183_1_4 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 50) (instOfNatNat (nat_lit 50))

@[reducible] noncomputable def ec12990_7183_1_5 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 250) (instOfNatNat (nat_lit 250))

@[reducible] noncomputable def ec12990_7183_1_7 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec12990_7330_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec12990_7330_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1999))

@[reducible] noncomputable def ec12990_7330_1_8 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec12990_7330_1_12 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec12990_7330_1_19 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec12990_7330_1_22 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))

@[reducible] noncomputable def ec12990_7330_1_24 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))

@[reducible] noncomputable def ec12990_7330_1_30 :
    Real :=
  @OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)

@[reducible] noncomputable def ec12990_7330_1_35 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec12990_7330_1_39 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec12990_7330_1_64 :
    Real → Real → Real :=
  fun (U : Real) ↦ ec12990_7330_1_39 U

@[reducible] noncomputable def ec12990_7330_1_111 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec12990_7330_1_126 :
    Real → Real :=
  fun (U : Real) ↦ ec12990_7330_1_64 U ec12990_7330_1_35

@[reducible] noncomputable def ec12990_7543_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 115199))

@[reducible] noncomputable def ec12990_7543_1_1 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec12990_7543_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12799))

@[reducible] noncomputable def ec12990_7543_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 7549747187199))

@[reducible] noncomputable def ec12990_7543_1_16 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))

@[reducible] noncomputable def ec12990_7543_1_18 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec12990_7543_1_19 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec12990_7543_1_24 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec12990_7543_1_33 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec12990_7543_1_34 :
    Nat → Nat → Nat :=
  @HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)

@[reducible] noncomputable def ec12990_7543_1_36 :
    Real :=
  ec12990_7543_1_1 ec12990_7543_1_16

@[reducible] noncomputable def ec12990_7543_1_41 :
    Real :=
  ec12990_7543_1_1 ec12990_7543_1_19

@[reducible] noncomputable def ec12990_7543_1_53 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec12990_7844_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 131071))

@[reducible] noncomputable def ec12990_7844_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 32767999))

@[reducible] noncomputable def ec12990_7844_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 196607999))

@[reducible] noncomputable def ec12990_7844_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535))

@[reducible] noncomputable def ec12990_7844_1_12 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec12990_7844_1_13 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 7864319))

@[reducible] noncomputable def ec12990_7844_1_14 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2))

@[reducible] noncomputable def ec12990_7844_1_16 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def ec12990_7844_1_18 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec12990_7844_1_20 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3))

@[reducible] noncomputable def ec12990_7844_1_21 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec12990_7844_1_22 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2999))

@[reducible] noncomputable def ec12990_7844_1_23 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1769471999))

@[reducible] noncomputable def ec12990_7844_1_24 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 5999))

@[reducible] noncomputable def ec12990_7844_1_25 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 49))

@[reducible] noncomputable def ec12990_7844_1_26 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3932159))

@[reducible] noncomputable def ec12990_7844_1_42 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec12990_7844_1_48 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))

@[reducible] noncomputable def ec12990_7844_1_52 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))

@[reducible] noncomputable def ec12990_7844_1_58 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))

@[reducible] noncomputable def ec12990_7844_1_59 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))

@[reducible] noncomputable def ec12990_7844_1_64 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec12990_7844_1_73 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec12990_7844_1_76 :
    Real → Real → Real :=
  @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd)

@[reducible] noncomputable def ec12990_7844_1_78 :
    Nat → Nat → Nat :=
  @HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)

@[reducible] noncomputable def ec12990_7844_1_91 :
    Real :=
  ec12990_7844_1_21 ec12990_7844_1_59

@[reducible] noncomputable def ec12990_7844_1_95 :
    Real :=
  ec12990_7844_1_21 ec12990_7844_1_52

@[reducible] noncomputable def ec12990_7844_1_145 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec12990_8035_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 6553599999))

@[reducible] noncomputable def ec12990_8035_1_4 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec12990_8035_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec12990_8035_1_8 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec12990_8035_1_9 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100))

@[reducible] noncomputable def ec12990_8035_1_12 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec12990_8035_1_22 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec12990_8766_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec12990_8766_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 655359999))

@[reducible] noncomputable def ec12990_8766_1_5 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec12990_8766_1_8 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec12990_8766_1_10 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec12990_8766_1_13 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec12990_8766_1_21 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Mobile_Steps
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
open Real (exp log)

variable {t r : ℝ}
  {K : Type}
  [NormedField K]
  [CharZero K]

@[reducible] noncomputable def ec48820_1754_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 8388607999))

@[reducible] noncomputable def ec48820_1754_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12799))

@[reducible] noncomputable def ec48820_1754_1_9 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec48820_1754_1_12 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec48820_1754_1_15 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec48820_1754_1_27 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec48820_1754_1_30 :
    Real :=
  Real.exp ec48820_1754_1_27

@[reducible] noncomputable def ec48820_2358_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec48820_2358_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

@[reducible] noncomputable def ec48820_2358_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 18))

@[reducible] noncomputable def ec48820_2358_1_8 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec48820_2358_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 49))

@[reducible] noncomputable def ec48820_2358_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def ec48820_2358_1_14 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec48820_2358_1_29 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec48820_2358_1_30 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec48820_2358_1_35 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec48820_2358_1_39 :
    Real → Real → Real :=
  @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd)

@[reducible] noncomputable def ec48820_2358_1_45 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec48820_2358_1_90 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec48820_2358_1_135 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec48820_2358_1_138 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec48820_2358_1_140 :
    Real :=
  Real.exp ec48820_2358_1_135

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Mobile_Transfer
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
open Real (exp log)

variable {t r : ℝ}

@[reducible] noncomputable def ec23643_5585_1_3 :
    [self : OfNat Real (nat_lit 2)] → Real :=
  @OfNat.ofNat Real (nat_lit 2)

@[reducible] noncomputable def ec23643_5585_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4))

@[reducible] noncomputable def ec23643_5585_1_7 :
    [NatCast Real] → [Nat.AtLeastTwo (nat_lit 2)] → OfNat Real (nat_lit 2) :=
  @instOfNatAtLeastTwo Real (nat_lit 2)

@[reducible] noncomputable def ec23643_5585_1_9 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec23643_5585_1_14 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12799))

@[reducible] noncomputable def ec23643_5585_1_18 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec23643_5585_1_21 :
    [self : HMul Real Real Real] → Real → Real → Real :=
  @HMul.hMul Real Real Real

@[reducible] noncomputable def ec23643_5585_1_31 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))

@[reducible] noncomputable def ec23643_5585_1_34 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec23643_5585_1_36 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec23643_5585_1_50 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec23643_5585_1_68 :
    Real :=
  ec23643_5585_1_9 ec23643_5585_1_34

@[reducible] noncomputable def ec23643_5585_1_90 :
    Real :=
  ec23643_5585_1_9 ec23643_5585_1_31

@[reducible] noncomputable def ec23643_5585_1_197 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec23643_5585_1_200 :
    Real :=
  Real.exp ec23643_5585_1_197

@[reducible] noncomputable def ec23643_5955_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 996))

@[reducible] noncomputable def ec23643_5955_1_7 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec23643_5955_1_12 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec23643_5955_1_13 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec23643_5955_1_18 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec23643_5955_1_20 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec23643_5955_1_49 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec23643_5955_1_58 :
    Real :=
  Real.exp ec23643_5955_1_49

@[reducible] noncomputable def ec23643_6442_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 131071999))

@[reducible] noncomputable def ec23643_6442_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def ec23643_6442_1_5 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec23643_6442_1_8 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))

@[reducible] noncomputable def ec23643_6442_1_10 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec23643_6442_1_13 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec23643_6442_1_15 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec23643_6442_1_24 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec23643_6442_1_33 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec23643_6442_1_34 :
    Real :=
  Real.exp ec23643_6442_1_33

@[reducible] noncomputable def ec23643_6659_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1638399))

@[reducible] noncomputable def ec23643_6659_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3))

@[reducible] noncomputable def ec23643_6659_1_5 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def ec23643_6659_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 49))

@[reducible] noncomputable def ec23643_6659_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec23643_6659_1_12 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 349))

@[reducible] noncomputable def ec23643_6659_1_15 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec23643_6659_1_17 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec23643_6659_1_22 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec23643_6659_1_25 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec23643_6659_1_32 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec23643_6659_1_120 :
    Real :=
  @OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec23643_6659_1_22 (@Nat.instNeZeroSucc ec23643_6659_1_17)))

@[reducible] noncomputable def ec23643_6659_1_124 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec23643_6659_1_125 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec23643_6659_1_128 :
    Real :=
  Real.exp ec23643_6659_1_125

@[reducible] noncomputable def ec23643_6659_1_141 :
    Real :=
  ec23643_6659_1_5 ec23643_6659_1_120

@[reducible] noncomputable def ec23643_6659_1_143 :
    Real :=
  ec23643_6659_1_5 ec23643_6659_1_124

@[reducible] noncomputable def ec23643_7481_1_0 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def ec23643_7481_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec23643_7481_1_9 :
    Real → Real :=
  @Neg.neg Real Real.instNeg

@[reducible] noncomputable def ec23643_7481_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1638399))

@[reducible] noncomputable def ec23643_7481_1_11 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 399))

@[reducible] noncomputable def ec23643_7481_1_14 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 24))

@[reducible] noncomputable def ec23643_7481_1_17 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 49))

@[reducible] noncomputable def ec23643_7481_1_19 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 349))

@[reducible] noncomputable def ec23643_7481_1_25 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec23643_7481_1_26 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec23643_7481_1_31 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100))

@[reducible] noncomputable def ec23643_7481_1_36 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec23643_7481_1_37 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

@[reducible] noncomputable def ec23643_7481_1_50 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec23643_7481_1_55 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec23643_7481_1_94 :
    Real → Real → Real :=
  @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid))

@[reducible] noncomputable def ec23643_7481_1_121 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec23643_7481_1_171 :
    Real :=
  @OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec23643_7481_1_26 (@Nat.instNeZeroSucc ec23643_7481_1_36)))

@[reducible] noncomputable def ec23643_7481_1_176 :
    Real :=
  @OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec23643_7481_1_36 (@Nat.instNeZeroSucc ec23643_7481_1_37)))

@[reducible] noncomputable def ec23643_7481_1_177 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec23643_7481_1_179 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec23643_7481_1_37 (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec23643_7481_1_183 :
    Real :=
  Real.exp ec23643_7481_1_177

@[reducible] noncomputable def ec23643_7481_1_197 :
    Real :=
  ec23643_7481_1_0 ec23643_7481_1_171

@[reducible] noncomputable def ec23643_7481_1_198 :
    Real :=
  ec23643_7481_1_0 ec23643_7481_1_179

@[reducible] noncomputable def ec23643_8471_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def ec23643_8471_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1279))

@[reducible] noncomputable def ec23643_8471_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535))

@[reducible] noncomputable def ec23643_8471_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec23643_8471_1_13 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec23643_8471_1_25 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec23643_8471_1_26 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec23643_8471_1_44 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

@[reducible] noncomputable def ec23643_8471_1_49 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec23643_8471_1_57 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec23643_8471_1_275 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec23643_8471_1_44 (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec23643_8471_1_276 :
    Real :=
  @OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec23643_8471_1_26 (@Nat.instNeZeroSucc ec23643_8471_1_44)))

@[reducible] noncomputable def ec23643_8471_1_283 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec23643_8471_1_284 :
    Real :=
  Real.exp ec23643_8471_1_283

@[reducible] noncomputable def ec23643_8471_1_295 :
    Real :=
  @Inv.inv Real Real.instInv ec23643_8471_1_275

/-! ## The mobile obstruction -/

@[reducible] noncomputable def ec23643_11235_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def ec23643_11235_1_2 :
    [self : OfNat Real (nat_lit 2)] → Real :=
  @OfNat.ofNat Real (nat_lit 2)

@[reducible] noncomputable def ec23643_11235_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535))

@[reducible] noncomputable def ec23643_11235_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec23643_11235_1_17 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec23643_11235_1_21 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 18446744073709551615))

@[reducible] noncomputable def ec23643_11235_1_23 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

@[reducible] noncomputable def ec23643_11235_1_24 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec23643_11235_1_27 :
    [Nat.AtLeastTwo (nat_lit 2)] → OfNat Real (nat_lit 2) :=
  @instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast

@[reducible] noncomputable def ec23643_11235_1_29 :
    Nat → Real :=
  fun (d : Nat) ↦ ec23643_11235_1_24 d

@[reducible] noncomputable def ec23643_11235_1_30 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec23643_11235_1_32 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec23643_11235_1_61 :
    Real :=
  @OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)

@[reducible] noncomputable def ec23643_11235_1_63 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec23643_11235_1_76 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec23643_11235_1_83 :
    Real → Real → Real :=
  @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd)

@[reducible] noncomputable def ec23643_11235_1_104 :
    Real :=
  @ec23643_11235_1_2 (@ec23643_11235_1_27 (⟨by decide⟩ : Nat.AtLeastTwo (1 + 1)))

@[reducible] noncomputable def ec23643_11235_1_291 :
    Nat → Real :=
  fun (d : Nat) ↦ ec23643_11235_1_83 (ec23643_11235_1_29 d) ec23643_11235_1_63

@[reducible] noncomputable def ec23643_11235_1_308 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec23643_11235_1_314 :
    Real :=
  Real.exp ec23643_11235_1_308

@[reducible] noncomputable def ec23643_11235_1_351 :
    Nat → Real → Real :=
  fun (d : Nat) ↦ ec23643_11235_1_76 (ec23643_11235_1_291 d)

@[reducible] noncomputable def ec23643_11235_1_411 :
    Nat → Real :=
  fun (d : Nat) ↦ ec23643_11235_1_351 d ec23643_11235_1_63

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Shared_MvPolynomial_RootGrid
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Coefficient extraction over a roots-of-unity grid

The exact sum formula and the bound: apply any linear functional to the coefficient
and to point values; the norm of the former cannot exceed all the latter norms.
Thus no loss in the degree or number of variables. Both results are stated for
univariate and multivariate polynomials over an arbitrary commutative `ℂ`-algebra.

This is the Fourier filter principle (compare e.g. `normalized_sum_zpow_primitive_root`
in `OAI/LinearAlgebra/MatrixMultiplication/AuxiliarySeparation/Separation/Fourier.lean`).
Here we use orthogonality of characters to treat the whole grid uniformly.
-/

section
noncomputable section

variable {A : Type*} [CommRing A] [Algebra ℂ A]
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]

namespace Polynomial

def rootChar (n i : ℕ) : rootsOfUnity n ℂ →* ℂ where
  toFun z := (z.val : ℂ) ^ i
  map_one' := by simp
  map_mul' := by intros; simp [mul_pow]

end Polynomial

namespace MvPolynomial

variable {σ : Type*}

def rootChar (n : ℕ) (d : σ →₀ ℕ) : (σ → rootsOfUnity n ℂ) →* ℂ where
  toFun z := d.prod fun i k => ((z i).val : ℂ) ^ k
  map_one' := by simp
  map_mul' := by intros; simp [mul_pow, Finsupp.prod, Finset.prod_mul_distrib]

end MvPolynomial
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Diagonal_DSLRealize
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
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Diagonal_DiskRouting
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


