-- Prove2me | Definitions.hex_02.hex_43.Def_OAIQ844VE161
-- name    : OAIQ844VE161
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T17:54:22.093864+00:00
-- url     : https://prove2.me/theorems/0243e958-412c-503a-b8e8-7748cc8063b6
-- title:
--   Definitions bundle OAIQ844VE161 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 617 declarations of OpenAI's Lean: 366 definitions and 251 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2342_1_20`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2342_1_21`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2342_1_23`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2342_1_24`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2342_1_25`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2342_1_27`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2342_1_28`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2342_1_29`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2342_1_30`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2342_1_31`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2342_1_33`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2342_1_34`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2342_1_35`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2342_1_36`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2342_1_37`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2342_1_38`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2342_1_39`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2342_1_40`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2342_1_41`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2342_1_42`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2342_1_43`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2342_1_44`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2342_1_45`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2342_1_46`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2342_1_47`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2342_1_49`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2342_1_50`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2342_1_51`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2342_1_52`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2342_1_53`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2342_1_54`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2342_1_56`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2342_1_57`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2342_1_58`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2342_1_59`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2342_1_61`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2342_1_62`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2342_1_63`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2342_1_64`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_2342_1_65` and 326 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_ObstructionOfNetworks`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ObstructionOfNetworks.lean), [`EffectiveVojta_Obstruction_ProbeScales`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeScales.lean), [`EffectiveVojta_Obstruction_SimulationPrimes`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/SimulationPrimes.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE133`, `OAIQ844VE135`, `OAIQ844VE138` and `OAIQ844VE139` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE179`, `OAIQ844VE181`, `OAIQ844VE182` and `OAIQ844VE183`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.MvPolynomial.Supported
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Group.Pointwise.Bounds
import Mathlib.Algebra.Order.Monoid.TypeTags
import Mathlib.Algebra.Order.Pi
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Fin
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.Combinatorics.Additive.Dissociation
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.PerfectPairing.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Hom.Set
import Mathlib.Order.MinMax
import Mathlib.Order.Zorn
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
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.FractionalIdeal.Norm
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
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.WithTop
import Mathlib.Topology.UnitInterval
import Definitions.hex_73.hex_78.Def_OAIQ844VE133
import Definitions.hex_cb.hex_cf.Def_OAIQ844VE135
import Definitions.hex_32.hex_8f.Def_OAIQ844VE138
import Definitions.hex_28.hex_7d.Def_OAIQ844VE139

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ObstructionOfNetworks
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# One-target obstruction from transport networks

Polarization and packet realization convert certificates for the distinguished
target into decoding data. A transport network then produces a stage of
polynomial size with residue data at arbitrarily large certificate primes.
For sufficiently large degree this contradicts `ProbeCost.eventually_undecodable`.

Only decoding at the target is required. The price argument needs a nonzero
determinant there and simulation congruences at the helper labels.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction

open OAI.NumberTheory.ABC Assembly Decoder Transport Filter Real PrimeTransport ProbeCost
open Fintype (card)

attribute [local instance] s_ne_zero

variable {P : ProbeParameters} (w : Inputs P) (A : Fin P.σ.n → w.Axis → ℤ) {T q : ℕ}

theorem ec91635_4426_1_13 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P)

theorem ec91635_4426_1_49 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec91635_4426_1_13 P).2

theorem ec91635_4426_1_79 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec91635_4426_1_56 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec91635_4426_1_56 P))) (ec91635_4426_1_56 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec91635_4426_1_56 P)

theorem ec91635_4426_1_91 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec91635_4426_1_56 P))) (ec91635_4426_1_56 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec91635_4426_1_79 P).2

theorem ec91635_4426_1_107 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec91635_4426_1_90 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec91635_4426_1_90 P))) (ec91635_4426_1_90 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec91635_4426_1_90 P)

theorem ec91635_4426_1_113 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec91635_4426_1_90 P))) (ec91635_4426_1_90 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec91635_4426_1_107 P).2

theorem ec91635_4426_1_126 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec91635_4426_1_105 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec91635_4426_1_105 P))) (ec91635_4426_1_105 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec91635_4426_1_105 P)

theorem ec91635_4426_1_142 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec91635_4426_1_105 P))) (ec91635_4426_1_105 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec91635_4426_1_126 P).2

theorem ec91635_4426_1_156 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec91635_4426_1_119 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec91635_4426_1_119 P))) (ec91635_4426_1_119 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec91635_4426_1_119 P)

theorem ec91635_4426_1_168 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec91635_4426_1_119 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec91635_4426_1_156 P).1

theorem ec91635_4426_1_384 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91635_4426_1_163 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (ec91635_4426_1_168 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H_lo P)

@[reducible] noncomputable def ec91635_4426_1_503 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_493

@[reducible] noncomputable def ec91635_4426_1_518 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_503

@[reducible] noncomputable def ec91635_4426_1_523 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_518

@[reducible] noncomputable def ec91635_4426_1_531 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_523

@[reducible] noncomputable def ec91635_4426_1_541 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_532

@[reducible] noncomputable def ec91635_4426_1_543 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_531

@[reducible] noncomputable def ec91635_4426_1_551 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_543

@[reducible] noncomputable def ec91635_4426_1_557 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_551

@[reducible] noncomputable def ec91635_4426_1_558 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_551

@[reducible] noncomputable def ec91635_4426_1_563 :
    Nat :=
  ec91635_4426_1_557 (nat_lit 1)

@[reducible] noncomputable def ec91635_4426_1_570 :
    Nat :=
  ec91635_4426_1_558 (nat_lit 1)

@[reducible] noncomputable def ec91635_4426_1_577 :
    Nat :=
  ec91635_4426_1_558 ec91635_4426_1_30

@[reducible] noncomputable def ec91635_4426_1_581 :
    Nat :=
  Nat.mul (nat_lit 390) ec91635_4426_1_570

@[reducible] noncomputable def ec91635_4426_1_582 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_561

@[reducible] noncomputable def ec91635_4426_1_586 :
    Nat :=
  ec91635_4426_1_557 ec91635_4426_1_30

@[reducible] noncomputable def ec91635_4426_1_587 :
    Nat :=
  Nat.mul (nat_lit 388) ec91635_4426_1_563

@[reducible] noncomputable def ec91635_4426_1_597 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec91635_4426_1_577

@[reducible] noncomputable def ec91635_4426_1_598 :
    Nat :=
  Nat.add (nat_lit 0) ec91635_4426_1_586

@[reducible] noncomputable def ec91635_4426_1_600 :
    Nat :=
  ec91635_4426_1_557 ec91635_4426_1_68

@[reducible] noncomputable def ec91635_4426_1_601 :
    Nat :=
  ec91635_4426_1_558 ec91635_4426_1_68

@[reducible] noncomputable def ec91635_4426_1_603 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec91635_4426_1_586

@[reducible] noncomputable def ec91635_4426_1_620 :
    Nat :=
  ec91635_4426_1_557 ec91635_4426_1_140

@[reducible] noncomputable def ec91635_4426_1_621 :
    Nat :=
  Nat.mul (nat_lit 256) ec91635_4426_1_600

@[reducible] noncomputable def ec91635_4426_1_633 :
    Nat :=
  ec91635_4426_1_558 ec91635_4426_1_140

@[reducible] noncomputable def ec91635_4426_1_641 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 18851756543192603257676013920762595469829891686399)) ec91635_4426_1_598

@[reducible] noncomputable def ec91635_4426_1_657 :
    Nat :=
  ec91635_4426_1_558 ec91635_4426_1_180

@[reducible] noncomputable def ec91635_4426_1_664 :
    Nat :=
  ec91635_4426_1_557 ec91635_4426_1_180

@[reducible] noncomputable def ec91635_4426_1_665 :
    Nat :=
  Nat.mul (nat_lit 256) ec91635_4426_1_633

@[reducible] noncomputable def ec91635_4426_1_679 :
    Nat :=
  ec91635_4426_1_557 ec91635_4426_1_234

@[reducible] noncomputable def ec91635_4426_1_680 :
    Nat :=
  ec91635_4426_1_558 ec91635_4426_1_234

@[reducible] noncomputable def ec91635_4426_1_687 :
    Nat :=
  ec91635_4426_1_558 ec91635_4426_1_274

theorem ec91635_4426_1_688 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec91635_4426_1_686 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec91635_4426_1_686 P))) (ec91635_4426_1_686 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec91635_4426_1_686 P)

@[reducible] noncomputable def ec91635_4426_1_698 :
    Nat :=
  ec91635_4426_1_557 ec91635_4426_1_274

theorem ec91635_4426_1_699 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec91635_4426_1_686 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec91635_4426_1_688 P).1

theorem ec91635_4426_1_700 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec91635_4426_1_686 P))) (ec91635_4426_1_686 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec91635_4426_1_688 P).2

@[reducible] noncomputable def ec91635_4426_1_708 :
    Nat :=
  ec91635_4426_1_557 ec91635_4426_1_305

@[reducible] noncomputable def ec91635_4426_1_714 :
    Nat :=
  ec91635_4426_1_558 ec91635_4426_1_305

@[reducible] noncomputable def ec91635_4426_1_721 :
    Nat :=
  ec91635_4426_1_557 ec91635_4426_1_334

@[reducible] noncomputable def ec91635_4426_1_722 :
    Nat :=
  ec91635_4426_1_558 ec91635_4426_1_334

@[reducible] noncomputable def ec91635_4426_1_724 :
    Nat :=
  Nat.mul (nat_lit 65536) ec91635_4426_1_714

theorem ec91635_4426_1_728 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_4426_1_690 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_4426_1_690 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_4426_1_690 P) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_4426_1_690 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec91635_4426_1_690 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_4426_1_690 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec91635_4426_1_690 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_4426_1_690 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_4426_1_690 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_4426_1_690 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_4426_1_690 P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_4426_1_690 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec91635_4426_1_690 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_4426_1_690 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec91635_4426_1_690 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_4426_1_690 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_4426_1_690 P) → @LE.le.{0} Real Real.instLE (ec91635_4426_1_690 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_4426_1_690 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_4426_1_690 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_4426_1_690 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_4426_1_690 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_4426_1_690 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_4426_1_690 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_4426_1_690 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_4426_1_690 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec91635_4426_1_690 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

@[reducible] noncomputable def ec91635_4426_1_731 :
    Nat :=
  ec91635_4426_1_557 ec91635_4426_1_356

@[reducible] noncomputable def ec91635_4426_1_737 :
    Nat :=
  ec91635_4426_1_558 ec91635_4426_1_356

@[reducible] noncomputable def ec91635_4426_1_744 :
    Nat :=
  ec91635_4426_1_558 ec91635_4426_1_374

@[reducible] noncomputable def ec91635_4426_1_745 :
    Nat :=
  ec91635_4426_1_557 ec91635_4426_1_374

@[reducible] noncomputable def ec91635_4426_1_752 :
    Nat :=
  ec91635_4426_1_558 ec91635_4426_1_395

@[reducible] noncomputable def ec91635_4426_1_754 :
    Nat :=
  ec91635_4426_1_557 ec91635_4426_1_395

@[reducible] noncomputable def ec91635_4426_1_766 :
    Nat :=
  ec91635_4426_1_557 ec91635_4426_1_407

@[reducible] noncomputable def ec91635_4426_1_770 :
    Nat :=
  ec91635_4426_1_558 ec91635_4426_1_407

@[reducible] noncomputable def ec91635_4426_1_773 :
    Nat :=
  Nat.mul (nat_lit 65536) ec91635_4426_1_752

@[reducible] noncomputable def ec91635_4426_1_790 :
    Nat :=
  ec91635_4426_1_558 ec91635_4426_1_415

@[reducible] noncomputable def ec91635_4426_1_792 :
    Nat :=
  ec91635_4426_1_557 ec91635_4426_1_415

@[reducible] noncomputable def ec91635_4426_1_803 :
    Nat :=
  ec91635_4426_1_558 ec91635_4426_1_434

@[reducible] noncomputable def ec91635_4426_1_807 :
    Nat :=
  ec91635_4426_1_557 ec91635_4426_1_434

@[reducible] noncomputable def ec91635_4426_1_808 :
    Nat :=
  Nat.mul (nat_lit 65536) ec91635_4426_1_790

@[reducible] noncomputable def ec91635_4426_1_815 :
    Nat :=
  ec91635_4426_1_558 ec91635_4426_1_452

@[reducible] noncomputable def ec91635_4426_1_820 :
    Nat :=
  ec91635_4426_1_557 ec91635_4426_1_452

@[reducible] noncomputable def ec91635_4426_1_828 :
    Nat :=
  ec91635_4426_1_558 ec91635_4426_1_468

@[reducible] noncomputable def ec91635_4426_1_829 :
    Nat :=
  ec91635_4426_1_557 ec91635_4426_1_468

theorem ec91635_4426_1_830 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) ec91635_4426_1_380 (ec91635_4426_1_471 P)) (ec91635_4426_1_471 P) Bool.true (nat_lit 390) (nat_lit 1) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec91635_4426_1_380 (ec91635_4426_1_471 P) Bool.true (nat_lit 390) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.negate ec91635_4426_1_344 Bool.false (nat_lit 390) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 390)))

@[reducible] noncomputable def ec91635_4426_1_832 :
    Nat :=
  ec91635_4426_1_558 ec91635_4426_1_479

@[reducible] noncomputable def ec91635_4426_1_839 :
    Nat :=
  ec91635_4426_1_557 ec91635_4426_1_479

@[reducible] noncomputable def ec91635_4426_1_841 :
    Nat :=
  ec91635_4426_1_558 ec91635_4426_1_493

@[reducible] noncomputable def ec91635_4426_1_844 :
    Nat :=
  ec91635_4426_1_557 ec91635_4426_1_493

@[reducible] noncomputable def ec91635_4426_1_853 :
    Nat :=
  ec91635_4426_1_558 ec91635_4426_1_503

@[reducible] noncomputable def ec91635_4426_1_855 :
    Nat :=
  ec91635_4426_1_557 ec91635_4426_1_503

@[reducible] noncomputable def ec91635_4426_1_860 :
    Nat :=
  Nat.mul (nat_lit 256) ec91635_4426_1_853

@[reducible] noncomputable def ec91635_4426_1_861 :
    Nat :=
  ec91635_4426_1_558 ec91635_4426_1_518

@[reducible] noncomputable def ec91635_4426_1_867 :
    Nat :=
  ec91635_4426_1_557 ec91635_4426_1_518

@[reducible] noncomputable def ec91635_4426_1_869 :
    Nat :=
  ec91635_4426_1_557 ec91635_4426_1_523

@[reducible] noncomputable def ec91635_4426_1_872 :
    Nat :=
  Nat.mul (nat_lit 65536) ec91635_4426_1_861

@[reducible] noncomputable def ec91635_4426_1_875 :
    Nat :=
  ec91635_4426_1_558 ec91635_4426_1_523

@[reducible] noncomputable def ec91635_4426_1_883 :
    Nat :=
  ec91635_4426_1_558 ec91635_4426_1_531

@[reducible] noncomputable def ec91635_4426_1_887 :
    Nat :=
  ec91635_4426_1_557 ec91635_4426_1_531

@[reducible] noncomputable def ec91635_4426_1_892 :
    Nat :=
  Nat.mul (nat_lit 65536) ec91635_4426_1_883

@[reducible] noncomputable def ec91635_4426_1_894 :
    Nat :=
  ec91635_4426_1_558 ec91635_4426_1_543

@[reducible] noncomputable def ec91635_4426_1_896 :
    Nat :=
  ec91635_4426_1_557 ec91635_4426_1_543

@[reducible] noncomputable def ec91635_4426_1_916 :
    Nat :=
  Nat.add ec91635_4426_1_601 ec91635_4426_1_581

@[reducible] noncomputable def ec91635_4426_1_921 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 216137727)) ec91635_4426_1_916

@[reducible] noncomputable def ec91635_4426_1_923 :
    Nat :=
  Nat.add ec91635_4426_1_597 ec91635_4426_1_620

@[reducible] noncomputable def ec91635_4426_1_925 :
    Nat :=
  Nat.add ec91635_4426_1_664 ec91635_4426_1_603

@[reducible] noncomputable def ec91635_4426_1_926 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1021955769964862182846244061183)) ec91635_4426_1_923

@[reducible] noncomputable def ec91635_4426_1_933 :
    Nat :=
  Nat.add ec91635_4426_1_698 ec91635_4426_1_603

@[reducible] noncomputable def ec91635_4426_1_937 :
    Nat :=
  Nat.add ec91635_4426_1_657 ec91635_4426_1_679

@[reducible] noncomputable def ec91635_4426_1_942 :
    Nat :=
  ec91635_4426_1_26 ec91635_4426_1_937

@[reducible] noncomputable def ec91635_4426_1_946 :
    Nat :=
  Nat.add ec91635_4426_1_745 ec91635_4426_1_603

@[reducible] noncomputable def ec91635_4426_1_952 :
    Nat :=
  Nat.add ec91635_4426_1_687 ec91635_4426_1_721

@[reducible] noncomputable def ec91635_4426_1_953 :
    Nat :=
  Nat.add ec91635_4426_1_766 ec91635_4426_1_603

@[reducible] noncomputable def ec91635_4426_1_957 :
    Nat :=
  ec91635_4426_1_34 ec91635_4426_1_952

@[reducible] noncomputable def ec91635_4426_1_965 :
    Nat :=
  Nat.add ec91635_4426_1_820 ec91635_4426_1_603

@[reducible] noncomputable def ec91635_4426_1_967 :
    Nat :=
  Nat.add ec91635_4426_1_680 ec91635_4426_1_792

@[reducible] noncomputable def ec91635_4426_1_969 :
    Nat :=
  Nat.add ec91635_4426_1_621 ec91635_4426_1_820

@[reducible] noncomputable def ec91635_4426_1_972 :
    Nat :=
  Nat.add ec91635_4426_1_737 ec91635_4426_1_745

@[reducible] noncomputable def ec91635_4426_1_978 :
    Nat :=
  ec91635_4426_1_26 ec91635_4426_1_967

@[reducible] noncomputable def ec91635_4426_1_979 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 844287)) ec91635_4426_1_969

@[reducible] noncomputable def ec91635_4426_1_984 :
    Nat :=
  ec91635_4426_1_44 ec91635_4426_1_972

@[reducible] noncomputable def ec91635_4426_1_994 :
    Nat :=
  Nat.add ec91635_4426_1_828 ec91635_4426_1_708

@[reducible] noncomputable def ec91635_4426_1_995 :
    Nat :=
  Nat.add ec91635_4426_1_770 ec91635_4426_1_754

@[reducible] noncomputable def ec91635_4426_1_998 :
    Nat :=
  Nat.add ec91635_4426_1_587 ec91635_4426_1_896

@[reducible] noncomputable def ec91635_4426_1_1002 :
    Nat :=
  ec91635_4426_1_46 ec91635_4426_1_995

@[reducible] noncomputable def ec91635_4426_1_1003 :
    Nat :=
  ec91635_4426_1_1 ec91635_4426_1_994

@[reducible] noncomputable def ec91635_4426_1_1004 :
    Nat :=
  Nat.add ec91635_4426_1_665 ec91635_4426_1_869

theorem ec91635_4426_1_1007 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_4426_1_690 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec91635_4426_1_728 P).1 (ec91635_4426_1_699 P) (ec91635_4426_1_384 P)

@[reducible] noncomputable def ec91635_4426_1_1009 :
    Nat :=
  ec91635_4426_1_1 ec91635_4426_1_998

@[reducible] noncomputable def ec91635_4426_1_1011 :
    Nat :=
  ec91635_4426_1_40 ec91635_4426_1_1004

@[reducible] noncomputable def ec91635_4426_1_1014 :
    Nat :=
  Nat.add ec91635_4426_1_721 ec91635_4426_1_855

@[reducible] noncomputable def ec91635_4426_1_1020 :
    Nat :=
  Nat.add ec91635_4426_1_860 ec91635_4426_1_731

@[reducible] noncomputable def ec91635_4426_1_1023 :
    Nat :=
  Nat.add ec91635_4426_1_815 ec91635_4426_1_807

@[reducible] noncomputable def ec91635_4426_1_1025 :
    Nat :=
  Nat.add ec91635_4426_1_722 ec91635_4426_1_887

@[reducible] noncomputable def ec91635_4426_1_1029 :
    Nat :=
  ec91635_4426_1_1 ec91635_4426_1_1023

@[reducible] noncomputable def ec91635_4426_1_1031 :
    Nat :=
  ec91635_4426_1_44 ec91635_4426_1_1020

@[reducible] noncomputable def ec91635_4426_1_1038 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 14182485327871)) ec91635_4426_1_1025

@[reducible] noncomputable def ec91635_4426_1_1041 :
    Nat :=
  Nat.add ec91635_4426_1_803 ec91635_4426_1_844

@[reducible] noncomputable def ec91635_4426_1_1044 :
    Nat :=
  ec91635_4426_1_1 ec91635_4426_1_1041

@[reducible] noncomputable def ec91635_4426_1_1047 :
    Nat :=
  Nat.add ec91635_4426_1_832 ec91635_4426_1_841

theorem ec91635_4426_1_1072 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec91635_4426_1_685 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 390) (ec91635_4426_1_471 P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec91635_4426_1_685 P) (ec91635_4426_1_471 P) Bool.true (nat_lit 390) (nat_lit 0) (ec91635_4426_1_830 P)

theorem ec91635_4426_1_1073 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec91635_4426_1_686 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 388) (ec91635_4426_1_471 P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec91635_4426_1_686 P) (ec91635_4426_1_471 P) Bool.true (nat_lit 388) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec91635_4426_1_383 (ec91635_4426_1_471 P) Bool.true (nat_lit 388) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.negate ec91635_4426_1_347 Bool.false (nat_lit 388) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 388))))

@[reducible] noncomputable def ec91635_4426_1_1074 :
    Nat :=
  Nat.add ec91635_4426_1_894 ec91635_4426_1_839

@[reducible] noncomputable def ec91635_4426_1_1075 :
    Nat :=
  Nat.add ec91635_4426_1_641 ec91635_4426_1_942

@[reducible] noncomputable def ec91635_4426_1_1076 :
    Nat :=
  Nat.add ec91635_4426_1_875 ec91635_4426_1_867

@[reducible] noncomputable def ec91635_4426_1_1077 :
    Nat :=
  ec91635_4426_1_1 ec91635_4426_1_1074

@[reducible] noncomputable def ec91635_4426_1_1080 :
    Nat :=
  ec91635_4426_1_40 ec91635_4426_1_1076

@[reducible] noncomputable def ec91635_4426_1_1082 :
    Nat :=
  Nat.add ec91635_4426_1_773 ec91635_4426_1_925

@[reducible] noncomputable def ec91635_4426_1_1087 :
    Nat :=
  ec91635_4426_1_26 ec91635_4426_1_1082

@[reducible] noncomputable def ec91635_4426_1_1088 :
    Nat :=
  Nat.add ec91635_4426_1_724 ec91635_4426_1_946

@[reducible] noncomputable def ec91635_4426_1_1092 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3314)) ec91635_4426_1_1088

@[reducible] noncomputable def ec91635_4426_1_1094 :
    Nat :=
  Nat.add ec91635_4426_1_808 ec91635_4426_1_933

@[reducible] noncomputable def ec91635_4426_1_1096 :
    Nat :=
  ec91635_4426_1_34 ec91635_4426_1_1094

@[reducible] noncomputable def ec91635_4426_1_1116 :
    Nat :=
  Nat.add ec91635_4426_1_872 ec91635_4426_1_953

@[reducible] noncomputable def ec91635_4426_1_1117 :
    Nat :=
  ec91635_4426_1_46 ec91635_4426_1_1116

@[reducible] noncomputable def ec91635_4426_1_1118 :
    Nat :=
  Nat.add ec91635_4426_1_744 ec91635_4426_1_1014

@[reducible] noncomputable def ec91635_4426_1_1133 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3327)) ec91635_4426_1_1118

@[reducible] noncomputable def ec91635_4426_1_1134 :
    Nat :=
  Nat.add ec91635_4426_1_892 ec91635_4426_1_965

@[reducible] noncomputable def ec91635_4426_1_1137 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 216407551)) ec91635_4426_1_1134

@[reducible] noncomputable def ec91635_4426_1_1143 :
    Nat :=
  Nat.add ec91635_4426_1_1047 ec91635_4426_1_829

@[reducible] noncomputable def ec91635_4426_1_1144 :
    Nat :=
  ec91635_4426_1_1 ec91635_4426_1_1143

@[reducible] noncomputable def ec91635_4426_1_1151 :
    Nat :=
  Nat.add ec91635_4426_1_926 ec91635_4426_1_1011

@[reducible] noncomputable def ec91635_4426_1_1159 :
    Nat :=
  Nat.add ec91635_4426_1_1002 ec91635_4426_1_978

@[reducible] noncomputable def ec91635_4426_1_1165 :
    Nat :=
  Nat.add ec91635_4426_1_979 ec91635_4426_1_1031

@[reducible] noncomputable def ec91635_4426_1_1173 :
    Nat :=
  Nat.add ec91635_4426_1_957 ec91635_4426_1_1075

@[reducible] noncomputable def ec91635_4426_1_1178 :
    Nat :=
  Nat.add ec91635_4426_1_1077 ec91635_4426_1_1009

@[reducible] noncomputable def ec91635_4426_1_1180 :
    Nat :=
  Nat.add ec91635_4426_1_1003 ec91635_4426_1_1092

@[reducible] noncomputable def ec91635_4426_1_1184 :
    Nat :=
  Nat.add ec91635_4426_1_1044 ec91635_4426_1_1087

@[reducible] noncomputable def ec91635_4426_1_1198 :
    Nat :=
  Nat.add ec91635_4426_1_1133 ec91635_4426_1_1080

@[reducible] noncomputable def ec91635_4426_1_1200 :
    Nat :=
  Nat.add ec91635_4426_1_984 ec91635_4426_1_1159

@[reducible] noncomputable def ec91635_4426_1_1206 :
    Nat :=
  Nat.add ec91635_4426_1_1117 ec91635_4426_1_1137

@[reducible] noncomputable def ec91635_4426_1_1209 :
    Nat :=
  Nat.add ec91635_4426_1_921 ec91635_4426_1_1184

@[reducible] noncomputable def ec91635_4426_1_1215 :
    Nat :=
  Nat.add ec91635_4426_1_1038 ec91635_4426_1_1178

@[reducible] noncomputable def ec91635_4426_1_1227 :
    Nat :=
  Nat.add ec91635_4426_1_1151 ec91635_4426_1_1165

@[reducible] noncomputable def ec91635_4426_1_1228 :
    Nat :=
  Nat.add ec91635_4426_1_1029 ec91635_4426_1_1198

@[reducible] noncomputable def ec91635_4426_1_1231 :
    Nat :=
  Nat.add ec91635_4426_1_1144 ec91635_4426_1_1180

@[reducible] noncomputable def ec91635_4426_1_1240 :
    Nat :=
  Nat.add ec91635_4426_1_1096 ec91635_4426_1_1206

@[reducible] noncomputable def ec91635_4426_1_1247 :
    Nat :=
  Nat.add ec91635_4426_1_1173 ec91635_4426_1_1200

@[reducible] noncomputable def ec91635_4426_1_1262 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 75407026172770413035079308209041454827065068762164) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_493) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_493 (ec91635_4426_1_54 P) (ec91635_4426_1_1256 P)

@[reducible] noncomputable def ec91635_4426_1_1263 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 278755061452046277553586470688294823917795200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_561) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_561 ec91635_4426_1_52 (ec91635_4426_1_1258 P)

@[reducible] noncomputable def ec91635_4426_1_1264 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1038459371706965525818691184606042048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_532) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_532 (ec91635_4426_1_707 P) (ec91635_4426_1_1259 P)

@[reducible] noncomputable def ec91635_4426_1_1266 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P)

@[reducible] noncomputable def ec91635_4426_1_1280 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 75407026172770413035079308209041454827065068762164) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_503) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_503 (ec91635_4426_1_750 P) (ec91635_4426_1_1262 P)

@[reducible] noncomputable def ec91635_4426_1_1283 :
    Nat :=
  Nat.add ec91635_4426_1_1228 ec91635_4426_1_1215

@[reducible] noncomputable def ec91635_4426_1_1285 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (ec91635_4426_1_1264 P)

@[reducible] noncomputable def ec91635_4426_1_1300 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 75407026172770413035079308209041454827065068762164) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_518) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_518 (ec91635_4426_1_116 P) (ec91635_4426_1_1280 P)

@[reducible] noncomputable def ec91635_4426_1_1302 :
    Nat :=
  Nat.add ec91635_4426_1_1209 ec91635_4426_1_1240

@[reducible] noncomputable def ec91635_4426_1_1306 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 75407026172770413035079308209041454827065068762164) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_523) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_523 (ec91635_4426_1_56 P) (ec91635_4426_1_1300 P)

@[reducible] noncomputable def ec91635_4426_1_1308 :
    Nat :=
  Nat.add ec91635_4426_1_1231 ec91635_4426_1_1227

@[reducible] noncomputable def ec91635_4426_1_1310 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 75407026172770413035079308209041454827065068762164) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_531) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_531 (ec91635_4426_1_170 P) (ec91635_4426_1_1306 P)

@[reducible] noncomputable def ec91635_4426_1_1311 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 75407026172770413035079308209041454827065068762164) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_543) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_543 (ec91635_4426_1_686 P) (ec91635_4426_1_1310 P)

@[reducible] noncomputable def ec91635_4426_1_1313 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_551 (ec91635_4426_1_1311 P)

theorem ec91635_4426_1_1314 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 75407026172770413035079308209041454827065068762164) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_551 (ec91635_4426_1_1311 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75407026172770413035079308209041454827065068762164) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 75407026172770413035079308209041454827065068762164) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_551 (ec91635_4426_1_1311 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_551 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_551 (ec91635_4426_1_1311 P)

theorem ec91635_4426_1_1315 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 75407026172770413035079308209041454827065068762164) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_551 (ec91635_4426_1_1311 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75407026172770413035079308209041454827065068762164) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 75407026172770413035079308209041454827065068762164) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_551 (ec91635_4426_1_1311 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_551 (ec91635_4426_1_1311 P)

theorem ec91635_4426_1_1316 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 75407026172770413035079308209041454827065068762164) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_551 (ec91635_4426_1_1311 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75407026172770413035079308209041454827065068762164) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 75407026172770413035079308209041454827065068762164) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_551 (ec91635_4426_1_1311 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_551 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_551 (ec91635_4426_1_1311 P)

theorem ec91635_4426_1_1317 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_551 (ec91635_4426_1_1311 P) ec91635_4426_1_551 (ec91635_4426_1_1311 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_551 (ec91635_4426_1_1311 P)

theorem ec91635_4426_1_1318 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1313 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1313 P) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec91635_4426_1_1313 P)

theorem ec91635_4426_1_1319 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1313 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1313 P) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec91635_4426_1_1313 P)

theorem ec91635_4426_1_1320 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1313 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1313 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec91635_4426_1_1313 P)

theorem ec91635_4426_1_1321 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1313 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1313 P) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec91635_4426_1_1313 P)

theorem ec91635_4426_1_1322 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec91635_4426_1_1313 P)

theorem ec91635_4426_1_1323 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec91635_4426_1_1313 P)

theorem ec91635_4426_1_1324 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1313 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1313 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec91635_4426_1_1313 P)

theorem ec91635_4426_1_1325 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1313 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1313 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) k :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec91635_4426_1_1313 P)

theorem ec91635_4426_1_1326 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1313 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1313 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec91635_4426_1_1313 P)

theorem ec91635_4426_1_1327 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1313 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1313 P) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1313 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec91635_4426_1_1313 P)

@[reducible] noncomputable def ec91635_4426_1_1342 :
    Nat :=
  Nat.add ec91635_4426_1_1247 ec91635_4426_1_1283

@[reducible] noncomputable def ec91635_4426_1_1348 :
    Nat :=
  Nat.add ec91635_4426_1_1302 ec91635_4426_1_1308

theorem ec91635_4426_1_1357 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_551 (ec91635_4426_1_1311 P) ec91635_4426_1_543 (ec91635_4426_1_1310 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1315 P ec91635_4426_1_543 (ec91635_4426_1_686 P) (ec91635_4426_1_1310 P) (ec91635_4426_1_1317 P)

theorem ec91635_4426_1_1360 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_551 (ec91635_4426_1_1311 P) ec91635_4426_1_531 (ec91635_4426_1_1306 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1315 P ec91635_4426_1_531 (ec91635_4426_1_170 P) (ec91635_4426_1_1306 P) (ec91635_4426_1_1357 P)

theorem ec91635_4426_1_1365 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_551 (ec91635_4426_1_1311 P) ec91635_4426_1_523 (ec91635_4426_1_1300 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1315 P ec91635_4426_1_523 (ec91635_4426_1_56 P) (ec91635_4426_1_1300 P) (ec91635_4426_1_1360 P)

theorem ec91635_4426_1_1377 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1313 P) (ec91635_4426_1_116 P) ec91635_4426_1_867 → @Eq.{1} Real (ec91635_4426_1_116 P) (ec91635_4426_1_56 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_875 ec91635_4426_1_867) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1319 P (ec91635_4426_1_56 P) (ec91635_4426_1_116 P) ec91635_4426_1_875 ec91635_4426_1_867 (ec91635_4426_1_1316 P ec91635_4426_1_523 (ec91635_4426_1_56 P) (ec91635_4426_1_1300 P) (ec91635_4426_1_1360 P))

theorem ec91635_4426_1_1386 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_551 (ec91635_4426_1_1311 P)) (ec91635_4426_1_116 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_551 ec91635_4426_1_518) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1314 P ec91635_4426_1_518 (ec91635_4426_1_116 P) (ec91635_4426_1_1280 P) (ec91635_4426_1_1365 P)

theorem ec91635_4426_1_1388 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_551 (ec91635_4426_1_1311 P) ec91635_4426_1_518 (ec91635_4426_1_1280 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1315 P ec91635_4426_1_518 (ec91635_4426_1_116 P) (ec91635_4426_1_1280 P) (ec91635_4426_1_1365 P)

theorem ec91635_4426_1_1411 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_551 (ec91635_4426_1_1311 P)) (ec91635_4426_1_750 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_551 ec91635_4426_1_503) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1314 P ec91635_4426_1_503 (ec91635_4426_1_750 P) (ec91635_4426_1_1262 P) (ec91635_4426_1_1388 P)

theorem ec91635_4426_1_1412 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_551 (ec91635_4426_1_1311 P) ec91635_4426_1_503 (ec91635_4426_1_1262 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1315 P ec91635_4426_1_503 (ec91635_4426_1_750 P) (ec91635_4426_1_1262 P) (ec91635_4426_1_1388 P)

theorem ec91635_4426_1_1433 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_551 (ec91635_4426_1_1311 P) ec91635_4426_1_493 (ec91635_4426_1_1256 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1315 P ec91635_4426_1_493 (ec91635_4426_1_54 P) (ec91635_4426_1_1256 P) (ec91635_4426_1_1412 P)

theorem ec91635_4426_1_1434 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_551 (ec91635_4426_1_1311 P)) (ec91635_4426_1_54 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_551 ec91635_4426_1_493) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1314 P ec91635_4426_1_493 (ec91635_4426_1_54 P) (ec91635_4426_1_1256 P) (ec91635_4426_1_1412 P)

theorem ec91635_4426_1_1435 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_551 (ec91635_4426_1_1311 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_4426_1_54 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_551 ec91635_4426_1_493) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1316 P ec91635_4426_1_493 (ec91635_4426_1_54 P) (ec91635_4426_1_1256 P) (ec91635_4426_1_1412 P)

theorem ec91635_4426_1_1458 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_551 (ec91635_4426_1_1311 P)) (ec91635_4426_1_705 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_551 ec91635_4426_1_479) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1314 P ec91635_4426_1_479 (ec91635_4426_1_705 P) (ec91635_4426_1_1251 P) (ec91635_4426_1_1433 P)

theorem ec91635_4426_1_1459 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_551 (ec91635_4426_1_1311 P) ec91635_4426_1_479 (ec91635_4426_1_1251 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1315 P ec91635_4426_1_479 (ec91635_4426_1_705 P) (ec91635_4426_1_1251 P) (ec91635_4426_1_1433 P)

theorem ec91635_4426_1_1460 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_551 (ec91635_4426_1_1311 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_4426_1_705 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_551 ec91635_4426_1_479) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1316 P ec91635_4426_1_479 (ec91635_4426_1_705 P) (ec91635_4426_1_1251 P) (ec91635_4426_1_1433 P)

theorem ec91635_4426_1_1479 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1313 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_4426_1_54 P)) ec91635_4426_1_841 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1313 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4426_1_705 P) (ec91635_4426_1_54 P))) (Nat.add ec91635_4426_1_832 ec91635_4426_1_841) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec91635_4426_1_1313 P) (ec91635_4426_1_705 P) (ec91635_4426_1_54 P) ec91635_4426_1_832 ec91635_4426_1_841 (ec91635_4426_1_1460 P)

theorem ec91635_4426_1_1485 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_551 (ec91635_4426_1_1311 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_4426_1_761 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_551 ec91635_4426_1_468) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1316 P ec91635_4426_1_468 (ec91635_4426_1_761 P) (ec91635_4426_1_1243 P) (ec91635_4426_1_1459 P)

theorem ec91635_4426_1_1486 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_551 (ec91635_4426_1_1311 P) ec91635_4426_1_468 (ec91635_4426_1_1243 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1315 P ec91635_4426_1_468 (ec91635_4426_1_761 P) (ec91635_4426_1_1243 P) (ec91635_4426_1_1459 P)

theorem ec91635_4426_1_1487 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_551 (ec91635_4426_1_1311 P)) (ec91635_4426_1_761 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_551 ec91635_4426_1_468) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1314 P ec91635_4426_1_468 (ec91635_4426_1_761 P) (ec91635_4426_1_1243 P) (ec91635_4426_1_1459 P)

theorem ec91635_4426_1_1501 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec91635_4426_1_116 P) (ec91635_4426_1_56 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_875 ec91635_4426_1_867) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1377 P (ec91635_4426_1_1386 P)

theorem ec91635_4426_1_1502 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_875 ec91635_4426_1_867) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1501 P (ec91635_4426_1_91 P)

theorem ec91635_4426_1_1505 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1313 P) (ec91635_4426_1_842 P) ec91635_4426_1_708 → @LT.lt.{0} Real Real.instLT (ec91635_4426_1_761 P) (ec91635_4426_1_842 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_828 ec91635_4426_1_708) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1326 P (ec91635_4426_1_761 P) (ec91635_4426_1_842 P) ec91635_4426_1_828 ec91635_4426_1_708 (ec91635_4426_1_1485 P)

theorem ec91635_4426_1_1508 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_551 (ec91635_4426_1_1311 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_4426_1_119 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_551 ec91635_4426_1_452) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1316 P ec91635_4426_1_452 (ec91635_4426_1_119 P) (ec91635_4426_1_1238 P) (ec91635_4426_1_1486 P)

theorem ec91635_4426_1_1510 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_551 (ec91635_4426_1_1311 P) ec91635_4426_1_452 (ec91635_4426_1_1238 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1315 P ec91635_4426_1_452 (ec91635_4426_1_119 P) (ec91635_4426_1_1238 P) (ec91635_4426_1_1486 P)

theorem ec91635_4426_1_1523 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.mul (Nat.succ (nat_lit 3992014726425242901743140863)) ec91635_4426_1_1076) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1323 P ec91635_4426_1_1076 Bool.false (nat_lit 3992014726425242901743140863) (ec91635_4426_1_1502 P)

theorem ec91635_4426_1_1528 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec91635_4426_1_705 P) (ec91635_4426_1_686 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_894 ec91635_4426_1_839) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1319 P (ec91635_4426_1_686 P) (ec91635_4426_1_705 P) ec91635_4426_1_894 ec91635_4426_1_839 (ec91635_4426_1_1316 P ec91635_4426_1_543 (ec91635_4426_1_686 P) (ec91635_4426_1_1310 P) (ec91635_4426_1_1317 P)) (ec91635_4426_1_1458 P)

theorem ec91635_4426_1_1530 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1313 P) (ec91635_4426_1_211 P) ec91635_4426_1_807 → @Eq.{1} Real (ec91635_4426_1_211 P) (ec91635_4426_1_119 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_815 ec91635_4426_1_807) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1319 P (ec91635_4426_1_119 P) (ec91635_4426_1_211 P) ec91635_4426_1_815 ec91635_4426_1_807 (ec91635_4426_1_1508 P)

theorem ec91635_4426_1_1531 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_894 ec91635_4426_1_839) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1528 P (ec91635_4426_1_700 P)

theorem ec91635_4426_1_1537 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_551 (ec91635_4426_1_1311 P)) (ec91635_4426_1_211 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_551 ec91635_4426_1_434) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1314 P ec91635_4426_1_434 (ec91635_4426_1_211 P) (ec91635_4426_1_1233 P) (ec91635_4426_1_1510 P)

theorem ec91635_4426_1_1538 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_551 (ec91635_4426_1_1311 P) ec91635_4426_1_434 (ec91635_4426_1_1233 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1315 P ec91635_4426_1_434 (ec91635_4426_1_211 P) (ec91635_4426_1_1233 P) (ec91635_4426_1_1510 P)

theorem ec91635_4426_1_1544 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.mul (Nat.succ (nat_lit 217251839)) ec91635_4426_1_1074) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1323 P ec91635_4426_1_1074 Bool.false (nat_lit 217251839) (ec91635_4426_1_1531 P)

theorem ec91635_4426_1_1558 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_551 (ec91635_4426_1_1311 P)) (ec91635_4426_1_89 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_551 ec91635_4426_1_415) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1314 P ec91635_4426_1_415 (ec91635_4426_1_89 P) (ec91635_4426_1_1229 P) (ec91635_4426_1_1538 P)

theorem ec91635_4426_1_1559 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_551 (ec91635_4426_1_1311 P) ec91635_4426_1_415 (ec91635_4426_1_1229 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1315 P ec91635_4426_1_415 (ec91635_4426_1_89 P) (ec91635_4426_1_1229 P) (ec91635_4426_1_1538 P)

theorem ec91635_4426_1_1567 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) ec91635_4426_1_1009 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_1077 ec91635_4426_1_1009) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1322 P ec91635_4426_1_1077 ec91635_4426_1_1009 Bool.false Bool.false (ec91635_4426_1_1544 P)

theorem ec91635_4426_1_1574 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_551 (ec91635_4426_1_1311 P) ec91635_4426_1_407 (ec91635_4426_1_1224 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1315 P ec91635_4426_1_407 (ec91635_4426_1_90 P) (ec91635_4426_1_1224 P) (ec91635_4426_1_1559 P)

theorem ec91635_4426_1_1576 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_551 (ec91635_4426_1_1311 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_4426_1_90 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_551 ec91635_4426_1_407) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1316 P ec91635_4426_1_407 (ec91635_4426_1_90 P) (ec91635_4426_1_1224 P) (ec91635_4426_1_1559 P)

theorem ec91635_4426_1_1593 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1313 P) (ec91635_4426_1_153 P) ec91635_4426_1_754 → @Eq.{1} Real (ec91635_4426_1_153 P) (ec91635_4426_1_90 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_770 ec91635_4426_1_754) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1319 P (ec91635_4426_1_90 P) (ec91635_4426_1_153 P) ec91635_4426_1_770 ec91635_4426_1_754 (ec91635_4426_1_1576 P)

theorem ec91635_4426_1_1602 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_551 (ec91635_4426_1_1311 P)) (ec91635_4426_1_153 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_551 ec91635_4426_1_395) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1314 P ec91635_4426_1_395 (ec91635_4426_1_153 P) (ec91635_4426_1_1219 P) (ec91635_4426_1_1574 P)

theorem ec91635_4426_1_1604 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_551 (ec91635_4426_1_1311 P) ec91635_4426_1_395 (ec91635_4426_1_1219 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1315 P ec91635_4426_1_395 (ec91635_4426_1_153 P) (ec91635_4426_1_1219 P) (ec91635_4426_1_1574 P)

theorem ec91635_4426_1_1620 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_551 (ec91635_4426_1_1311 P) ec91635_4426_1_374 (ec91635_4426_1_1197 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1315 P ec91635_4426_1_374 (ec91635_4426_1_836 P) (ec91635_4426_1_1197 P) (ec91635_4426_1_1604 P)

theorem ec91635_4426_1_1621 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_551 (ec91635_4426_1_1311 P)) (ec91635_4426_1_836 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_551 ec91635_4426_1_374) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1314 P ec91635_4426_1_374 (ec91635_4426_1_836 P) (ec91635_4426_1_1197 P) (ec91635_4426_1_1604 P)

theorem ec91635_4426_1_1622 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_551 (ec91635_4426_1_1311 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_4426_1_836 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_551 ec91635_4426_1_374) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1316 P ec91635_4426_1_374 (ec91635_4426_1_836 P) (ec91635_4426_1_1197 P) (ec91635_4426_1_1604 P)

theorem ec91635_4426_1_1645 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1313 P) ec91635_4426_1_148 ec91635_4426_1_603 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1313 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4426_1_836 P) ec91635_4426_1_148) (Nat.add ec91635_4426_1_745 ec91635_4426_1_603) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1327 P (ec91635_4426_1_836 P) ec91635_4426_1_148 ec91635_4426_1_745 ec91635_4426_1_603 (ec91635_4426_1_1621 P)

theorem ec91635_4426_1_1648 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1313 P) (ec91635_4426_1_121 P (ec91635_4426_1_750 P)) ec91635_4426_1_1014 → @Eq.{1} Real (ec91635_4426_1_836 P) (ec91635_4426_1_121 P (ec91635_4426_1_750 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_744 ec91635_4426_1_1014) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1318 P (ec91635_4426_1_836 P) (ec91635_4426_1_121 P (ec91635_4426_1_750 P)) ec91635_4426_1_744 ec91635_4426_1_1014 (ec91635_4426_1_1622 P)

theorem ec91635_4426_1_1650 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_551 (ec91635_4426_1_1311 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_4426_1_748 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_551 ec91635_4426_1_356) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1316 P ec91635_4426_1_356 (ec91635_4426_1_748 P) (ec91635_4426_1_1175 P) (ec91635_4426_1_1620 P)

theorem ec91635_4426_1_1651 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_551 (ec91635_4426_1_1311 P) ec91635_4426_1_356 (ec91635_4426_1_1175 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1315 P ec91635_4426_1_356 (ec91635_4426_1_748 P) (ec91635_4426_1_1175 P) (ec91635_4426_1_1620 P)

theorem ec91635_4426_1_1667 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1313 P) (ec91635_4426_1_836 P) ec91635_4426_1_745 → @LT.lt.{0} Real Real.instLT (ec91635_4426_1_748 P) (ec91635_4426_1_836 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_737 ec91635_4426_1_745) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1326 P (ec91635_4426_1_748 P) (ec91635_4426_1_836 P) ec91635_4426_1_737 ec91635_4426_1_745 (ec91635_4426_1_1650 P)

theorem ec91635_4426_1_1668 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_551 (ec91635_4426_1_1311 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_4426_1_105 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_551 ec91635_4426_1_334) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1316 P ec91635_4426_1_334 (ec91635_4426_1_105 P) (ec91635_4426_1_1161 P) (ec91635_4426_1_1651 P)

theorem ec91635_4426_1_1669 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_551 (ec91635_4426_1_1311 P)) (ec91635_4426_1_105 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_551 ec91635_4426_1_334) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1314 P ec91635_4426_1_334 (ec91635_4426_1_105 P) (ec91635_4426_1_1161 P) (ec91635_4426_1_1651 P)

theorem ec91635_4426_1_1670 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_551 (ec91635_4426_1_1311 P) ec91635_4426_1_334 (ec91635_4426_1_1161 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1315 P ec91635_4426_1_334 (ec91635_4426_1_105 P) (ec91635_4426_1_1161 P) (ec91635_4426_1_1651 P)

theorem ec91635_4426_1_1676 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1313 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4426_1_705 P) (ec91635_4426_1_54 P))) (Nat.add ec91635_4426_1_832 ec91635_4426_1_841) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1479 P (ec91635_4426_1_1435 P)

theorem ec91635_4426_1_1689 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1313 P) (ec91635_4426_1_170 P) ec91635_4426_1_887 → @Eq.{1} Real (ec91635_4426_1_170 P) (ec91635_4426_1_105 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_722 ec91635_4426_1_887) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1319 P (ec91635_4426_1_105 P) (ec91635_4426_1_170 P) ec91635_4426_1_722 ec91635_4426_1_887 (ec91635_4426_1_1668 P)

theorem ec91635_4426_1_1690 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1313 P) (ec91635_4426_1_750 P) ec91635_4426_1_855 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1313 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4426_1_105 P) (ec91635_4426_1_750 P)) (Nat.add ec91635_4426_1_721 ec91635_4426_1_855) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1327 P (ec91635_4426_1_105 P) (ec91635_4426_1_750 P) ec91635_4426_1_721 ec91635_4426_1_855 (ec91635_4426_1_1669 P)

theorem ec91635_4426_1_1691 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_551 (ec91635_4426_1_1311 P) ec91635_4426_1_305 (ec91635_4426_1_1091 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1315 P ec91635_4426_1_305 (ec91635_4426_1_842 P) (ec91635_4426_1_1091 P) (ec91635_4426_1_1670 P)

theorem ec91635_4426_1_1692 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_551 (ec91635_4426_1_1311 P)) (ec91635_4426_1_842 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_551 ec91635_4426_1_305) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1314 P ec91635_4426_1_305 (ec91635_4426_1_842 P) (ec91635_4426_1_1091 P) (ec91635_4426_1_1670 P)

theorem ec91635_4426_1_1693 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_551 (ec91635_4426_1_1311 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_4426_1_842 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_551 ec91635_4426_1_305) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1316 P ec91635_4426_1_305 (ec91635_4426_1_842 P) (ec91635_4426_1_1091 P) (ec91635_4426_1_1670 P)

theorem ec91635_4426_1_1704 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1313 P) (ec91635_4426_1_761 P) ec91635_4426_1_829 → @Eq.{1} Real (ec91635_4426_1_761 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4426_1_705 P) (ec91635_4426_1_54 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_1047 ec91635_4426_1_829) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1319 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4426_1_705 P) (ec91635_4426_1_54 P)) (ec91635_4426_1_761 P) ec91635_4426_1_1047 ec91635_4426_1_829 (ec91635_4426_1_1676 P)

theorem ec91635_4426_1_1721 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1313 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91635_4426_1_842 P))) (Nat.mul (nat_lit 65536) ec91635_4426_1_714) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1324 P (ec91635_4426_1_842 P) ec91635_4426_1_714 (nat_lit 65536) (ec91635_4426_1_1693 P)

theorem ec91635_4426_1_1722 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_551 (ec91635_4426_1_1311 P) ec91635_4426_1_274 (ec91635_4426_1_1054 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1315 P ec91635_4426_1_274 (ec91635_4426_1_29 P) (ec91635_4426_1_1054 P) (ec91635_4426_1_1691 P)

theorem ec91635_4426_1_1724 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_551 (ec91635_4426_1_1311 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_4426_1_29 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_551 ec91635_4426_1_274) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1316 P ec91635_4426_1_274 (ec91635_4426_1_29 P) (ec91635_4426_1_1054 P) (ec91635_4426_1_1691 P)

theorem ec91635_4426_1_1738 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1313 P) (ec91635_4426_1_105 P) ec91635_4426_1_721 → @LE.le.{0} Real Real.instLE (ec91635_4426_1_29 P) (ec91635_4426_1_105 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_687 ec91635_4426_1_721) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1321 P (ec91635_4426_1_29 P) (ec91635_4426_1_105 P) ec91635_4426_1_687 ec91635_4426_1_721 (ec91635_4426_1_1724 P)

theorem ec91635_4426_1_1739 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_551 (ec91635_4426_1_1311 P) ec91635_4426_1_234 (ec91635_4426_1_1027 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1315 P ec91635_4426_1_234 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) (ec91635_4426_1_1027 P) (ec91635_4426_1_1722 P)

theorem ec91635_4426_1_1740 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_551 (ec91635_4426_1_1311 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_551 ec91635_4426_1_234) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1316 P ec91635_4426_1_234 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) (ec91635_4426_1_1027 P) (ec91635_4426_1_1722 P)

theorem ec91635_4426_1_1741 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_551 (ec91635_4426_1_1311 P)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_551 ec91635_4426_1_234) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1314 P ec91635_4426_1_234 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) (ec91635_4426_1_1027 P) (ec91635_4426_1_1722 P)

theorem ec91635_4426_1_1742 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1313 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4426_1_836 P) ec91635_4426_1_148) ec91635_4426_1_946 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91635_4426_1_842 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4426_1_836 P) ec91635_4426_1_148) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_724 ec91635_4426_1_946) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1326 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91635_4426_1_842 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4426_1_836 P) ec91635_4426_1_148) ec91635_4426_1_724 ec91635_4426_1_946 (ec91635_4426_1_1721 P)

theorem ec91635_4426_1_1749 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1313 P) (ec91635_4426_1_89 P) ec91635_4426_1_792 → @Eq.{1} Real (ec91635_4426_1_89 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_680 ec91635_4426_1_792) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1319 P (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) (ec91635_4426_1_89 P) ec91635_4426_1_680 ec91635_4426_1_792 (ec91635_4426_1_1740 P)

theorem ec91635_4426_1_1751 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_551 (ec91635_4426_1_1311 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_4426_1_98 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_551 ec91635_4426_1_180) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1316 P ec91635_4426_1_180 (ec91635_4426_1_98 P) (ec91635_4426_1_990 P) (ec91635_4426_1_1739 P)

theorem ec91635_4426_1_1752 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_551 (ec91635_4426_1_1311 P) ec91635_4426_1_180 (ec91635_4426_1_990 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1315 P ec91635_4426_1_180 (ec91635_4426_1_98 P) (ec91635_4426_1_990 P) (ec91635_4426_1_1739 P)

theorem ec91635_4426_1_1759 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1313 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) ec91635_4426_1_679 → @LE.le.{0} Real Real.instLE (ec91635_4426_1_98 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_657 ec91635_4426_1_679) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1321 P (ec91635_4426_1_98 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) ec91635_4426_1_657 ec91635_4426_1_679 (ec91635_4426_1_1751 P)

theorem ec91635_4426_1_1762 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_551 (ec91635_4426_1_1311 P) ec91635_4426_1_140 (ec91635_4426_1_931 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1315 P ec91635_4426_1_140 (ec91635_4426_1_364 P) (ec91635_4426_1_931 P) (ec91635_4426_1_1752 P)

theorem ec91635_4426_1_1765 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec91635_4426_1_170 P) (ec91635_4426_1_105 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_722 ec91635_4426_1_887) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1689 P (ec91635_4426_1_1314 P ec91635_4426_1_531 (ec91635_4426_1_170 P) (ec91635_4426_1_1306 P) (ec91635_4426_1_1357 P))

theorem ec91635_4426_1_1766 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_722 ec91635_4426_1_887) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1765 P (ec91635_4426_1_142 P)

theorem ec91635_4426_1_1773 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_551 (ec91635_4426_1_1311 P) ec91635_4426_1_68 (ec91635_4426_1_554 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1315 P ec91635_4426_1_68 (ec91635_4426_1_685 P) (ec91635_4426_1_554 P) (ec91635_4426_1_1762 P)

theorem ec91635_4426_1_1777 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.mul (Nat.succ (nat_lit 14182485327871)) ec91635_4426_1_1025) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1323 P ec91635_4426_1_1025 Bool.false (nat_lit 14182485327871) (ec91635_4426_1_1766 P)

theorem ec91635_4426_1_1782 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_551 (ec91635_4426_1_1311 P)) ec91635_4426_1_97 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_551 ec91635_4426_1_30) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1314 P ec91635_4426_1_30 ec91635_4426_1_97 (ec91635_4426_1_502 P) (ec91635_4426_1_1773 P)

theorem ec91635_4426_1_1784 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_551 (ec91635_4426_1_1311 P) ec91635_4426_1_30 (ec91635_4426_1_502 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1315 P ec91635_4426_1_30 ec91635_4426_1_97 (ec91635_4426_1_502 P) (ec91635_4426_1_1773 P)

theorem ec91635_4426_1_1792 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) ec91635_4426_1_1178 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_1038 ec91635_4426_1_1178) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1322 P ec91635_4426_1_1038 ec91635_4426_1_1178 Bool.false Bool.false (ec91635_4426_1_1777 P)

theorem ec91635_4426_1_1795 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_551 (ec91635_4426_1_1311 P)) (ec91635_4426_1_471 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_551 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1314 P (nat_lit 1) (ec91635_4426_1_471 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 75407026172770413035079308209041454827065068762164)) (ec91635_4426_1_1784 P)

theorem ec91635_4426_1_1797 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1313 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec91635_4426_1_97) (Nat.mul (nat_lit 1048576) ec91635_4426_1_586) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1320 P ec91635_4426_1_97 ec91635_4426_1_586 (nat_lit 1048576) (ec91635_4426_1_1782 P)

theorem ec91635_4426_1_1805 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec91635_4426_1_211 P) (ec91635_4426_1_119 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_815 ec91635_4426_1_807) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1530 P (ec91635_4426_1_1537 P)

theorem ec91635_4426_1_1807 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_815 ec91635_4426_1_807) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1805 P (ec91635_4426_1_156 P).2

theorem ec91635_4426_1_1808 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91635_4426_1_97 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add (nat_lit 0) ec91635_4426_1_586) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1326 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91635_4426_1_97 (nat_lit 0) ec91635_4426_1_586 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec91635_4426_1_1313 P)) (ec91635_4426_1_1782 P)

theorem ec91635_4426_1_1809 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add (nat_lit 0) ec91635_4426_1_586) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1808 P OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

theorem ec91635_4426_1_1811 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1313 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 388) (ec91635_4426_1_471 P)) (Nat.mul (nat_lit 388) ec91635_4426_1_563) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1320 P (ec91635_4426_1_471 P) ec91635_4426_1_563 (nat_lit 388) (ec91635_4426_1_1795 P)

theorem ec91635_4426_1_1823 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.mul (Nat.succ (nat_lit 217251839)) ec91635_4426_1_1023) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1323 P ec91635_4426_1_1023 Bool.false (nat_lit 217251839) (ec91635_4426_1_1807 P)

theorem ec91635_4426_1_1825 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.mul (Nat.succ (nat_lit 18851756543192603257676013920762595469829891686399)) ec91635_4426_1_598) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1323 P ec91635_4426_1_598 Bool.true (nat_lit 18851756543192603257676013920762595469829891686399) (ec91635_4426_1_1809 P)

theorem ec91635_4426_1_1826 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1313 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_4426_1_481 P))) ec91635_4426_1_587 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1325 P (ec91635_4426_1_481 P) ec91635_4426_1_587 (ec91635_4426_1_1811 P)

theorem ec91635_4426_1_1830 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1313 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4426_1_105 P) (ec91635_4426_1_750 P)) (Nat.add ec91635_4426_1_721 ec91635_4426_1_855) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1690 P (ec91635_4426_1_1411 P)

theorem ec91635_4426_1_1834 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) ec91635_4426_1_942 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_641 ec91635_4426_1_942) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1322 P ec91635_4426_1_641 ec91635_4426_1_942 Bool.true Bool.false (ec91635_4426_1_1825 P)

theorem ec91635_4426_1_1835 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1313 P) (ec91635_4426_1_686 P) ec91635_4426_1_896 → @Eq.{1} Real (ec91635_4426_1_686 P) (ec91635_4426_1_486 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_587 ec91635_4426_1_896) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1319 P (ec91635_4426_1_486 P) (ec91635_4426_1_686 P) ec91635_4426_1_587 ec91635_4426_1_896 (ec91635_4426_1_1826 P)

theorem ec91635_4426_1_1836 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) ec91635_4426_1_1198 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_1029 ec91635_4426_1_1198) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1322 P ec91635_4426_1_1029 ec91635_4426_1_1198 Bool.false Bool.false (ec91635_4426_1_1823 P)

theorem ec91635_4426_1_1858 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec91635_4426_1_686 P) (ec91635_4426_1_486 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_587 ec91635_4426_1_896) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1835 P (ec91635_4426_1_1314 P ec91635_4426_1_543 (ec91635_4426_1_686 P) (ec91635_4426_1_1310 P) (ec91635_4426_1_1317 P))

theorem ec91635_4426_1_1859 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_587 ec91635_4426_1_896) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1858 P (ec91635_4426_1_1073 P)

theorem ec91635_4426_1_1865 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.mul (Nat.succ (nat_lit 217251839)) ec91635_4426_1_998) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1323 P ec91635_4426_1_998 Bool.false (nat_lit 217251839) (ec91635_4426_1_1859 P)

theorem ec91635_4426_1_1869 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec91635_4426_1_761 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4426_1_705 P) (ec91635_4426_1_54 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_1047 ec91635_4426_1_829) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1704 P (ec91635_4426_1_1487 P)

theorem ec91635_4426_1_1870 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_1047 ec91635_4426_1_829) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1869 P ((ec91635_4426_1_728 P).2.2.2.2.2.2.2.2.2.2.1 (ec91635_4426_1_1007 P))

theorem ec91635_4426_1_1874 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec91635_4426_1_761 P) (ec91635_4426_1_842 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_828 ec91635_4426_1_708) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1505 P (ec91635_4426_1_1692 P)

theorem ec91635_4426_1_1880 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.mul (Nat.succ (nat_lit 217251839)) ec91635_4426_1_1143) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1323 P ec91635_4426_1_1143 Bool.false (nat_lit 217251839) (ec91635_4426_1_1870 P)

theorem ec91635_4426_1_1881 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec91635_4426_1_153 P) (ec91635_4426_1_90 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_770 ec91635_4426_1_754) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1593 P (ec91635_4426_1_1602 P)

theorem ec91635_4426_1_1882 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_770 ec91635_4426_1_754) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1881 P (ec91635_4426_1_113 P)

theorem ec91635_4426_1_1889 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.mul (Nat.succ (nat_lit 60913310644916426113023)) ec91635_4426_1_995) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1323 P ec91635_4426_1_995 Bool.false (nat_lit 60913310644916426113023) (ec91635_4426_1_1882 P)

theorem ec91635_4426_1_1890 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) ec91635_4426_1_1180 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_1144 ec91635_4426_1_1180) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1322 P ec91635_4426_1_1144 ec91635_4426_1_1180 Bool.false Bool.true (ec91635_4426_1_1880 P)

theorem ec91635_4426_1_1896 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) ec91635_4426_1_978 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_1002 ec91635_4426_1_978) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1322 P ec91635_4426_1_1002 ec91635_4426_1_978 Bool.false Bool.false (ec91635_4426_1_1889 P)

theorem ec91635_4426_1_1908 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec91635_4426_1_748 P) (ec91635_4426_1_836 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_737 ec91635_4426_1_745) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1667 P (ec91635_4426_1_1621 P)

theorem ec91635_4426_1_1909 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec91635_4426_1_89 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_680 ec91635_4426_1_792) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1749 P (ec91635_4426_1_1558 P)

theorem ec91635_4426_1_1910 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_680 ec91635_4426_1_792) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1909 P (ec91635_4426_1_49 P)

theorem ec91635_4426_1_1914 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.mul (Nat.succ (nat_lit 929463358229315583)) ec91635_4426_1_967) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1323 P ec91635_4426_1_967 Bool.false (nat_lit 929463358229315583) (ec91635_4426_1_1910 P)

theorem ec91635_4426_1_1932 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec91635_4426_1_29 P) (ec91635_4426_1_105 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_687 ec91635_4426_1_721) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1738 P (ec91635_4426_1_1669 P)

theorem ec91635_4426_1_1933 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_687 ec91635_4426_1_721) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1932 P (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.n_lo P)

theorem ec91635_4426_1_1934 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.mul (Nat.succ (nat_lit 14182485324543)) ec91635_4426_1_952) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1323 P ec91635_4426_1_952 Bool.false (nat_lit 14182485324543) (ec91635_4426_1_1933 P)

theorem ec91635_4426_1_1939 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) ec91635_4426_1_1075 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_957 ec91635_4426_1_1075) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1322 P ec91635_4426_1_957 ec91635_4426_1_1075 Bool.false Bool.true (ec91635_4426_1_1934 P)

theorem ec91635_4426_1_1945 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1313 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4426_1_836 P) ec91635_4426_1_148) (Nat.add ec91635_4426_1_745 ec91635_4426_1_603) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1645 P (ec91635_4426_1_1797 P)

theorem ec91635_4426_1_1948 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec91635_4426_1_98 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_657 ec91635_4426_1_679) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1759 P (ec91635_4426_1_1741 P)

theorem ec91635_4426_1_1949 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_657 ec91635_4426_1_679) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1948 P (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K_lo P)

theorem ec91635_4426_1_1955 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec91635_4426_1_836 P) (ec91635_4426_1_121 P (ec91635_4426_1_750 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_744 ec91635_4426_1_1014) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1648 P (ec91635_4426_1_1830 P)

theorem ec91635_4426_1_1956 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_1077 ec91635_4426_1_1009) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1567 P (ec91635_4426_1_1865 P)

theorem ec91635_4426_1_1957 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_744 ec91635_4426_1_1014) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1955 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec91635_4426_1_105 P) (ec91635_4426_1_750 P))

theorem ec91635_4426_1_1958 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.mul (Nat.succ (nat_lit 929463358229315583)) ec91635_4426_1_937) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1323 P ec91635_4426_1_937 Bool.false (nat_lit 929463358229315583) (ec91635_4426_1_1949 P)

theorem ec91635_4426_1_1962 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.mul (Nat.succ (nat_lit 3327)) ec91635_4426_1_1118) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1323 P ec91635_4426_1_1118 Bool.false (nat_lit 3327) (ec91635_4426_1_1957 P)

theorem ec91635_4426_1_1967 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) ec91635_4426_1_1080 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_1133 ec91635_4426_1_1080) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1322 P ec91635_4426_1_1133 ec91635_4426_1_1080 Bool.false Bool.false (ec91635_4426_1_1962 P)

theorem ec91635_4426_1_2014 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_1133 ec91635_4426_1_1080) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1967 P (ec91635_4426_1_1523 P)

theorem ec91635_4426_1_2024 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91635_4426_1_842 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4426_1_836 P) ec91635_4426_1_148) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_724 ec91635_4426_1_946) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1742 P (ec91635_4426_1_1945 P)

theorem ec91635_4426_1_2034 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_1038 ec91635_4426_1_1178) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1792 P (ec91635_4426_1_1956 P)

theorem ec91635_4426_1_2035 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_1002 ec91635_4426_1_978) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1896 P (ec91635_4426_1_1914 P)

theorem ec91635_4426_1_2036 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_641 ec91635_4426_1_942) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1834 P (ec91635_4426_1_1958 P)

theorem ec91635_4426_1_2044 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_1029 ec91635_4426_1_1198) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1836 P (ec91635_4426_1_2014 P)

theorem ec91635_4426_1_2047 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) ec91635_4426_1_1215 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_1228 ec91635_4426_1_1215) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1322 P ec91635_4426_1_1228 ec91635_4426_1_1215 Bool.false Bool.false (ec91635_4426_1_2044 P)

theorem ec91635_4426_1_2059 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_957 ec91635_4426_1_1075) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1939 P (ec91635_4426_1_2036 P)

theorem ec91635_4426_1_2062 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) ec91635_4426_1_1200 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_1173 ec91635_4426_1_1200) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1322 P ec91635_4426_1_1173 ec91635_4426_1_1200 Bool.true Bool.true (ec91635_4426_1_2059 P)

theorem ec91635_4426_1_2074 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_1228 ec91635_4426_1_1215) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_2047 P (ec91635_4426_1_2034 P)

section

variable {W : PacketSys (G P.s ℤ)} {z : Fin P.σ.N → Fin P.σ.n → ℤ} (net : Network P T W z)

def R (i : Fin P.σ.N) (j : Fin P.σ.n) : Matrix net.D net.D ℤ := net.leg i j * net.via

@[reducible] noncomputable def ec91635_5525_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1344413376294228) (nat_lit 1)

@[reducible] noncomputable def ec91635_5525_1_3 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)

@[reducible] noncomputable def ec91635_5525_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

@[reducible] noncomputable def ec91635_5525_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)

@[reducible] noncomputable def ec91635_5525_1_9 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)

@[reducible] noncomputable def ec91635_5525_1_11 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)

@[reducible] noncomputable def ec91635_5525_1_15 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Nat → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) ↦ OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.height P T i

@[reducible] noncomputable def ec91635_5525_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec91635_5525_1_4

@[reducible] noncomputable def ec91635_5525_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec91635_5525_1_7

@[reducible] noncomputable def ec91635_5525_1_28 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_5525_1_11 P)

@[reducible] noncomputable def ec91635_5525_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1344413376294228) ec91635_5525_1_1

@[reducible] noncomputable def ec91635_5525_1_34 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_5525_1_0 (ec91635_5525_1_11 P)

@[reducible] noncomputable def ec91635_5525_1_35 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_5525_1_6 (ec91635_5525_1_3 P)

@[reducible] noncomputable def ec91635_5525_1_42 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) → Decidable (@Eq.{1} (Fin (ec91635_5525_1_9 P)) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) ↦ instDecidableEqFin (ec91635_5525_1_9 P) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)

@[reducible] noncomputable def ec91635_5525_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1344413376294228) ec91635_5525_1_29

@[reducible] noncomputable def ec91635_5525_1_45 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec91635_5525_1_35 P)

@[reducible] noncomputable def ec91635_5525_1_49 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_5525_1_35 P)

@[reducible] noncomputable def ec91635_5525_1_50 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_5525_1_34 P)

@[reducible] noncomputable def ec91635_5525_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1344413376294228) ec91635_5525_1_44

@[reducible] noncomputable def ec91635_5525_1_58 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_5525_1_0 (ec91635_5525_1_35 P)

@[reducible] noncomputable def ec91635_5525_1_60 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_5525_1_41 (OAI.NumberTheory.ABC.Scale.zeta (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))

@[reducible] noncomputable def ec91635_5525_1_62 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1344413376294228) ec91635_5525_1_54

@[reducible] noncomputable def ec91635_5525_1_63 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec91635_5525_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

@[reducible] noncomputable def ec91635_5525_1_65 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_5525_1_58 P)

@[reducible] noncomputable def ec91635_5525_1_67 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1344413376294228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1344413376294228) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1344413376294228) (nat_lit 1) ec91635_5525_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1344413376294228))

@[reducible] noncomputable def ec91635_5525_1_71 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_41 (ec91635_5525_1_19 T) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

@[reducible] noncomputable def ec91635_5525_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1344413376294228) ec91635_5525_1_62

@[reducible] noncomputable def ec91635_5525_1_76 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_5525_1_71 P T)

@[reducible] noncomputable def ec91635_5525_1_77 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1344413376294228) ec91635_5525_1_72

@[reducible] noncomputable def ec91635_5525_1_78 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_5525_1_41 (ec91635_5525_1_58 P)

@[reducible] noncomputable def ec91635_5525_1_80 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1344413376294228) ec91635_5525_1_77

@[reducible] noncomputable def ec91635_5525_1_82 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_5525_1_56 ec91635_5525_1_38 (ec91635_5525_1_11 P)

@[reducible] noncomputable def ec91635_5525_1_84 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1344413376294228) ec91635_5525_1_80

@[reducible] noncomputable def ec91635_5525_1_87 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_5525_1_41 ec91635_5525_1_38 (ec91635_5525_1_34 P)

@[reducible] noncomputable def ec91635_5525_1_90 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_5525_1_70 (ec91635_5525_1_11 P) ec91635_5525_1_24

@[reducible] noncomputable def ec91635_5525_1_91 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1344413376294228) ec91635_5525_1_84

@[reducible] noncomputable def ec91635_5525_1_93 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_5525_1_87 P)

@[reducible] noncomputable def ec91635_5525_1_96 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_5525_1_90 P)

@[reducible] noncomputable def ec91635_5525_1_97 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_5525_1_78 P ec91635_5525_1_38

@[reducible] noncomputable def ec91635_5525_1_98 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1344413376294228) ec91635_5525_1_91

@[reducible] noncomputable def ec91635_5525_1_99 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1344413376294228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1344413376294228) ec91635_5525_1_1) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1344413376294228) ec91635_5525_1_1 ec91635_5525_1_47 ec91635_5525_1_67

@[reducible] noncomputable def ec91635_5525_1_100 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1344413376294228) ec91635_5525_1_98

@[reducible] noncomputable def ec91635_5525_1_101 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1344413376294228) ec91635_5525_1_100

@[reducible] noncomputable def ec91635_5525_1_105 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1344413376294228) ec91635_5525_1_101

@[reducible] noncomputable def ec91635_5525_1_107 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1344413376294228) ec91635_5525_1_105

@[reducible] noncomputable def ec91635_5525_1_108 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1344413376294228) ec91635_5525_1_107

@[reducible] noncomputable def ec91635_5525_1_109 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_5525_1_41 (ec91635_5525_1_35 P) (ec91635_5525_1_90 P)

@[reducible] noncomputable def ec91635_5525_1_110 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1344413376294228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1344413376294228) ec91635_5525_1_29) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1344413376294228) ec91635_5525_1_29 ec91635_5525_1_21 ec91635_5525_1_99

@[reducible] noncomputable def ec91635_5525_1_111 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_5525_1_109 P)

@[reducible] noncomputable def ec91635_5525_1_112 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1344413376294228) ec91635_5525_1_108

@[reducible] noncomputable def ec91635_5525_1_113 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 160) (ec91635_5525_1_109 P)

@[reducible] noncomputable def ec91635_5525_1_115 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1344413376294228) ec91635_5525_1_112

@[reducible] noncomputable def ec91635_5525_1_117 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1344413376294228) ec91635_5525_1_115

@[reducible] noncomputable def ec91635_5525_1_118 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1344413376294228) ec91635_5525_1_117

@[reducible] noncomputable def ec91635_5525_1_119 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_41 (Real.exp (ec91635_5525_1_81 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (ec91635_5525_1_71 P T)

@[reducible] noncomputable def ec91635_5525_1_120 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1344413376294228) ec91635_5525_1_118

@[reducible] noncomputable def ec91635_5525_1_121 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1344413376294228) ec91635_5525_1_120

@[reducible] noncomputable def ec91635_5525_1_123 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1344413376294228) ec91635_5525_1_121

@[reducible] noncomputable def ec91635_5525_1_124 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1344413376294228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1344413376294228) ec91635_5525_1_44) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1344413376294228) ec91635_5525_1_44 ec91635_5525_1_17 ec91635_5525_1_110

@[reducible] noncomputable def ec91635_5525_1_125 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1344413376294228) ec91635_5525_1_123

@[reducible] noncomputable def ec91635_5525_1_126 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_5525_1_81 (ec91635_5525_1_109 P)

@[reducible] noncomputable def ec91635_5525_1_127 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1344413376294228) ec91635_5525_1_125

@[reducible] noncomputable def ec91635_5525_1_129 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec91635_5525_1_4) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec91635_5525_1_4 ec91635_5525_1_114 ec91635_5525_1_63

@[reducible] noncomputable def ec91635_5525_1_130 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec91635_5525_1_126 P)

@[reducible] noncomputable def ec91635_5525_1_131 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1344413376294228) ec91635_5525_1_127

@[reducible] noncomputable def ec91635_5525_1_132 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_5525_1_130 P)

@[reducible] noncomputable def ec91635_5525_1_133 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1344413376294228) ec91635_5525_1_131

@[reducible] noncomputable def ec91635_5525_1_134 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1344413376294228) ec91635_5525_1_133

@[reducible] noncomputable def ec91635_5525_1_135 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Nat → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) ↦ ec91635_5525_1_56 (ec91635_5525_1_56 (ec91635_5525_1_60 P (ec91635_5525_1_15 P T i)) ec91635_5525_1_88) (ec91635_5525_1_35 P)

@[reducible] noncomputable def ec91635_5525_1_136 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Nat → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) ↦ Real.exp (ec91635_5525_1_135 P T i)

@[reducible] noncomputable def ec91635_5525_1_137 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1344413376294228) ec91635_5525_1_134

@[reducible] noncomputable def ec91635_5525_1_141 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec91635_5525_1_26 ec91635_5525_1_129

@[reducible] noncomputable def ec91635_5525_1_146 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_5525_1_104 (ec91635_5525_1_109 P)

@[reducible] noncomputable def ec91635_5525_1_151 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec91635_5525_1_146 P)

@[reducible] noncomputable def ec91635_5525_1_156 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_5525_1_151 P)

@[reducible] noncomputable def ec91635_5525_1_160 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_56 (ec91635_5525_1_41 (Real.exp (ec91635_5525_1_104 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (ec91635_5525_1_71 P T)) (ec91635_5525_1_35 P)

@[reducible] noncomputable def ec91635_5525_1_164 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ Real.exp (ec91635_5525_1_160 P T)

@[reducible] noncomputable def ec91635_5525_1_174 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → Nat → Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) (i : Fin (OAI.NumberTheory.ABC.Scale.N (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) ↦ @ite.{1} Real (@Eq.{1} (Fin (ec91635_5525_1_9 P)) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) (ec91635_5525_1_42 P i) (ec91635_5525_1_71 P T) (ec91635_5525_1_119 P T)

@[reducible] noncomputable def ec91635_5525_1_175 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_41 (ec91635_5525_1_130 P) (ec91635_5525_1_71 P T)

@[reducible] noncomputable def ec91635_5525_1_178 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_5525_1_175 P T)

@[reducible] noncomputable def ec91635_5525_1_187 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1344413376294228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1344413376294228) ec91635_5525_1_54) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1344413376294228) ec91635_5525_1_54 ec91635_5525_1_92 ec91635_5525_1_124

@[reducible] noncomputable def ec91635_5525_1_192 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_41 (ec91635_5525_1_151 P) (ec91635_5525_1_71 P T)

@[reducible] noncomputable def ec91635_5525_1_194 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_5525_1_192 P T)

@[reducible] noncomputable def ec91635_5525_1_210 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_41 (ec91635_5525_1_82 P) (ec91635_5525_1_175 P T)

@[reducible] noncomputable def ec91635_5525_1_212 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_56 (ec91635_5525_1_192 P T) (ec91635_5525_1_35 P)

@[reducible] noncomputable def ec91635_5525_1_215 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_41 (ec91635_5525_1_192 P T) (ec91635_5525_1_58 P)

@[reducible] noncomputable def ec91635_5525_1_216 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_5525_1_210 P T)

@[reducible] noncomputable def ec91635_5525_1_219 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_5525_1_215 P T)

@[reducible] noncomputable def ec91635_5525_1_235 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_78 P (ec91635_5525_1_210 P T)

@[reducible] noncomputable def ec91635_5525_1_243 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) (ec91635_5525_1_235 P T) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))

@[reducible] noncomputable def ec91635_5525_1_244 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_56 (ec91635_5525_1_210 P T) ec91635_5525_1_88

@[reducible] noncomputable def ec91635_5525_1_245 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_41 (ec91635_5525_1_210 P T) ec91635_5525_1_95

@[reducible] noncomputable def ec91635_5525_1_247 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_5525_1_245 P T)

@[reducible] noncomputable def ec91635_5525_1_253 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_41 (ec91635_5525_1_245 P T) ec91635_5525_1_38

@[reducible] noncomputable def ec91635_5525_1_254 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_56 (ec91635_5525_1_244 P T) (ec91635_5525_1_35 P)

@[reducible] noncomputable def ec91635_5525_1_255 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_41 (ec91635_5525_1_244 P T) (ec91635_5525_1_58 P)

@[reducible] noncomputable def ec91635_5525_1_257 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_5525_1_255 P T)

@[reducible] noncomputable def ec91635_5525_1_258 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec91635_5525_1_255 P T)

@[reducible] noncomputable def ec91635_5525_1_267 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_78 P (ec91635_5525_1_253 P T)

@[reducible] noncomputable def ec91635_5525_1_282 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1344413376294228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1344413376294228) ec91635_5525_1_62) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1344413376294228) ec91635_5525_1_62 (ec91635_5525_1_219 P T) ec91635_5525_1_187

@[reducible] noncomputable def ec91635_5525_1_309 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec91635_5525_1_7) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec91635_5525_1_7 (ec91635_5525_1_255 P T) (ec91635_5525_1_243 P T)

@[reducible] noncomputable def ec91635_5525_1_312 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec91635_5525_1_27 (ec91635_5525_1_309 P T)

@[reducible] noncomputable def ec91635_5525_1_321 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1344413376294228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1344413376294228) ec91635_5525_1_72) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1344413376294228) ec91635_5525_1_72 (ec91635_5525_1_194 P T) (ec91635_5525_1_282 P T)

@[reducible] noncomputable def ec91635_5525_1_326 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1344413376294228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1344413376294228) ec91635_5525_1_77) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1344413376294228) ec91635_5525_1_77 (ec91635_5525_1_65 P) (ec91635_5525_1_321 P T)

@[reducible] noncomputable def ec91635_5525_1_336 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1344413376294228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1344413376294228) ec91635_5525_1_80) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1344413376294228) ec91635_5525_1_80 (ec91635_5525_1_257 P T) (ec91635_5525_1_326 P T)

@[reducible] noncomputable def ec91635_5525_1_340 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1344413376294228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1344413376294228) ec91635_5525_1_84) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1344413376294228) ec91635_5525_1_84 (ec91635_5525_1_247 P T) (ec91635_5525_1_336 P T)

@[reducible] noncomputable def ec91635_5525_1_343 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1344413376294228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1344413376294228) ec91635_5525_1_91) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1344413376294228) ec91635_5525_1_91 (ec91635_5525_1_156 P) (ec91635_5525_1_340 P T)

@[reducible] noncomputable def ec91635_5525_1_344 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1344413376294228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1344413376294228) ec91635_5525_1_98) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1344413376294228) ec91635_5525_1_98 (ec91635_5525_1_76 P T) (ec91635_5525_1_343 P T)

@[reducible] noncomputable def ec91635_5525_1_345 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1344413376294228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1344413376294228) ec91635_5525_1_100) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1344413376294228) ec91635_5525_1_100 (ec91635_5525_1_49 P) (ec91635_5525_1_344 P T)

@[reducible] noncomputable def ec91635_5525_1_350 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1344413376294228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1344413376294228) ec91635_5525_1_101) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1344413376294228) ec91635_5525_1_101 (ec91635_5525_1_216 P T) (ec91635_5525_1_345 P T)

@[reducible] noncomputable def ec91635_5525_1_351 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1344413376294228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1344413376294228) ec91635_5525_1_105) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1344413376294228) ec91635_5525_1_105 ec91635_5525_1_14 (ec91635_5525_1_350 P T)

@[reducible] noncomputable def ec91635_5525_1_353 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1344413376294228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1344413376294228) ec91635_5525_1_107) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1344413376294228) ec91635_5525_1_107 (ec91635_5525_1_146 P) (ec91635_5525_1_351 P T)

@[reducible] noncomputable def ec91635_5525_1_355 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1344413376294228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1344413376294228) ec91635_5525_1_108) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1344413376294228) ec91635_5525_1_108 (ec91635_5525_1_93 P) (ec91635_5525_1_353 P T)

@[reducible] noncomputable def ec91635_5525_1_356 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1344413376294228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1344413376294228) ec91635_5525_1_112) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1344413376294228) ec91635_5525_1_112 (ec91635_5525_1_178 P T) (ec91635_5525_1_355 P T)

@[reducible] noncomputable def ec91635_5525_1_357 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1344413376294228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1344413376294228) ec91635_5525_1_115) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1344413376294228) ec91635_5525_1_115 ec91635_5525_1_20 (ec91635_5525_1_356 P T)

@[reducible] noncomputable def ec91635_5525_1_358 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1344413376294228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1344413376294228) ec91635_5525_1_117) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1344413376294228) ec91635_5525_1_117 (ec91635_5525_1_109 P) (ec91635_5525_1_357 P T)

@[reducible] noncomputable def ec91635_5525_1_359 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1344413376294228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1344413376294228) ec91635_5525_1_118) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1344413376294228) ec91635_5525_1_118 (ec91635_5525_1_132 P) (ec91635_5525_1_358 P T)

@[reducible] noncomputable def ec91635_5525_1_362 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1344413376294228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1344413376294228) ec91635_5525_1_120) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1344413376294228) ec91635_5525_1_120 (ec91635_5525_1_50 P) (ec91635_5525_1_359 P T)

@[reducible] noncomputable def ec91635_5525_1_363 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1344413376294228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1344413376294228) ec91635_5525_1_121) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1344413376294228) ec91635_5525_1_121 ec91635_5525_1_18 (ec91635_5525_1_362 P T)

@[reducible] noncomputable def ec91635_5525_1_365 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1344413376294228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1344413376294228) ec91635_5525_1_123) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1344413376294228) ec91635_5525_1_123 (ec91635_5525_1_111 P) (ec91635_5525_1_363 P T)

@[reducible] noncomputable def ec91635_5525_1_367 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1344413376294228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1344413376294228) ec91635_5525_1_125) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1344413376294228) ec91635_5525_1_125 (ec91635_5525_1_96 P) (ec91635_5525_1_365 P T)

@[reducible] noncomputable def ec91635_5525_1_368 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1344413376294228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1344413376294228) ec91635_5525_1_127) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1344413376294228) ec91635_5525_1_127 (ec91635_5525_1_28 P) (ec91635_5525_1_367 P T)

@[reducible] noncomputable def ec91635_5525_1_370 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1344413376294228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1344413376294228) ec91635_5525_1_131) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1344413376294228) ec91635_5525_1_131 (ec91635_5525_1_126 P) (ec91635_5525_1_368 P T)

@[reducible] noncomputable def ec91635_5525_1_371 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1344413376294228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1344413376294228) ec91635_5525_1_133) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1344413376294228) ec91635_5525_1_133 ec91635_5525_1_116 (ec91635_5525_1_370 P T)

@[reducible] noncomputable def ec91635_5525_1_372 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1344413376294228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1344413376294228) ec91635_5525_1_134) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1344413376294228) ec91635_5525_1_134 ec91635_5525_1_22 (ec91635_5525_1_371 P T)

@[reducible] noncomputable def ec91635_5525_1_377 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T)

@[reducible] noncomputable def ec91635_5525_1_637 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_267 P T

@[reducible] noncomputable def ec91635_5525_1_641 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_210 P T

@[reducible] noncomputable def ec91635_5525_1_642 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_312 P T

@[reducible] noncomputable def ec91635_5525_1_643 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_215 P T

@[reducible] noncomputable def ec91635_5525_1_644 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_255 P T

@[reducible] noncomputable def ec91635_5525_1_645 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_71 P T

@[reducible] noncomputable def ec91635_5525_1_646 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_253 P T

@[reducible] noncomputable def ec91635_5525_1_650 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_175 P T

@[reducible] noncomputable def ec91635_5525_1_652 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_245 P T

@[reducible] noncomputable def ec91635_5525_1_653 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_243 P T

@[reducible] noncomputable def ec91635_5525_1_655 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_258 P T

@[reducible] noncomputable def ec91635_5525_1_656 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_235 P T

open OAI.NumberTheory.Transcendence.MatrixApprox (LowRank)
open scoped Kronecker

end

end OAI.NumberTheory.EffectiveVojta.Obstruction
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeScales
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Parameter choices

From glued data at height `H` with digit width `H/K`, we set up the scale of the
obstruction at a slightly larger height `height = 4 C H`.

We interpose `R = exp exp K` (controls dimension and log norms), and use a very large
power of two `Q` and channel count `n = Q²`. The resulting hierarchy is roughly

`C ≪ K ≪ R ≪ n ≤ size ≪ H`.

In particular there is room for all the simulation primes, with log sizes on a very
small but controlled scale relative to `height`.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open Real (exp)

variable (g : JetAgreement)

theorem ec26791_2342_1_2 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)

@[reducible] noncomputable def ec26791_2342_1_20 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2342_1_19

@[reducible] noncomputable def ec26791_2342_1_21 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2342_1_19

@[reducible] noncomputable def ec26791_2342_1_23 :
    Nat :=
  ec26791_2342_1_21 (nat_lit 1)

@[reducible] noncomputable def ec26791_2342_1_24 :
    Nat :=
  ec26791_2342_1_20 (nat_lit 1)

@[reducible] noncomputable def ec26791_2342_1_25 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec26791_2342_1_24

@[reducible] noncomputable def ec26791_2342_1_27 :
    Nat :=
  ec26791_2342_1_21 ec26791_2342_1_0

@[reducible] noncomputable def ec26791_2342_1_28 :
    Nat :=
  ec26791_2342_1_20 ec26791_2342_1_0

@[reducible] noncomputable def ec26791_2342_1_29 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec26791_2342_1_23

@[reducible] noncomputable def ec26791_2342_1_30 :
    Nat :=
  Nat.add (nat_lit 0) ec26791_2342_1_24

@[reducible] noncomputable def ec26791_2342_1_31 :
    Nat :=
  ec26791_2342_1_20 ec26791_2342_1_6

@[reducible] noncomputable def ec26791_2342_1_33 :
    Nat :=
  ec26791_2342_1_21 ec26791_2342_1_6

@[reducible] noncomputable def ec26791_2342_1_34 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4294966633768052326399)) ec26791_2342_1_30

@[reducible] noncomputable def ec26791_2342_1_35 :
    Nat :=
  ec26791_2342_1_20 ec26791_2342_1_11

@[reducible] noncomputable def ec26791_2342_1_36 :
    Nat :=
  ec26791_2342_1_21 ec26791_2342_1_11

@[reducible] noncomputable def ec26791_2342_1_37 :
    Nat :=
  ec26791_2342_1_21 ec26791_2342_1_13

@[reducible] noncomputable def ec26791_2342_1_38 :
    Nat :=
  ec26791_2342_1_20 ec26791_2342_1_13

@[reducible] noncomputable def ec26791_2342_1_39 :
    Nat :=
  ec26791_2342_1_21 ec26791_2342_1_15

@[reducible] noncomputable def ec26791_2342_1_40 :
    Nat :=
  ec26791_2342_1_20 ec26791_2342_1_15

@[reducible] noncomputable def ec26791_2342_1_41 :
    Nat :=
  ec26791_2342_1_20 ec26791_2342_1_17

@[reducible] noncomputable def ec26791_2342_1_42 :
    Nat :=
  Nat.mul (nat_lit 65536) ec26791_2342_1_39

@[reducible] noncomputable def ec26791_2342_1_43 :
    Nat :=
  ec26791_2342_1_21 ec26791_2342_1_17

@[reducible] noncomputable def ec26791_2342_1_44 :
    Nat :=
  Nat.mul (nat_lit 100) ec26791_2342_1_43

@[reducible] noncomputable def ec26791_2342_1_45 :
    Nat :=
  ec26791_2342_1_21 ec26791_2342_1_18

@[reducible] noncomputable def ec26791_2342_1_46 :
    Nat :=
  ec26791_2342_1_20 ec26791_2342_1_18

@[reducible] noncomputable def ec26791_2342_1_47 :
    Nat :=
  Nat.mul (nat_lit 65536) ec26791_2342_1_45

@[reducible] noncomputable def ec26791_2342_1_49 :
    Nat :=
  Nat.add ec26791_2342_1_29 ec26791_2342_1_28

@[reducible] noncomputable def ec26791_2342_1_50 :
    Nat :=
  Nat.add ec26791_2342_1_27 ec26791_2342_1_31

@[reducible] noncomputable def ec26791_2342_1_51 :
    Nat :=
  ec26791_2342_1_3 ec26791_2342_1_49

@[reducible] noncomputable def ec26791_2342_1_52 :
    Nat :=
  Nat.add ec26791_2342_1_35 ec26791_2342_1_25

@[reducible] noncomputable def ec26791_2342_1_53 :
    Nat :=
  ec26791_2342_1_3 ec26791_2342_1_50

@[reducible] noncomputable def ec26791_2342_1_54 :
    Nat :=
  Nat.add ec26791_2342_1_38 ec26791_2342_1_25

@[reducible] noncomputable def ec26791_2342_1_56 :
    Nat :=
  Nat.add ec26791_2342_1_36 ec26791_2342_1_38

@[reducible] noncomputable def ec26791_2342_1_57 :
    Nat :=
  Nat.add ec26791_2342_1_33 ec26791_2342_1_46

@[reducible] noncomputable def ec26791_2342_1_58 :
    Nat :=
  Nat.add ec26791_2342_1_37 ec26791_2342_1_41

@[reducible] noncomputable def ec26791_2342_1_59 :
    Nat :=
  ec26791_2342_1_3 ec26791_2342_1_57

@[reducible] noncomputable def ec26791_2342_1_61 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 6553599)) ec26791_2342_1_58

@[reducible] noncomputable def ec26791_2342_1_62 :
    Nat :=
  Nat.add ec26791_2342_1_44 ec26791_2342_1_40

@[reducible] noncomputable def ec26791_2342_1_63 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 65535)) ec26791_2342_1_62

@[reducible] noncomputable def ec26791_2342_1_64 :
    Nat :=
  Nat.add ec26791_2342_1_56 ec26791_2342_1_34

@[reducible] noncomputable def ec26791_2342_1_65 :
    Nat :=
  Nat.add ec26791_2342_1_42 ec26791_2342_1_52

@[reducible] noncomputable def ec26791_2342_1_66 :
    Nat :=
  Nat.add ec26791_2342_1_47 ec26791_2342_1_54

@[reducible] noncomputable def ec26791_2342_1_67 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 6553598)) ec26791_2342_1_66

@[reducible] noncomputable def ec26791_2342_1_69 :
    Nat :=
  Nat.add ec26791_2342_1_53 ec26791_2342_1_51

@[reducible] noncomputable def ec26791_2342_1_71 :
    Nat :=
  Nat.add ec26791_2342_1_63 ec26791_2342_1_59

@[reducible] noncomputable def ec26791_2342_1_74 :
    Nat :=
  Nat.add ec26791_2342_1_65 ec26791_2342_1_67

@[reducible] noncomputable def ec26791_2342_1_75 :
    Nat :=
  Nat.add ec26791_2342_1_64 ec26791_2342_1_69

theorem ec26791_2342_1_78 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17179866567714012659716) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17179866567714012659716) ec26791_2342_1_19 (ec26791_2342_1_76 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17179866567714012659716) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17179866567714012659716) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17179866567714012659716) ec26791_2342_1_19 (ec26791_2342_1_76 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2342_1_19 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 17179866567714012659716) ec26791_2342_1_19 (ec26791_2342_1_76 g)

theorem ec26791_2342_1_79 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17179866567714012659716) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17179866567714012659716) ec26791_2342_1_19 (ec26791_2342_1_76 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17179866567714012659716) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17179866567714012659716) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17179866567714012659716) ec26791_2342_1_19 (ec26791_2342_1_76 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2342_1_19 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 17179866567714012659716) ec26791_2342_1_19 (ec26791_2342_1_76 g)

theorem ec26791_2342_1_80 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17179866567714012659716) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17179866567714012659716) ec26791_2342_1_19 (ec26791_2342_1_76 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17179866567714012659716) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17179866567714012659716) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17179866567714012659716) ec26791_2342_1_19 (ec26791_2342_1_76 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 17179866567714012659716) ec26791_2342_1_19 (ec26791_2342_1_76 g)

theorem ec26791_2342_1_81 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17179866567714012659716) ec26791_2342_1_19 (ec26791_2342_1_76 g) ec26791_2342_1_19 (ec26791_2342_1_76 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 17179866567714012659716) ec26791_2342_1_19 (ec26791_2342_1_76 g)

theorem ec26791_2342_1_82 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2342_1_77 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2342_1_77 g) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2342_1_77 g) (Nat.add k l) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec26791_2342_1_77 g)

theorem ec26791_2342_1_83 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2342_1_77 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2342_1_77 g) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2342_1_77 g) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec26791_2342_1_77 g)

theorem ec26791_2342_1_84 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2342_1_77 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2342_1_77 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec26791_2342_1_77 g)

theorem ec26791_2342_1_85 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2342_1_77 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2342_1_77 g) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2342_1_77 g) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec26791_2342_1_77 g)

theorem ec26791_2342_1_86 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2342_1_77 g) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2342_1_77 g) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2342_1_77 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec26791_2342_1_77 g)

theorem ec26791_2342_1_87 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2342_1_77 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2342_1_77 g) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec26791_2342_1_77 g)

@[reducible] noncomputable def ec26791_2342_1_88 :
    Nat :=
  Nat.add ec26791_2342_1_61 ec26791_2342_1_74

@[reducible] noncomputable def ec26791_2342_1_89 :
    Nat :=
  Nat.add ec26791_2342_1_71 ec26791_2342_1_88

theorem ec26791_2342_1_90 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17179866567714012659716) ec26791_2342_1_19 (ec26791_2342_1_76 g) ec26791_2342_1_18 (ec26791_2342_1_73 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2342_1_80 g ec26791_2342_1_18 (ec26791_2342_1_8 g) (ec26791_2342_1_73 g) (ec26791_2342_1_81 g)

theorem ec26791_2342_1_91 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17179866567714012659716) ec26791_2342_1_19 (ec26791_2342_1_76 g) ec26791_2342_1_17 (ec26791_2342_1_72 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2342_1_80 g ec26791_2342_1_17 (ec26791_2342_1_9 g) (ec26791_2342_1_72 g) (ec26791_2342_1_90 g)

theorem ec26791_2342_1_92 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17179866567714012659716) ec26791_2342_1_19 (ec26791_2342_1_76 g) ec26791_2342_1_15 (ec26791_2342_1_70 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2342_1_80 g ec26791_2342_1_15 (ec26791_2342_1_32 g) (ec26791_2342_1_70 g) (ec26791_2342_1_91 g)

theorem ec26791_2342_1_93 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17179866567714012659716) ec26791_2342_1_19 (ec26791_2342_1_76 g)) (ec26791_2342_1_1 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2342_1_19 ec26791_2342_1_13) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2342_1_78 g ec26791_2342_1_13 (ec26791_2342_1_1 g) (ec26791_2342_1_68 g) (ec26791_2342_1_92 g)

theorem ec26791_2342_1_94 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17179866567714012659716) ec26791_2342_1_19 (ec26791_2342_1_76 g) ec26791_2342_1_13 (ec26791_2342_1_68 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2342_1_80 g ec26791_2342_1_13 (ec26791_2342_1_1 g) (ec26791_2342_1_68 g) (ec26791_2342_1_92 g)

theorem ec26791_2342_1_95 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17179866567714012659716) ec26791_2342_1_19 (ec26791_2342_1_76 g) ec26791_2342_1_11 (ec26791_2342_1_60 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2342_1_80 g ec26791_2342_1_11 (ec26791_2342_1_26 g) (ec26791_2342_1_60 g) (ec26791_2342_1_94 g)

theorem ec26791_2342_1_96 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17179866567714012659716) ec26791_2342_1_19 (ec26791_2342_1_76 g) ec26791_2342_1_6 ec26791_2342_1_55 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2342_1_80 g ec26791_2342_1_6 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec26791_2342_1_55 (ec26791_2342_1_95 g)

theorem ec26791_2342_1_97 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17179866567714012659716) ec26791_2342_1_19 (ec26791_2342_1_76 g) ec26791_2342_1_0 ec26791_2342_1_14 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2342_1_80 g ec26791_2342_1_0 ec26791_2342_1_48 ec26791_2342_1_14 (ec26791_2342_1_96 g)

theorem ec26791_2342_1_98 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17179866567714012659716) ec26791_2342_1_19 (ec26791_2342_1_76 g)) ec26791_2342_1_10 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2342_1_19 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2342_1_78 g (nat_lit 1) ec26791_2342_1_10 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17179866567714012659716)) (ec26791_2342_1_97 g)

theorem ec26791_2342_1_99 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2342_1_77 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec26791_2342_1_10) (Nat.mul (nat_lit 1048576) ec26791_2342_1_24) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec26791_2342_1_77 g) ec26791_2342_1_10 ec26791_2342_1_24 (nat_lit 1048576) (ec26791_2342_1_98 g)

theorem ec26791_2342_1_101 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2342_1_77 g) (Nat.add ec26791_2342_1_65 ec26791_2342_1_67) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2342_1_83 g ec26791_2342_1_65 ec26791_2342_1_67 Bool.true Bool.true (ec26791_2342_1_82 g (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec26791_2342_1_32 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec26791_2342_1_26 g) ec26791_2342_1_12) ec26791_2342_1_42 ec26791_2342_1_52 (ec26791_2342_1_84 g (ec26791_2342_1_32 g) ec26791_2342_1_39 (nat_lit 65536) (ec26791_2342_1_79 g ec26791_2342_1_15 (ec26791_2342_1_32 g) (ec26791_2342_1_70 g) (ec26791_2342_1_91 g))) (ec26791_2342_1_86 g (ec26791_2342_1_26 g) ec26791_2342_1_12 ec26791_2342_1_35 ec26791_2342_1_25 (ec26791_2342_1_78 g ec26791_2342_1_11 (ec26791_2342_1_26 g) (ec26791_2342_1_60 g) (ec26791_2342_1_94 g)) (ec26791_2342_1_99 g)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec26791_2342_1_26 g)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec26791_2342_1_4 g) ec26791_2342_1_5 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 50))).1)) (ec26791_2342_1_87 g ec26791_2342_1_66 Bool.true (nat_lit 6553598) (ec26791_2342_1_82 g (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec26791_2342_1_8 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec26791_2342_1_1 g) ec26791_2342_1_12) ec26791_2342_1_47 ec26791_2342_1_54 (ec26791_2342_1_84 g (ec26791_2342_1_8 g) ec26791_2342_1_45 (nat_lit 65536) (ec26791_2342_1_79 g ec26791_2342_1_18 (ec26791_2342_1_8 g) (ec26791_2342_1_73 g) (ec26791_2342_1_81 g))) (ec26791_2342_1_86 g (ec26791_2342_1_1 g) ec26791_2342_1_12 ec26791_2342_1_38 ec26791_2342_1_25 (ec26791_2342_1_93 g) (ec26791_2342_1_99 g)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec26791_2342_1_1 g)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec26791_2342_1_1 g) (ec26791_2342_1_2 g).1))))

theorem ec26791_2342_1_102 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2342_1_77 g) (Nat.add ec26791_2342_1_61 ec26791_2342_1_74) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2342_1_83 g ec26791_2342_1_61 ec26791_2342_1_74 Bool.false Bool.true (ec26791_2342_1_87 g ec26791_2342_1_58 Bool.false (nat_lit 6553599) (ec26791_2342_1_85 g (ec26791_2342_1_1 g) (ec26791_2342_1_9 g) ec26791_2342_1_37 ec26791_2342_1_41 (ec26791_2342_1_79 g ec26791_2342_1_13 (ec26791_2342_1_1 g) (ec26791_2342_1_68 g) (ec26791_2342_1_92 g)) (ec26791_2342_1_78 g ec26791_2342_1_17 (ec26791_2342_1_9 g) (ec26791_2342_1_72 g) (ec26791_2342_1_90 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec26791_2342_1_1 g)).2)) (ec26791_2342_1_101 g)

theorem ec26791_2342_1_103 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2342_1_77 g) (Nat.add ec26791_2342_1_71 ec26791_2342_1_88) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2342_1_83 g ec26791_2342_1_71 ec26791_2342_1_88 Bool.false Bool.true (ec26791_2342_1_83 g ec26791_2342_1_63 ec26791_2342_1_59 Bool.false Bool.false (ec26791_2342_1_87 g ec26791_2342_1_62 Bool.false (nat_lit 65535) (ec26791_2342_1_85 g (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec26791_2342_1_9 g)) (ec26791_2342_1_32 g) ec26791_2342_1_44 ec26791_2342_1_40 (ec26791_2342_1_84 g (ec26791_2342_1_9 g) ec26791_2342_1_43 (nat_lit 100) (ec26791_2342_1_79 g ec26791_2342_1_17 (ec26791_2342_1_9 g) (ec26791_2342_1_72 g) (ec26791_2342_1_90 g))) (ec26791_2342_1_78 g ec26791_2342_1_15 (ec26791_2342_1_32 g) (ec26791_2342_1_70 g) (ec26791_2342_1_91 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec26791_2342_1_4 g) ec26791_2342_1_5 (@Eq.refl.{1} Bool Bool.true)).2.2.1)) (ec26791_2342_1_87 g ec26791_2342_1_57 Bool.false (nat_lit 429496664063) (ec26791_2342_1_85 g (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec26791_2342_1_8 g) ec26791_2342_1_33 ec26791_2342_1_46 (ec26791_2342_1_79 g ec26791_2342_1_6 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec26791_2342_1_55 (ec26791_2342_1_95 g)) (ec26791_2342_1_78 g ec26791_2342_1_18 (ec26791_2342_1_8 g) (ec26791_2342_1_73 g) (ec26791_2342_1_81 g)) (ec26791_2342_1_2 g).2))) (ec26791_2342_1_102 g)

theorem ec26791_2686_1_286 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17512) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17512) ec26791_2686_1_49 ec26791_2686_1_267 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17512) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17512) ec26791_2686_1_49 ec26791_2686_1_267) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2686_1_49 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 17512) ec26791_2686_1_49 ec26791_2686_1_267

theorem ec26791_2686_1_287 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17512) ec26791_2686_1_49 ec26791_2686_1_267 ec26791_2686_1_49 ec26791_2686_1_267 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 17512) ec26791_2686_1_49 ec26791_2686_1_267

theorem ec26791_2686_1_289 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17512) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17512) ec26791_2686_1_49 ec26791_2686_1_267 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17512) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17512) ec26791_2686_1_49 ec26791_2686_1_267) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2686_1_49 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 17512) ec26791_2686_1_49 ec26791_2686_1_267

theorem ec26791_2686_1_291 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17512) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17512) ec26791_2686_1_49 ec26791_2686_1_267 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17512) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17512) ec26791_2686_1_49 ec26791_2686_1_267 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 17512) ec26791_2686_1_49 ec26791_2686_1_267

theorem ec26791_2686_1_295 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_2686_1_292 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_2686_1_292 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec26791_2686_1_292

theorem ec26791_2686_1_297 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2686_1_292 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2686_1_292 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec26791_2686_1_292

theorem ec26791_2686_1_299 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2686_1_292 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2686_1_292 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec26791_2686_1_292

theorem ec26791_2686_1_314 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11572) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec26791_2686_1_104 ec26791_2686_1_302 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11572) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11572) ec26791_2686_1_104 ec26791_2686_1_302) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2686_1_104 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 11572) ec26791_2686_1_104 ec26791_2686_1_302

theorem ec26791_2686_1_316 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11572) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec26791_2686_1_104 ec26791_2686_1_302 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11572) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec26791_2686_1_104 ec26791_2686_1_302 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 11572) ec26791_2686_1_104 ec26791_2686_1_302

theorem ec26791_2686_1_321 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec26791_2686_1_104 ec26791_2686_1_302 ec26791_2686_1_104 ec26791_2686_1_302 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 11572) ec26791_2686_1_104 ec26791_2686_1_302

theorem ec26791_2686_1_323 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11572) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec26791_2686_1_104 ec26791_2686_1_302 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11572) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11572) ec26791_2686_1_104 ec26791_2686_1_302) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2686_1_104 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 11572) ec26791_2686_1_104 ec26791_2686_1_302

theorem ec26791_2686_1_328 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2686_1_318 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2686_1_318 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec26791_2686_1_318

theorem ec26791_2686_1_329 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2686_1_318 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2686_1_318 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec26791_2686_1_318

theorem ec26791_2686_1_330 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_2686_1_318 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_2686_1_318 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec26791_2686_1_318

theorem ec26791_2686_1_332 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2686_1_318 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2686_1_318 y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_2686_1_318 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec26791_2686_1_318

theorem ec26791_2686_1_333 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_2686_1_318 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_2686_1_318 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_2686_1_318 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec26791_2686_1_318

theorem ec26791_2686_1_348 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec26791_2686_1_52 ec26791_2686_1_304 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec26791_2686_1_52 ec26791_2686_1_304) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2686_1_52 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5776) ec26791_2686_1_52 ec26791_2686_1_304

theorem ec26791_2686_1_351 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec26791_2686_1_52 ec26791_2686_1_304 ec26791_2686_1_52 ec26791_2686_1_304 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 5776) ec26791_2686_1_52 ec26791_2686_1_304

theorem ec26791_2686_1_352 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec26791_2686_1_52 ec26791_2686_1_304 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec26791_2686_1_52 ec26791_2686_1_304) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2686_1_52 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 5776) ec26791_2686_1_52 ec26791_2686_1_304

theorem ec26791_2686_1_355 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec26791_2686_1_52 ec26791_2686_1_304 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec26791_2686_1_52 ec26791_2686_1_304 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5776) ec26791_2686_1_52 ec26791_2686_1_304

theorem ec26791_2686_1_360 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2686_1_354 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2686_1_354 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec26791_2686_1_354

theorem ec26791_2686_1_361 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2686_1_354 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2686_1_354 y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_2686_1_354 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec26791_2686_1_354

theorem ec26791_2686_1_369 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2686_1_354 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2686_1_354 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec26791_2686_1_354

theorem ec26791_2686_1_414 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17512) ec26791_2686_1_49 ec26791_2686_1_267 ec26791_2686_1_21 ec26791_2686_1_223 :=
  ec26791_2686_1_291 ec26791_2686_1_21 ec26791_2686_1_19 ec26791_2686_1_223 ec26791_2686_1_287

theorem ec26791_2686_1_416 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec26791_2686_1_104 ec26791_2686_1_302 ec26791_2686_1_57 ec26791_2686_1_269 :=
  ec26791_2686_1_316 ec26791_2686_1_57 ec26791_2686_1_14 ec26791_2686_1_269 ec26791_2686_1_321

theorem ec26791_2686_1_418 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec26791_2686_1_52 ec26791_2686_1_304 ec26791_2686_1_26 ec26791_2686_1_279 :=
  ec26791_2686_1_355 ec26791_2686_1_26 ec26791_2686_1_19 ec26791_2686_1_279 ec26791_2686_1_351

theorem ec26791_2686_1_422 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17512) ec26791_2686_1_49 ec26791_2686_1_267 ec26791_2686_1_2 ec26791_2686_1_130 :=
  ec26791_2686_1_291 ec26791_2686_1_2 ec26791_2686_1_14 ec26791_2686_1_130 ec26791_2686_1_414

theorem ec26791_2686_1_430 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec26791_2686_1_104 ec26791_2686_1_302 ec26791_2686_1_34 ec26791_2686_1_224 :=
  ec26791_2686_1_316 ec26791_2686_1_34 ec26791_2686_1_17 ec26791_2686_1_224 ec26791_2686_1_416

theorem ec26791_2686_1_431 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec26791_2686_1_52 ec26791_2686_1_304 ec26791_2686_1_13 ec26791_2686_1_160 :=
  ec26791_2686_1_355 ec26791_2686_1_13 ec26791_2686_1_229 ec26791_2686_1_160 ec26791_2686_1_418

theorem ec26791_2686_1_438 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec26791_2686_1_104 ec26791_2686_1_302 ec26791_2686_1_12 ec26791_2686_1_132 :=
  ec26791_2686_1_316 ec26791_2686_1_12 ec26791_2686_1_15 ec26791_2686_1_132 ec26791_2686_1_430

theorem ec26791_2686_1_442 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11572) ec26791_2686_1_104 ec26791_2686_1_302) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec26791_2686_1_42) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2686_1_104 (nat_lit 1)) :=
  ec26791_2686_1_323 (nat_lit 1) ec26791_2686_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 11572)) ec26791_2686_1_438

@[reducible] noncomputable def ec26791_3356_1_17 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_3356_1_14

@[reducible] noncomputable def ec26791_3356_1_18 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_3356_1_14

@[reducible] noncomputable def ec26791_3356_1_19 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_3356_1_12

@[reducible] noncomputable def ec26791_3356_1_21 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_3356_1_12

@[reducible] noncomputable def ec26791_3356_1_23 :
    Nat :=
  ec26791_3356_1_17 (nat_lit 1)

@[reducible] noncomputable def ec26791_3356_1_24 :
    Nat :=
  ec26791_3356_1_21 (nat_lit 1)

@[reducible] noncomputable def ec26791_3356_1_25 :
    Nat :=
  ec26791_3356_1_18 (nat_lit 1)

@[reducible] noncomputable def ec26791_3356_1_28 :
    Nat :=
  ec26791_3356_1_19 (nat_lit 1)

@[reducible] noncomputable def ec26791_3356_1_29 :
    Nat :=
  ec26791_3356_1_21 ec26791_3356_1_2

@[reducible] noncomputable def ec26791_3356_1_30 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec26791_3356_1_28

@[reducible] noncomputable def ec26791_3356_1_32 :
    Nat :=
  ec26791_3356_1_17 ec26791_3356_1_4

@[reducible] noncomputable def ec26791_3356_1_33 :
    Nat :=
  Nat.mul (nat_lit 4) ec26791_3356_1_25

@[reducible] noncomputable def ec26791_3356_1_34 :
    Nat :=
  Nat.add (nat_lit 0) ec26791_3356_1_23

@[reducible] noncomputable def ec26791_3356_1_35 :
    Nat :=
  Nat.add (nat_lit 0) ec26791_3356_1_24

@[reducible] noncomputable def ec26791_3356_1_39 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999999)) ec26791_3356_1_35

@[reducible] noncomputable def ec26791_3356_1_40 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3)) ec26791_3356_1_34

@[reducible] noncomputable def ec26791_3356_1_44 :
    Nat :=
  Nat.add ec26791_3356_1_30 ec26791_3356_1_29

@[reducible] noncomputable def ec26791_3356_1_45 :
    Nat :=
  Nat.add ec26791_3356_1_33 ec26791_3356_1_32

theorem ec26791_3356_1_57 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) ec26791_3356_1_47 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) Bool.false (nat_lit 4) (nat_lit 1) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec26791_3356_1_47 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) Bool.false (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 4))

theorem ec26791_3356_1_66 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec26791_3356_1_58 g) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec26791_3356_1_58 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec26791_3356_1_58 g) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec26791_3356_1_58 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec26791_3356_1_58 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec26791_3356_1_58 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec26791_3356_1_58 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec26791_3356_1_58 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec26791_3356_1_58 g) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec26791_3356_1_58 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec26791_3356_1_58 g) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec26791_3356_1_58 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec26791_3356_1_58 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec26791_3356_1_58 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec26791_3356_1_58 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec26791_3356_1_58 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec26791_3356_1_58 g) → @LE.le.{0} Real Real.instLE (ec26791_3356_1_58 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec26791_3356_1_58 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec26791_3356_1_58 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec26791_3356_1_58 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec26791_3356_1_58 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec26791_3356_1_58 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec26791_3356_1_58 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec26791_3356_1_58 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec26791_3356_1_58 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g)))))))))))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec26791_3356_1_58 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g)

theorem ec26791_3356_1_91 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec26791_3356_1_14 (ec26791_3356_1_84 g) ec26791_3356_1_14 (ec26791_3356_1_84 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 20) ec26791_3356_1_14 (ec26791_3356_1_84 g)

theorem ec26791_3356_1_92 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec26791_3356_1_14 (ec26791_3356_1_84 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec26791_3356_1_14 (ec26791_3356_1_84 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_3356_1_14 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 20) ec26791_3356_1_14 (ec26791_3356_1_84 g)

theorem ec26791_3356_1_95 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec26791_3356_1_14 (ec26791_3356_1_84 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec26791_3356_1_14 (ec26791_3356_1_84 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_3356_1_14 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 20) ec26791_3356_1_14 (ec26791_3356_1_84 g)

theorem ec26791_3356_1_103 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec26791_3356_1_12 ec26791_3356_1_101 ec26791_3356_1_12 ec26791_3356_1_101 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40000000004) ec26791_3356_1_12 ec26791_3356_1_101

theorem ec26791_3356_1_105 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec26791_3356_1_12 ec26791_3356_1_101 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec26791_3356_1_12 ec26791_3356_1_101) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_3356_1_12 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40000000004) ec26791_3356_1_12 ec26791_3356_1_101

theorem ec26791_3356_1_107 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec26791_3356_1_12 ec26791_3356_1_101 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec26791_3356_1_12 ec26791_3356_1_101) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_3356_1_12 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40000000004) ec26791_3356_1_12 ec26791_3356_1_101

theorem ec26791_3356_1_135 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec26791_3356_1_14 (ec26791_3356_1_84 g) ec26791_3356_1_4 (ec26791_3356_1_27 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 20) ec26791_3356_1_14 (ec26791_3356_1_84 g) ec26791_3356_1_4 (ec26791_3356_1_58 g) (ec26791_3356_1_27 g) (ec26791_3356_1_91 g)

theorem ec26791_3356_1_140 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec26791_3356_1_12 ec26791_3356_1_101 ec26791_3356_1_2 ec26791_3356_1_36 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40000000004) ec26791_3356_1_12 ec26791_3356_1_101 ec26791_3356_1_2 ec26791_3356_1_73 ec26791_3356_1_36 ec26791_3356_1_103

theorem ec26791_3356_1_158 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_3356_1_155 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_3356_1_155 g) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_3356_1_155 g) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec26791_3356_1_155 g)

theorem ec26791_3356_1_160 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_3356_1_155 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_3356_1_155 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec26791_3356_1_155 g)

theorem ec26791_3356_1_161 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_3356_1_155 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_3356_1_155 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_3356_1_155 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec26791_3356_1_155 g)

theorem ec26791_3356_1_163 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_3356_1_155 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_3356_1_155 g) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_3356_1_155 g) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec26791_3356_1_155 g)

theorem ec26791_3356_1_169 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec26791_3356_1_73 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40000000004) ec26791_3356_1_12 ec26791_3356_1_101 (Nat.add ec26791_3356_1_39 ec26791_3356_1_44) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec26791_3356_1_73 (nat_lit 0) (ec26791_3356_1_19 ec26791_3356_1_2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec26791_3356_1_104) (ec26791_3356_1_105 ec26791_3356_1_2 ec26791_3356_1_73 ec26791_3356_1_36 ec26791_3356_1_103) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec26791_3356_1_104 ec26791_3356_1_39 ec26791_3356_1_44 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec26791_3356_1_104 ec26791_3356_1_35 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec26791_3356_1_104 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec26791_3356_1_16 (nat_lit 0) ec26791_3356_1_24 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec26791_3356_1_104) (ec26791_3356_1_107 (nat_lit 1) ec26791_3356_1_16 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec26791_3356_1_140) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec26791_3356_1_104 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec26791_3356_1_16) ec26791_3356_1_73 ec26791_3356_1_30 ec26791_3356_1_29 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec26791_3356_1_104 ec26791_3356_1_16 ec26791_3356_1_28 (nat_lit 10000000000) (ec26791_3356_1_105 (nat_lit 1) ec26791_3356_1_16 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec26791_3356_1_140)) (ec26791_3356_1_107 ec26791_3356_1_2 ec26791_3356_1_73 ec26791_3356_1_36 ec26791_3356_1_103) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec26791_3356_1_73 ec26791_3356_1_16 Bool.false (nat_lit 10000000000) (nat_lit 0) ec26791_3356_1_59)))

theorem ec26791_3356_1_170 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_3356_1_77 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec26791_3356_1_169 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.hC g)

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_SimulationPrimes
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Choosing simulation primes

The Chebyshev estimate in `OAI.NumberTheory.Transcendence.MumfordTate.D.Collision`
gives enough primes in the prescribed logarithmic interval even after removing
the prime factors of the exceptional integer.
-/

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.Probe

open Real Finset Function

theorem ec99356_1262_1_623 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec99356_1262_1_440 (Nat.add ec99356_1262_1_374 ec99356_1262_1_530) (Bool.or Bool.true Bool.true) :=
  ec99356_1262_1_445 ec99356_1262_1_374 ec99356_1262_1_530 Bool.true Bool.true (ec99356_1262_1_448 ec99356_1262_1_358 Bool.true (nat_lit 511) (ec99356_1262_1_446 ec99356_1262_1_71 ec99356_1262_1_110 ec99356_1262_1_277 ec99356_1262_1_231 (ec99356_1262_1_447 ec99356_1262_1_38 ec99356_1262_1_262 (nat_lit 10) (ec99356_1262_1_439 ec99356_1262_1_54 ec99356_1262_1_38 ec99356_1262_1_292 ec99356_1262_1_546)) (ec99356_1262_1_512 (nat_lit 7) ec99356_1262_1_583) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 108) ec99356_1262_1_84 ec99356_1262_1_428 (Nat.add ec99356_1262_1_331 ec99356_1262_1_337) ec99356_1262_1_71 ec99356_1262_1_110 (Nat.mul (nat_lit 10) ec99356_1262_1_193) (Nat.mul (nat_lit 7) ec99356_1262_1_150) (ec99356_1262_1_478 ec99356_1262_1_38 ec99356_1262_1_193 (nat_lit 10) (ec99356_1262_1_454 ec99356_1262_1_26 ec99356_1262_1_38 ec99356_1262_1_218 ec99356_1262_1_550)) (ec99356_1262_1_476 ec99356_1262_1_78 ec99356_1262_1_150 (nat_lit 7) (ec99356_1262_1_467 (nat_lit 1) ec99356_1262_1_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108)) ec99356_1262_1_565)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec99356_1262_1_451 ec99356_1262_1_331 ec99356_1262_1_337 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec99356_1262_1_451 ec99356_1262_1_299 ec99356_1262_1_110 ec99356_1262_1_268 ec99356_1262_1_196 (ec99356_1262_1_476 ec99356_1262_1_293 ec99356_1262_1_227 (nat_lit 10) (ec99356_1262_1_467 ec99356_1262_1_51 ec99356_1262_1_293 ec99356_1262_1_289 ec99356_1262_1_449)) (ec99356_1262_1_478 ec99356_1262_1_78 ec99356_1262_1_137 (nat_lit 7) (ec99356_1262_1_454 (nat_lit 1) ec99356_1262_1_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108)) ec99356_1262_1_565)) ec99356_1262_1_598) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec99356_1262_1_451 ec99356_1262_1_321 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq ec99356_1262_1_451 ec99356_1262_1_38 ec99356_1262_1_293 ec99356_1262_1_182 ec99356_1262_1_240 (ec99356_1262_1_467 ec99356_1262_1_26 ec99356_1262_1_38 ec99356_1262_1_218 ec99356_1262_1_550) (ec99356_1262_1_454 ec99356_1262_1_51 ec99356_1262_1_293 ec99356_1262_1_289 ec99356_1262_1_449) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))))))) (ec99356_1262_1_445 ec99356_1262_1_385 ec99356_1262_1_435 Bool.true Bool.false (ec99356_1262_1_448 ec99356_1262_1_372 Bool.true (nat_lit 9) (ec99356_1262_1_446 ec99356_1262_1_79 ec99356_1262_1_105 ec99356_1262_1_282 ec99356_1262_1_237 (ec99356_1262_1_447 ec99356_1262_1_43 ec99356_1262_1_272 (nat_lit 256) (ec99356_1262_1_439 ec99356_1262_1_90 ec99356_1262_1_43 ec99356_1262_1_361 ec99356_1262_1_442)) (ec99356_1262_1_512 (nat_lit 833) ec99356_1262_1_583) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12808) ec99356_1262_1_93 ec99356_1262_1_362 (Nat.add ec99356_1262_1_342 ec99356_1262_1_355) ec99356_1262_1_79 ec99356_1262_1_105 (Nat.mul (nat_lit 256) ec99356_1262_1_254) (Nat.mul (nat_lit 833) ec99356_1262_1_144) (ec99356_1262_1_406 ec99356_1262_1_43 ec99356_1262_1_254 (nat_lit 256) (ec99356_1262_1_400 ec99356_1262_1_52 ec99356_1262_1_43 ec99356_1262_1_286 ec99356_1262_1_399)) (ec99356_1262_1_404 ec99356_1262_1_78 ec99356_1262_1_144 (nat_lit 833) (ec99356_1262_1_398 (nat_lit 1) ec99356_1262_1_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12808)) ec99356_1262_1_555)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec99356_1262_1_396 ec99356_1262_1_342 ec99356_1262_1_355 Bool.true Bool.false (ec99356_1262_1_401 ec99356_1262_1_319 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec99356_1262_1_396 ec99356_1262_1_72 ec99356_1262_1_105 ec99356_1262_1_252 ec99356_1262_1_173 (ec99356_1262_1_404 ec99356_1262_1_42 ec99356_1262_1_175 (nat_lit 512) (ec99356_1262_1_398 ec99356_1262_1_32 ec99356_1262_1_42 ec99356_1262_1_204 ec99356_1262_1_537)) (ec99356_1262_1_406 ec99356_1262_1_78 ec99356_1262_1_158 (nat_lit 833) (ec99356_1262_1_400 (nat_lit 1) ec99356_1262_1_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12808)) ec99356_1262_1_555)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 50700) ec99356_1262_1_87 ec99356_1262_1_430 (Nat.add ec99356_1262_1_354 ec99356_1262_1_365) ec99356_1262_1_72 ec99356_1262_1_105 (Nat.mul (nat_lit 512) ec99356_1262_1_177) (Nat.mul (nat_lit 833) ec99356_1262_1_159) (ec99356_1262_1_470 ec99356_1262_1_42 ec99356_1262_1_177 (nat_lit 512) (ec99356_1262_1_463 ec99356_1262_1_7 ec99356_1262_1_42 ec99356_1262_1_178 ec99356_1262_1_547)) (ec99356_1262_1_473 ec99356_1262_1_78 ec99356_1262_1_159 (nat_lit 833) (ec99356_1262_1_462 (nat_lit 1) ec99356_1262_1_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 50700)) ec99356_1262_1_566)) (nat_lit 4) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec99356_1262_1_466 ec99356_1262_1_354 ec99356_1262_1_365 Bool.true Bool.false (ec99356_1262_1_471 ec99356_1262_1_334 Bool.true (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec99356_1262_1_466 ec99356_1262_1_299 ec99356_1262_1_110 ec99356_1262_1_269 ec99356_1262_1_201 (ec99356_1262_1_473 ec99356_1262_1_293 ec99356_1262_1_229 (nat_lit 10) (ec99356_1262_1_462 ec99356_1262_1_58 ec99356_1262_1_293 ec99356_1262_1_291 ec99356_1262_1_459)) (ec99356_1262_1_470 ec99356_1262_1_78 ec99356_1262_1_161 (nat_lit 7) (ec99356_1262_1_463 (nat_lit 1) ec99356_1262_1_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 50700)) ec99356_1262_1_566)) ec99356_1262_1_598)) (ec99356_1262_1_471 ec99356_1262_1_350 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec99356_1262_1_466 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec99356_1262_1_42) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec99356_1262_1_293) ec99356_1262_1_249 ec99356_1262_1_266 (ec99356_1262_1_473 ec99356_1262_1_42 ec99356_1262_1_217 (nat_lit 256) (ec99356_1262_1_462 ec99356_1262_1_7 ec99356_1262_1_42 ec99356_1262_1_178 ec99356_1262_1_547)) (ec99356_1262_1_470 ec99356_1262_1_293 ec99356_1262_1_243 (nat_lit 595) (ec99356_1262_1_463 ec99356_1262_1_58 ec99356_1262_1_293 ec99356_1262_1_291 ec99356_1262_1_459)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).2)))))) (ec99356_1262_1_401 ec99356_1262_1_335 Bool.false (nat_lit 511) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq ec99356_1262_1_396 ec99356_1262_1_43 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec99356_1262_1_42) ec99356_1262_1_238 ec99356_1262_1_235 (ec99356_1262_1_398 ec99356_1262_1_52 ec99356_1262_1_43 ec99356_1262_1_286 ec99356_1262_1_399) (ec99356_1262_1_406 ec99356_1262_1_42 ec99356_1262_1_181 (nat_lit 2) (ec99356_1262_1_400 ec99356_1262_1_32 ec99356_1262_1_42 ec99356_1262_1_204 ec99356_1262_1_537)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 25) (nat_lit 2) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true)))))))) (ec99356_1262_1_448 ec99356_1262_1_433 Bool.false (nat_lit 2559) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq ec99356_1262_1_440 ec99356_1262_1_46 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99356_1262_1_80 ec99356_1262_1_43) ec99356_1262_1_246 ec99356_1262_1_384 (ec99356_1262_1_439 ec99356_1262_1_6 ec99356_1262_1_46 ec99356_1262_1_221 ec99356_1262_1_567) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP ec99356_1262_1_440 ec99356_1262_1_80 ec99356_1262_1_43 ec99356_1262_1_275 ec99356_1262_1_274 (ec99356_1262_1_444 ec99356_1262_1_38 ec99356_1262_1_263 (nat_lit 2) (ec99356_1262_1_441 ec99356_1262_1_54 ec99356_1262_1_38 ec99356_1262_1_292 ec99356_1262_1_546)) (ec99356_1262_1_441 ec99356_1262_1_90 ec99356_1262_1_43 ec99356_1262_1_361 ec99356_1262_1_442)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 100) (nat_lit 2) (nat_lit 2) (nat_lit 25) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)))))

theorem ec99356_1262_1_628 :
    @LT.lt.{0} Real Real.instLT ec99356_1262_1_74 ec99356_1262_1_120 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 88616) ec99356_1262_1_160 ec99356_1262_1_414 (Nat.add ec99356_1262_1_374 ec99356_1262_1_530) ec99356_1262_1_74 ec99356_1262_1_120 (Nat.mul (nat_lit 1280) ec99356_1262_1_233) (Nat.mul (nat_lit 5957) ec99356_1262_1_189) (ec99356_1262_1_444 ec99356_1262_1_46 ec99356_1262_1_233 (nat_lit 1280) (ec99356_1262_1_441 ec99356_1262_1_6 ec99356_1262_1_46 ec99356_1262_1_221 ec99356_1262_1_567)) (ec99356_1262_1_447 ec99356_1262_1_78 ec99356_1262_1_189 (nat_lit 5957) (ec99356_1262_1_439 (nat_lit 1) ec99356_1262_1_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 88616)) ec99356_1262_1_576)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) ec99356_1262_1_623

theorem ec99356_1262_1_629 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec99356_1262_1_423 (Nat.add ec99356_1262_1_239 ec99356_1262_1_212) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec99356_1262_1_423 ec99356_1262_1_74 ec99356_1262_1_120 ec99356_1262_1_239 ec99356_1262_1_212 (ec99356_1262_1_426 ec99356_1262_1_46 ec99356_1262_1_203 (nat_lit 1280) (ec99356_1262_1_419 ec99356_1262_1_12 ec99356_1262_1_46 ec99356_1262_1_183 ec99356_1262_1_543)) (ec99356_1262_1_425 ec99356_1262_1_78 ec99356_1262_1_147 (nat_lit 5957) (ec99356_1262_1_420 (nat_lit 1) ec99356_1262_1_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 34068)) ec99356_1262_1_561)) ec99356_1262_1_628

theorem ec99356_1262_1_630 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec99356_1262_1_423 ec99356_1262_1_339 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec99356_1262_1_423 (Nat.add ec99356_1262_1_313 ec99356_1262_1_339) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec99356_1262_1_423 ec99356_1262_1_313 ec99356_1262_1_339 Bool.true Bool.false ec99356_1262_1_629

theorem ec99356_1262_1_631 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec99356_1262_1_423 (Nat.add ec99356_1262_1_313 ec99356_1262_1_339) (Bool.or Bool.true Bool.false) :=
  ec99356_1262_1_630 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec99356_1262_1_423 ec99356_1262_1_318 Bool.false (nat_lit 1279) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq ec99356_1262_1_423 ec99356_1262_1_167 ec99356_1262_1_46 ec99356_1262_1_230 ec99356_1262_1_188 (ec99356_1262_1_419 ec99356_1262_1_48 ec99356_1262_1_167 ec99356_1262_1_290 ec99356_1262_1_422) (ec99356_1262_1_420 ec99356_1262_1_12 ec99356_1262_1_46 ec99356_1262_1_183 ec99356_1262_1_543) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec99356_1262_1_122 Bool.false (nat_lit 100) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec99356_1262_1_49))))

theorem ec99356_1262_1_632 :
    @LT.lt.{0} Real Real.instLT ec99356_1262_1_224 ec99356_1262_1_120 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 34068) ec99356_1262_1_86 ec99356_1262_1_389 (Nat.add ec99356_1262_1_313 ec99356_1262_1_339) ec99356_1262_1_224 ec99356_1262_1_120 (Nat.mul (nat_lit 1280) ec99356_1262_1_226) (Nat.mul (nat_lit 5957) ec99356_1262_1_162) (ec99356_1262_1_425 ec99356_1262_1_167 ec99356_1262_1_226 (nat_lit 1280) (ec99356_1262_1_420 ec99356_1262_1_48 ec99356_1262_1_167 ec99356_1262_1_290 ec99356_1262_1_422)) (ec99356_1262_1_426 ec99356_1262_1_78 ec99356_1262_1_162 (nat_lit 5957) (ec99356_1262_1_419 (nat_lit 1) ec99356_1262_1_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 34068)) ec99356_1262_1_561)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) ec99356_1262_1_631

theorem ec99356_1262_1_635 :
    ∀ (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_1262_1_469 L) (Nat.add ec99356_1262_1_264 ec99356_1262_1_191) Bool.true :=
  fun (L : Real) ↦ ec99356_1262_1_481 L ec99356_1262_1_224 ec99356_1262_1_120 ec99356_1262_1_264 ec99356_1262_1_191 (ec99356_1262_1_482 L ec99356_1262_1_167 ec99356_1262_1_242 (nat_lit 1280) (ec99356_1262_1_475 L ec99356_1262_1_55 ec99356_1262_1_167 (ec99356_1262_1_366 L) (ec99356_1262_1_477 L))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99356_1262_1_469 L) ec99356_1262_1_78 ec99356_1262_1_138 (nat_lit 5957) (ec99356_1262_1_579 L)) ec99356_1262_1_632

theorem ec99356_1262_1_636 :
    ∀ (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_1262_1_469 L) ec99356_1262_1_324 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_1262_1_469 L) (Nat.add ec99356_1262_1_336 ec99356_1262_1_324) (Bool.or Bool.true Bool.false) :=
  fun (L : Real) ↦ ec99356_1262_1_483 L ec99356_1262_1_336 ec99356_1262_1_324 Bool.true Bool.false (ec99356_1262_1_635 L)

theorem ec99356_1262_1_637 :
    ∀ (L : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) L → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_1262_1_469 L) (Nat.add ec99356_1262_1_336 ec99356_1262_1_324) (Bool.or Bool.true Bool.false) :=
  fun (L : Real) (hL : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) L) ↦ ec99356_1262_1_636 L (ec99356_1262_1_484 L ec99356_1262_1_305 Bool.false (nat_lit 1279) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99356_1262_1_469 L) ec99356_1262_1_124 (ec99356_1262_1_270 L) ec99356_1262_1_198 ec99356_1262_1_215 (ec99356_1262_1_482 L ec99356_1262_1_78 ec99356_1262_1_151 (nat_lit 10) (ec99356_1262_1_475 L (nat_lit 1) ec99356_1262_1_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 61440)) (ec99356_1262_1_572 L))) (ec99356_1262_1_479 L ec99356_1262_1_22 (ec99356_1262_1_270 L) ec99356_1262_1_216 (ec99356_1262_1_554 L)) (ec99356_1262_1_153 (ec99356_1262_1_41 L) (ec99356_1262_1_270 L) (ec99356_1262_1_153 L (ec99356_1262_1_41 L) (ec99356_1262_1_529 L hL) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec99356_1262_1_41 L) L (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false L).2)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (Real.exp L) (ec99356_1262_1_256 L) (ec99356_1262_1_35 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false L).1))))

theorem ec99356_1262_1_638 :
    ∀ (L : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) L → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_1262_1_469 L) ec99356_1262_1_408 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_1262_1_469 L) (Nat.add ec99356_1262_1_438 ec99356_1262_1_408) (Bool.or Bool.true Bool.true) :=
  fun (L : Real) (hL : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) L) ↦ ec99356_1262_1_483 L ec99356_1262_1_438 ec99356_1262_1_408 Bool.true Bool.true (ec99356_1262_1_637 L hL)

theorem ec99356_1262_1_639 :
    ∀ (L : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) L → Not (ec99356_1262_1_27 ec99356_1262_1_49 (ec99356_1262_1_209 L)) → False :=
  fun (L : Real) (hL : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) L) (h : Not (ec99356_1262_1_27 ec99356_1262_1_49 (ec99356_1262_1_209 L))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 61440) ec99356_1262_1_95 (ec99356_1262_1_432 L) (Nat.add ec99356_1262_1_438 ec99356_1262_1_408) (ec99356_1262_1_638 L hL (ec99356_1262_1_483 L ec99356_1262_1_258 ec99356_1262_1_340 Bool.true Bool.true (ec99356_1262_1_484 L ec99356_1262_1_222 Bool.true (nat_lit 6842) (ec99356_1262_1_481 L OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99356_1262_1_78 (nat_lit 0) ec99356_1262_1_138 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99356_1262_1_469 L)) (ec99356_1262_1_579 L) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec99356_1262_1_484 L ec99356_1262_1_317 Bool.true (nat_lit 1279) (ec99356_1262_1_481 L (ec99356_1262_1_270 L) ec99356_1262_1_167 ec99356_1262_1_219 ec99356_1262_1_236 (ec99356_1262_1_475 L ec99356_1262_1_22 (ec99356_1262_1_270 L) ec99356_1262_1_216 (ec99356_1262_1_554 L)) (ec99356_1262_1_479 L ec99356_1262_1_55 ec99356_1262_1_167 (ec99356_1262_1_366 L) (ec99356_1262_1_477 L)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec99356_1262_1_256 L) ec99356_1262_1_122 (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natNLe ec99356_1262_1_49 (ec99356_1262_1_209 L) h).1 (ec99356_1262_1_312 L)))))) (@Eq.refl.{1} Bool Bool.true)

theorem ec99356_1262_1_640 :
    ∀ (L : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) L → ec99356_1262_1_27 ec99356_1262_1_49 (ec99356_1262_1_209 L) :=
  fun (L : Real) (hL : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) L) ↦ @Classical.byContradiction (ec99356_1262_1_27 ec99356_1262_1_49 (ec99356_1262_1_209 L)) (ec99356_1262_1_639 L hL)

theorem ec99356_1262_1_641 :
    ∀ (L : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) L → @Exists.{1} (Fin (ec99356_1262_1_209 L) → Nat) fun (q : Fin (ec99356_1262_1_209 L) → Nat) ↦ And (@Function.Injective.{1, 1} (Fin (ec99356_1262_1_209 L)) Nat q) (And (∀ (j : Fin (ec99356_1262_1_209 L)), Nat.Prime (q j)) (And (∀ (j : Fin (ec99356_1262_1_209 L)), @LE.le.{0} Nat instLENat (ec99356_1262_1_209 L) (q j)) (∀ (j : Fin (ec99356_1262_1_209 L)), @LE.le.{0} Nat instLENat (q j) (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec99356_1262_1_209 L) (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) :=
  fun (L : Real) (hL : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) L) ↦ OAI.NumberTheory.Transcendence.MumfordTate.D.exists_primes (ec99356_1262_1_209 L) (ec99356_1262_1_640 L hL)

theorem ec99356_1262_1_642 :
    ∀ (n : Nat) (e : Int) (L : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) L → (∀ (w : Fin (ec99356_1262_1_209 L) → Nat), ec99356_1262_1_540 L w → @Exists.{1} (Fin n → Nat) (ec99356_1262_1_513 n e L)) → @Exists.{1} (Fin n → Nat) (ec99356_1262_1_513 n e L) :=
  fun (n : Nat) (e : Int) (L : Real) (hL : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) L) ↦ @Exists.casesOn.{1} (Fin (ec99356_1262_1_209 L) → Nat) (ec99356_1262_1_540 L) (fun (x : @Exists.{1} (Fin (ec99356_1262_1_209 L) → Nat) (ec99356_1262_1_540 L)) ↦ @Exists.{1} (Fin n → Nat) (ec99356_1262_1_513 n e L)) (ec99356_1262_1_641 L hL)

theorem ec99356_1262_1_652 :
    ∀ (L : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) L → Not (ec99356_1262_1_97 (ec99356_1262_1_387 L) (ec99356_1262_1_341 L)) → False :=
  fun (L : Real) (hL : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) L) (h : Not (ec99356_1262_1_97 (ec99356_1262_1_387 L) (ec99356_1262_1_341 L))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 22000) ec99356_1262_1_307 (ec99356_1262_1_581 L) (Nat.add ec99356_1262_1_596 ec99356_1262_1_597) (ec99356_1262_1_650 L hL (ec99356_1262_1_645 L (ec99356_1262_1_595 L ec99356_1262_1_510 ec99356_1262_1_560 Bool.true Bool.true (ec99356_1262_1_591 L ec99356_1262_1_507 Bool.true (nat_lit 99) (ec99356_1262_1_594 L (ec99356_1262_1_356 L) (ec99356_1262_1_394 L) ec99356_1262_1_395 ec99356_1262_1_351 (ec99356_1262_1_584 L ec99356_1262_1_265 (ec99356_1262_1_356 L) (ec99356_1262_1_556 L) (ec99356_1262_1_601 L)) (ec99356_1262_1_586 L ec99356_1262_1_57 (ec99356_1262_1_394 L) (ec99356_1262_1_288 L) (ec99356_1262_1_607 L)) (ec99356_1262_1_651 L h))) (ec99356_1262_1_622 L (ec99356_1262_1_591 L ec99356_1262_1_538 Bool.true (nat_lit 299) (ec99356_1262_1_620 L (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt Bool.false Bool.false Bool.false (nat_lit 0) (nat_lit 1) (ec99356_1262_1_256 L) (ec99356_1262_1_192 L) (ec99356_1262_1_312 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 16) ec99356_1262_1_92 (ec99356_1262_1_429 L) (Nat.add ec99356_1262_1_383 ec99356_1262_1_306) (ec99356_1262_1_256 L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99356_1262_1_192 L)) (ec99356_1262_1_114 ec99356_1262_1_10) (Nat.mul (nat_lit 2) ec99356_1262_1_250) (ec99356_1262_1_456 L ec99356_1262_1_10 (ec99356_1262_1_256 L) ec99356_1262_1_176 (ec99356_1262_1_548 L)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99356_1262_1_458 L) (ec99356_1262_1_192 L) ec99356_1262_1_250 (nat_lit 2) (ec99356_1262_1_450 L ec99356_1262_1_60 (ec99356_1262_1_192 L) (ec99356_1262_1_357 L) (ec99356_1262_1_453 L))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99356_1262_1_458 L) ec99356_1262_1_383 ec99356_1262_1_306 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99356_1262_1_458 L) (ec99356_1262_1_256 L) (ec99356_1262_1_279 L) ec99356_1262_1_202 ec99356_1262_1_301 (ec99356_1262_1_450 L ec99356_1262_1_10 (ec99356_1262_1_256 L) ec99356_1262_1_176 (ec99356_1262_1_548 L)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99356_1262_1_458 L) (ec99356_1262_1_192 L) ec99356_1262_1_78 ec99356_1262_1_225 ec99356_1262_1_157 (ec99356_1262_1_551 L) (ec99356_1262_1_456 L (nat_lit 1) ec99356_1262_1_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec99356_1262_1_570 L))) (ec99356_1262_1_36 L)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99356_1262_1_458 L) ec99356_1262_1_78 (ec99356_1262_1_192 L) ec99356_1262_1_155 ec99356_1262_1_225 (ec99356_1262_1_450 L (nat_lit 1) ec99356_1262_1_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec99356_1262_1_570 L)) (ec99356_1262_1_551 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 1048576) ec99356_1262_1_50 (ec99356_1262_1_333 L) (Nat.add ec99356_1262_1_285 ec99356_1262_1_223) ec99356_1262_1_78 (ec99356_1262_1_192 L) ec99356_1262_1_81 (ec99356_1262_1_75 ec99356_1262_1_24) (ec99356_1262_1_544 L) (ec99356_1262_1_378 L ec99356_1262_1_24 (ec99356_1262_1_192 L) ec99356_1262_1_206 (ec99356_1262_1_375 L)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99356_1262_1_376 L) ec99356_1262_1_285 ec99356_1262_1_223 Bool.true Bool.true (ec99356_1262_1_382 L ec99356_1262_1_125 (ec99356_1262_1_192 L) ec99356_1262_1_164 ec99356_1262_1_165 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99356_1262_1_376 L) ec99356_1262_1_78 ec99356_1262_1_96 (nat_lit 262143) (ec99356_1262_1_378 L (nat_lit 1) ec99356_1262_1_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1048576)) (ec99356_1262_1_533 L))) (ec99356_1262_1_377 L ec99356_1262_1_24 (ec99356_1262_1_192 L) ec99356_1262_1_206 (ec99356_1262_1_375 L)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1048584) ec99356_1262_1_85 (ec99356_1262_1_427 L) (Nat.add ec99356_1262_1_308 ec99356_1262_1_380) ec99356_1262_1_125 (ec99356_1262_1_192 L) (Nat.mul (nat_lit 262143) ec99356_1262_1_142) (ec99356_1262_1_131 ec99356_1262_1_53) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99356_1262_1_461 L) ec99356_1262_1_78 ec99356_1262_1_142 (nat_lit 262143) (ec99356_1262_1_577 L)) (ec99356_1262_1_460 L ec99356_1262_1_53 (ec99356_1262_1_192 L) (ec99356_1262_1_353 L) (ec99356_1262_1_457 L)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99356_1262_1_461 L) ec99356_1262_1_308 ec99356_1262_1_380 Bool.true Bool.true (ec99356_1262_1_472 L ec99356_1262_1_127 (ec99356_1262_1_256 L) ec99356_1262_1_171 ec99356_1262_1_186 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99356_1262_1_461 L) ec99356_1262_1_78 ec99356_1262_1_149 (nat_lit 262144) (ec99356_1262_1_460 L (nat_lit 1) ec99356_1262_1_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1048584)) (ec99356_1262_1_569 L))) (ec99356_1262_1_452 L ec99356_1262_1_31 (ec99356_1262_1_256 L) ec99356_1262_1_208 (ec99356_1262_1_549 L)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 5505028) ec99356_1262_1_82 (ec99356_1262_1_436 L) (Nat.add ec99356_1262_1_338 ec99356_1262_1_392) ec99356_1262_1_127 (ec99356_1262_1_256 L) (Nat.mul (nat_lit 262144) ec99356_1262_1_140) (ec99356_1262_1_126 ec99356_1262_1_23) (ec99356_1262_1_517 L (nat_lit 262144) (ec99356_1262_1_580 L)) (ec99356_1262_1_496 L ec99356_1262_1_23 (ec99356_1262_1_256 L) ec99356_1262_1_187 (ec99356_1262_1_559 L)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99356_1262_1_494 L) ec99356_1262_1_338 ec99356_1262_1_392 Bool.true Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99356_1262_1_494 L) ec99356_1262_1_314 Bool.true (nat_lit 65535) (ec99356_1262_1_501 L ec99356_1262_1_128 (ec99356_1262_1_270 L) ec99356_1262_1_205 ec99356_1262_1_253 (ec99356_1262_1_499 L ec99356_1262_1_78 ec99356_1262_1_152 (nat_lit 20) (ec99356_1262_1_496 L (nat_lit 1) ec99356_1262_1_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5505028)) (ec99356_1262_1_575 L))) (ec99356_1262_1_495 L ec99356_1262_1_63 (ec99356_1262_1_270 L) (ec99356_1262_1_352 L) (ec99356_1262_1_492 L)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 256) ec99356_1262_1_89 (ec99356_1262_1_511 L) (Nat.add ec99356_1262_1_303 ec99356_1262_1_332) ec99356_1262_1_128 (ec99356_1262_1_270 L) (Nat.mul (nat_lit 20) ec99356_1262_1_154) (ec99356_1262_1_104 ec99356_1262_1_66) (ec99356_1262_1_525 L ec99356_1262_1_78 ec99356_1262_1_154 (nat_lit 20) (ec99356_1262_1_521 L (nat_lit 1) ec99356_1262_1_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 256)) (ec99356_1262_1_582 L))) (ec99356_1262_1_519 L ec99356_1262_1_66 (ec99356_1262_1_270 L) (ec99356_1262_1_431 L) (ec99356_1262_1_523 L)) (nat_lit 2) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99356_1262_1_518 L) ec99356_1262_1_303 ec99356_1262_1_332 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99356_1262_1_518 L) ec99356_1262_1_115 (ec99356_1262_1_368 L) ec99356_1262_1_179 ec99356_1262_1_185 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99356_1262_1_518 L) ec99356_1262_1_78 ec99356_1262_1_146 (nat_lit 60) (ec99356_1262_1_519 L (nat_lit 1) ec99356_1262_1_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 256)) (ec99356_1262_1_582 L))) (ec99356_1262_1_521 L ec99356_1262_1_13 (ec99356_1262_1_368 L) ec99356_1262_1_211 (ec99356_1262_1_564 L)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW ec99356_1262_1_115 (ec99356_1262_1_394 L) (ec99356_1262_1_368 L) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS ec99356_1262_1_115 (ec99356_1262_1_356 L) (ec99356_1262_1_394 L) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec99356_1262_1_115 (ec99356_1262_1_330 L) (ec99356_1262_1_356 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 268) ec99356_1262_1_88 (ec99356_1262_1_434 L) (Nat.add ec99356_1262_1_325 ec99356_1262_1_327) ec99356_1262_1_115 (ec99356_1262_1_330 L) (Nat.mul (nat_lit 60) ec99356_1262_1_156) (ec99356_1262_1_103 ec99356_1262_1_47) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99356_1262_1_489 L) ec99356_1262_1_78 ec99356_1262_1_156 (nat_lit 60) (ec99356_1262_1_486 L (nat_lit 1) ec99356_1262_1_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 268)) (ec99356_1262_1_568 L))) (ec99356_1262_1_485 L ec99356_1262_1_47 (ec99356_1262_1_330 L) (ec99356_1262_1_273 L) (ec99356_1262_1_488 L)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99356_1262_1_489 L) ec99356_1262_1_325 ec99356_1262_1_327 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99356_1262_1_489 L) ec99356_1262_1_309 Bool.false (nat_lit 5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99356_1262_1_489 L) ec99356_1262_1_124 L ec99356_1262_1_184 ec99356_1262_1_199 (ec99356_1262_1_490 L ec99356_1262_1_78 ec99356_1262_1_166 (nat_lit 10) (ec99356_1262_1_485 L (nat_lit 1) ec99356_1262_1_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 268)) (ec99356_1262_1_568 L))) (ec99356_1262_1_486 L ec99356_1262_1_2 L ec99356_1262_1_172 (ec99356_1262_1_557 L)) (ec99356_1262_1_529 L hL))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99356_1262_1_489 L) (ec99356_1262_1_16 L) (ec99356_1262_1_330 L) ec99356_1262_1_234 ec99356_1262_1_241 (ec99356_1262_1_490 L L ec99356_1262_1_180 (nat_lit 6) (ec99356_1262_1_485 L ec99356_1262_1_2 L ec99356_1262_1_172 (ec99356_1262_1_557 L))) (ec99356_1262_1_486 L ec99356_1262_1_47 (ec99356_1262_1_330 L) (ec99356_1262_1_273 L) (ec99356_1262_1_488 L)) (ec99356_1262_1_480 L)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec99356_1262_1_356 L) (ec99356_1262_1_330 L) (ec99356_1262_1_345 L))) (ec99356_1262_1_651 L h)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec99356_1262_1_394 L) (ec99356_1262_1_368 L) (ec99356_1262_1_528 L)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec99356_1262_1_518 L) (ec99356_1262_1_368 L) (ec99356_1262_1_278 L) ec99356_1262_1_213 ec99356_1262_1_261 (ec99356_1262_1_519 L ec99356_1262_1_13 (ec99356_1262_1_368 L) ec99356_1262_1_211 (ec99356_1262_1_564 L)) (ec99356_1262_1_525 L (ec99356_1262_1_270 L) ec99356_1262_1_232 (nat_lit 3) (ec99356_1262_1_521 L ec99356_1262_1_66 (ec99356_1262_1_270 L) (ec99356_1262_1_431 L) (ec99356_1262_1_523 L))) (ec99356_1262_1_323 L)))))) (ec99356_1262_1_501 L (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99356_1262_1_270 L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99356_1262_1_256 L) ec99356_1262_1_132) ec99356_1262_1_267 ec99356_1262_1_300 (ec99356_1262_1_499 L (ec99356_1262_1_270 L) ec99356_1262_1_228 (nat_lit 65536) (ec99356_1262_1_496 L ec99356_1262_1_63 (ec99356_1262_1_270 L) (ec99356_1262_1_352 L) (ec99356_1262_1_492 L))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99356_1262_1_494 L) (ec99356_1262_1_256 L) ec99356_1262_1_132 ec99356_1262_1_194 ec99356_1262_1_197 (ec99356_1262_1_495 L ec99356_1262_1_23 (ec99356_1262_1_256 L) ec99356_1262_1_187 (ec99356_1262_1_559 L)) (ec99356_1262_1_517 L (nat_lit 1048576) (ec99356_1262_1_580 L))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec99356_1262_1_256 L)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec99356_1262_1_209 L)).1))))) (ec99356_1262_1_472 L (ec99356_1262_1_256 L) (ec99356_1262_1_279 L) ec99356_1262_1_174 ec99356_1262_1_304 (ec99356_1262_1_460 L ec99356_1262_1_31 (ec99356_1262_1_256 L) ec99356_1262_1_208 (ec99356_1262_1_549 L)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99356_1262_1_461 L) (ec99356_1262_1_192 L) ec99356_1262_1_78 ec99356_1262_1_251 ec99356_1262_1_142 (ec99356_1262_1_452 L ec99356_1262_1_53 (ec99356_1262_1_192 L) (ec99356_1262_1_353 L) (ec99356_1262_1_457 L)) (ec99356_1262_1_577 L)) (ec99356_1262_1_36 L))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99356_1262_1_376 L) ec99356_1262_1_135 Bool.true (nat_lit 262141) (ec99356_1262_1_382 L OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99356_1262_1_78 (nat_lit 0) ec99356_1262_1_81 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99356_1262_1_376 L)) (ec99356_1262_1_544 L) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))))))))))))) (@Eq.refl.{1} Bool Bool.true)

theorem ec99356_1262_1_653 :
    ∀ (L : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) L → ec99356_1262_1_97 (ec99356_1262_1_387 L) (ec99356_1262_1_341 L) :=
  fun (L : Real) (hL : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) L) ↦ @Classical.byContradiction (ec99356_1262_1_97 (ec99356_1262_1_387 L) (ec99356_1262_1_341 L)) (ec99356_1262_1_652 L hL)

theorem ec99356_1262_1_771 :
    ∀ (n : Nat) (e : Int) (A L : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) L → @Ne.{1} Int e (@OfNat.ofNat.{0} Int (nat_lit 0) (@instOfNat (nat_lit 0))) → @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast e)) (Real.exp A) → @LE.le.{0} Real Real.instLE (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (@Nat.cast.{0} Real Real.instNatCast n) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) A)) (Real.exp L) → ∀ (q : Fin (ec99356_1262_1_209 L) → Nat), And (ec99356_1262_1_255 L q) (And (∀ (j : Fin (ec99356_1262_1_209 L)), Nat.Prime (q j)) (And (∀ (j : Fin (ec99356_1262_1_209 L)), ec99356_1262_1_257 L (q j)) (∀ (j : Fin (ec99356_1262_1_209 L)), ec99356_1262_1_27 (q j) (ec99356_1262_1_344 L)))) → @Exists.{1} (Fin n → Nat) (ec99356_1262_1_660 n e L) :=
  fun (n : Nat) (e : Int) (A L : Real) (hL : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) L) (he : @Ne.{1} Int e (@OfNat.ofNat.{0} Int (nat_lit 0) (@instOfNat (nat_lit 0)))) (he' : @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast e)) (Real.exp A)) (h : @LE.le.{0} Real Real.instLE (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (@Nat.cast.{0} Real Real.instNatCast n) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) A)) (Real.exp L)) (q : Fin (ec99356_1262_1_209 L) → Nat) (h_1 : And (ec99356_1262_1_255 L q) (And (∀ (j : Fin (ec99356_1262_1_209 L)), Nat.Prime (q j)) (And (∀ (j : Fin (ec99356_1262_1_209 L)), ec99356_1262_1_257 L (q j)) (∀ (j : Fin (ec99356_1262_1_209 L)), ec99356_1262_1_27 (q j) (ec99356_1262_1_344 L))))) ↦ @And.casesOn.{0} (ec99356_1262_1_255 L q) (And (∀ (j : Fin (ec99356_1262_1_209 L)), Nat.Prime (q j)) (And (∀ (j : Fin (ec99356_1262_1_209 L)), ec99356_1262_1_257 L (q j)) (∀ (j : Fin (ec99356_1262_1_209 L)), ec99356_1262_1_27 (q j) (ec99356_1262_1_344 L)))) (fun (x : And (ec99356_1262_1_255 L q) (And (∀ (j : Fin (ec99356_1262_1_209 L)), Nat.Prime (q j)) (And (∀ (j : Fin (ec99356_1262_1_209 L)), ec99356_1262_1_257 L (q j)) (∀ (j : Fin (ec99356_1262_1_209 L)), ec99356_1262_1_27 (q j) (ec99356_1262_1_344 L))))) ↦ @Exists.{1} (Fin n → Nat) (ec99356_1262_1_660 n e L)) h_1 fun (hq : ec99356_1262_1_255 L q) (right : And (∀ (j : Fin (ec99356_1262_1_209 L)), Nat.Prime (q j)) (And (∀ (j : Fin (ec99356_1262_1_209 L)), ec99356_1262_1_257 L (q j)) (∀ (j : Fin (ec99356_1262_1_209 L)), ec99356_1262_1_27 (q j) (ec99356_1262_1_344 L)))) ↦ @And.casesOn.{0} (∀ (j : Fin (ec99356_1262_1_209 L)), Nat.Prime (q j)) (And (∀ (j : Fin (ec99356_1262_1_209 L)), ec99356_1262_1_257 L (q j)) (∀ (j : Fin (ec99356_1262_1_209 L)), ec99356_1262_1_27 (q j) (ec99356_1262_1_344 L))) (fun (x : And (∀ (j : Fin (ec99356_1262_1_209 L)), Nat.Prime (q j)) (And (∀ (j : Fin (ec99356_1262_1_209 L)), ec99356_1262_1_257 L (q j)) (∀ (j : Fin (ec99356_1262_1_209 L)), ec99356_1262_1_27 (q j) (ec99356_1262_1_344 L)))) ↦ @Exists.{1} (Fin n → Nat) (ec99356_1262_1_667 n e L)) right fun (hq' : ∀ (j : Fin (ec99356_1262_1_209 L)), Nat.Prime (q j)) (right : And (∀ (j : Fin (ec99356_1262_1_209 L)), ec99356_1262_1_257 L (q j)) (∀ (j : Fin (ec99356_1262_1_209 L)), ec99356_1262_1_27 (q j) (ec99356_1262_1_344 L))) ↦ @And.casesOn.{0} (∀ (j : Fin (ec99356_1262_1_209 L)), ec99356_1262_1_257 L (q j)) (∀ (j : Fin (ec99356_1262_1_209 L)), ec99356_1262_1_27 (q j) (ec99356_1262_1_344 L)) (fun (x : And (∀ (j : Fin (ec99356_1262_1_209 L)), ec99356_1262_1_257 L (q j)) (∀ (j : Fin (ec99356_1262_1_209 L)), ec99356_1262_1_27 (q j) (ec99356_1262_1_344 L))) ↦ @Exists.{1} (Fin n → Nat) (ec99356_1262_1_688 n e L)) right fun (hlo : ∀ (j : Fin (ec99356_1262_1_209 L)), ec99356_1262_1_257 L (q j)) (hhi : ∀ (j : Fin (ec99356_1262_1_209 L)), ec99356_1262_1_27 (q j) (ec99356_1262_1_344 L)) ↦ @Nonempty.casesOn.{1} (ec99356_1262_1_15 n (@Subtype.{1} Nat (ec99356_1262_1_710 e L q hq))) (fun (x : Nonempty.{1} (ec99356_1262_1_15 n (@Subtype.{1} Nat (ec99356_1262_1_710 e L q hq)))) ↦ @Exists.{1} (Fin n → Nat) (ec99356_1262_1_706 n e L)) (@Function.Embedding.nonempty_of_card_le.{0, 0} (Fin n) (@Subtype.{1} Nat (ec99356_1262_1_710 e L q hq)) (Fin.fintype n) (ec99356_1262_1_711 e L q hq) (@Eq.mpr.{0} (ec99356_1262_1_27 (ec99356_1262_1_61 n) (ec99356_1262_1_714 e L q hq)) (ec99356_1262_1_37 n (ec99356_1262_1_714 e L q hq)) (@id.{0} (@Eq.{1} Prop (ec99356_1262_1_27 (ec99356_1262_1_61 n) (ec99356_1262_1_714 e L q hq)) (ec99356_1262_1_37 n (ec99356_1262_1_714 e L q hq))) (@ec99356_1262_1_21 (ec99356_1262_1_61 n) n (fun (_a : Nat) ↦ ec99356_1262_1_27 _a (ec99356_1262_1_714 e L q hq)) (Fintype.card_fin n))) (@Eq.mpr.{0} (ec99356_1262_1_37 n (ec99356_1262_1_714 e L q hq)) (ec99356_1262_1_37 n (ec99356_1262_1_712 e L q hq)) (@id.{0} (@Eq.{1} Prop (ec99356_1262_1_37 n (ec99356_1262_1_714 e L q hq)) (ec99356_1262_1_37 n (ec99356_1262_1_712 e L q hq))) (@ec99356_1262_1_21 (ec99356_1262_1_714 e L q hq) (ec99356_1262_1_712 e L q hq) (fun (_a : Nat) ↦ ec99356_1262_1_37 n _a) (@Fintype.card_coe.{0} Nat (ec99356_1262_1_672 e L q hq) (ec99356_1262_1_711 e L q hq)))) (@Nat.le_of_add_le_add_right n (ec99356_1262_1_67 e) (ec99356_1262_1_712 e L q hq) (@LE.le.trans.{0} Nat Nat.instPreorder (ec99356_1262_1_702 n e) (ec99356_1262_1_709 L q hq) (ec99356_1262_1_99 (ec99356_1262_1_712 e L q hq) (ec99356_1262_1_67 e)) (@Eq.mpr.{0} (ec99356_1262_1_699 n e (ec99356_1262_1_709 L q hq)) (ec99356_1262_1_699 n e (ec99356_1262_1_209 L)) (@id.{0} (@Eq.{1} Prop (ec99356_1262_1_699 n e (ec99356_1262_1_709 L q hq)) (ec99356_1262_1_699 n e (ec99356_1262_1_209 L))) (@ec99356_1262_1_21 (ec99356_1262_1_709 L q hq) (ec99356_1262_1_209 L) (ec99356_1262_1_699 n e) (@Eq.trans.{1} Nat (ec99356_1262_1_709 L q hq) (@Finset.card.{0} (Fin (ec99356_1262_1_209 L)) (ec99356_1262_1_315 L)) (ec99356_1262_1_209 L) (@Finset.card_map.{0, 0} (Fin (ec99356_1262_1_209 L)) Nat (ec99356_1262_1_315 L) (ec99356_1262_1_705 L q hq)) (Fintype.card_fin (ec99356_1262_1_209 L))))) (@Eq.mpr.{0} (ec99356_1262_1_699 n e (ec99356_1262_1_209 L)) (ec99356_1262_1_97 (ec99356_1262_1_700 n e) (ec99356_1262_1_287 L)) (@id.{0} (@Eq.{1} Prop (ec99356_1262_1_699 n e (ec99356_1262_1_209 L)) (ec99356_1262_1_97 (ec99356_1262_1_700 n e) (ec99356_1262_1_287 L))) (@congrArg.{1, 1} Prop Prop (ec99356_1262_1_699 n e (ec99356_1262_1_209 L)) (ec99356_1262_1_97 (ec99356_1262_1_700 n e) (ec99356_1262_1_287 L)) (fun (_a : Prop) ↦ _a) (@Eq.symm.{1} Prop (ec99356_1262_1_97 (ec99356_1262_1_700 n e) (ec99356_1262_1_287 L)) (ec99356_1262_1_699 n e (ec99356_1262_1_209 L)) (@propext (ec99356_1262_1_97 (ec99356_1262_1_700 n e) (ec99356_1262_1_287 L)) (ec99356_1262_1_699 n e (ec99356_1262_1_209 L)) (@ec99356_1262_1_320 (ec99356_1262_1_702 n e) (ec99356_1262_1_209 L)))))) (@Eq.mpr.{0} (ec99356_1262_1_97 (ec99356_1262_1_700 n e) (ec99356_1262_1_287 L)) (ec99356_1262_1_97 (ec99356_1262_1_703 n e) (ec99356_1262_1_287 L)) (@id.{0} (@Eq.{1} Prop (ec99356_1262_1_97 (ec99356_1262_1_700 n e) (ec99356_1262_1_287 L)) (ec99356_1262_1_97 (ec99356_1262_1_703 n e) (ec99356_1262_1_287 L))) (@congrArg.{1, 1} Real Prop (ec99356_1262_1_700 n e) (ec99356_1262_1_703 n e) (fun (_a : Real) ↦ ec99356_1262_1_97 _a (ec99356_1262_1_287 L)) (@Nat.cast_add.{0} Real ec99356_1262_1_62 n (ec99356_1262_1_67 e)))) (@ec99356_1262_1_701 n e (Real.exp L) (ec99356_1262_1_287 L) (@ec99356_1262_1_701 n e (ec99356_1262_1_207 n (ec99356_1262_1_328 A)) (Real.exp L) (@add_le_add.{0} Real Real.instAdd Real.instPreorder ec99356_1262_1_56 (@IsOrderedAddMonoid.toAddRightMono.{0} Real Real.instAddCommMonoid Real.instPreorder Real.instIsOrderedAddMonoid) (ec99356_1262_1_39 n) (ec99356_1262_1_39 n) (ec99356_1262_1_113 e) (ec99356_1262_1_328 A) (@le_rfl.{0} Real Real.instPreorder (ec99356_1262_1_39 n)) (@OAI.NumberTheory.EffectiveVojta.Obstruction.Probe.bad_le e he A he')) h) (@Nat.le_ceil.{0} Real Real.semiring Real.linearOrder ec99356_1262_1_65 (Real.exp L)))))) (@Finset.card_le_card_sdiff_add_card.{0} Nat (ec99356_1262_1_704 L q hq) (ec99356_1262_1_14 e) instDecidableEqNat)))))) fun (f : ec99356_1262_1_15 n (@Subtype.{1} Nat (ec99356_1262_1_710 e L q hq))) ↦ @Exists.intro.{1} (Fin n → Nat) (ec99356_1262_1_706 n e L) (ec99356_1262_1_722 n e L q hq f) (@And.intro (ec99356_1262_1_45 n (ec99356_1262_1_722 n e L q hq f)) (∀ (i : Fin n), And (Nat.Prime (ec99356_1262_1_722 n e L q hq f i)) (And (Not (ec99356_1262_1_20 (ec99356_1262_1_28 (ec99356_1262_1_722 n e L q hq f i)) e)) (And (ec99356_1262_1_40 L (Real.log (ec99356_1262_1_25 (ec99356_1262_1_722 n e L q hq f i)))) (ec99356_1262_1_18 (Real.log (ec99356_1262_1_25 (ec99356_1262_1_722 n e L q hq f i))) (ec99356_1262_1_330 L))))) (@Function.Injective.comp.{1, 1, 1} (Fin n) (@Subtype.{1} Nat (ec99356_1262_1_720 e L q hq)) Nat (ec99356_1262_1_719 e L q hq) (ec99356_1262_1_721 n e L q hq f) (@Subtype.val_injective.{1} Nat (ec99356_1262_1_720 e L q hq)) (@Function.Embedding.injective.{1, 1} (Fin n) (@Subtype.{1} Nat (ec99356_1262_1_720 e L q hq)) f)) fun (i : Fin n) ↦ @id.{0} (And (Nat.Prime (ec99356_1262_1_724 n e L q hq f i)) (And (Not (ec99356_1262_1_20 (ec99356_1262_1_28 (ec99356_1262_1_724 n e L q hq f i)) e)) (And (ec99356_1262_1_40 L (ec99356_1262_1_726 n e L q hq f i)) (ec99356_1262_1_18 (ec99356_1262_1_726 n e L q hq f i) (ec99356_1262_1_330 L))))) (@And.casesOn.{0} (ec99356_1262_1_717 L q hq (ec99356_1262_1_727 n e L q hq f i)) (Not (ec99356_1262_1_247 e (ec99356_1262_1_727 n e L q hq f i))) (fun (x : And (ec99356_1262_1_717 L q hq (ec99356_1262_1_727 n e L q hq f i)) (Not (ec99356_1262_1_247 e (ec99356_1262_1_727 n e L q hq f i)))) ↦ And (Nat.Prime (ec99356_1262_1_732 n e L q hq f i)) (And (Not (ec99356_1262_1_20 (ec99356_1262_1_28 (ec99356_1262_1_732 n e L q hq f i)) e)) (And (ec99356_1262_1_40 L (ec99356_1262_1_731 n e L q hq f i)) (ec99356_1262_1_18 (ec99356_1262_1_731 n e L q hq f i) (ec99356_1262_1_330 L))))) (@Iff.mp (ec99356_1262_1_673 e L q hq (ec99356_1262_1_727 n e L q hq f i)) (And (ec99356_1262_1_717 L q hq (ec99356_1262_1_727 n e L q hq f i)) (Not (ec99356_1262_1_247 e (ec99356_1262_1_727 n e L q hq f i)))) (@Finset.mem_sdiff.{0} Nat instDecidableEqNat (ec99356_1262_1_704 L q hq) (ec99356_1262_1_14 e) (ec99356_1262_1_727 n e L q hq f i)) (@Subtype.property.{1} Nat (ec99356_1262_1_720 e L q hq) (ec99356_1262_1_725 n e L q hq f i))) fun (hm : ec99356_1262_1_717 L q hq (ec99356_1262_1_727 n e L q hq f i)) (hn : Not (ec99356_1262_1_247 e (ec99356_1262_1_727 n e L q hq f i))) ↦ @Exists.casesOn.{1} (Fin (ec99356_1262_1_209 L)) (ec99356_1262_1_734 n e L q hq f i) (fun (x : @Exists.{1} (Fin (ec99356_1262_1_209 L)) (ec99356_1262_1_734 n e L q hq f i)) ↦ And (Nat.Prime (ec99356_1262_1_739 n e L q hq f i)) (And (Not (ec99356_1262_1_20 (ec99356_1262_1_28 (ec99356_1262_1_739 n e L q hq f i)) e)) (And (ec99356_1262_1_40 L (ec99356_1262_1_738 n e L q hq f i)) (ec99356_1262_1_18 (ec99356_1262_1_738 n e L q hq f i) (ec99356_1262_1_330 L))))) (@Iff.mp (ec99356_1262_1_717 L q hq (ec99356_1262_1_735 n e L q hq f i)) (@Exists.{1} (Fin (ec99356_1262_1_209 L)) (ec99356_1262_1_734 n e L q hq f i)) (@Finset.mem_map.{0, 0} (Fin (ec99356_1262_1_209 L)) Nat (ec99356_1262_1_705 L q hq) (ec99356_1262_1_315 L) (ec99356_1262_1_735 n e L q hq f i)) hm) fun (j : Fin (ec99356_1262_1_209 L)) (h : And (ec99356_1262_1_531 L j) (@Eq.{1} Nat (ec99356_1262_1_733 L q hq j) (ec99356_1262_1_735 n e L q hq f i))) ↦ @And.casesOn.{0} (ec99356_1262_1_531 L j) (@Eq.{1} Nat (ec99356_1262_1_733 L q hq j) (ec99356_1262_1_744 n e L q hq f i)) (fun (x : And (ec99356_1262_1_531 L j) (@Eq.{1} Nat (ec99356_1262_1_733 L q hq j) (ec99356_1262_1_744 n e L q hq f i))) ↦ And (Nat.Prime (ec99356_1262_1_749 n e L q hq f i)) (And (Not (ec99356_1262_1_20 (ec99356_1262_1_28 (ec99356_1262_1_749 n e L q hq f i)) e)) (And (ec99356_1262_1_40 L (ec99356_1262_1_750 n e L q hq f i)) (ec99356_1262_1_18 (ec99356_1262_1_750 n e L q hq f i) (ec99356_1262_1_330 L))))) h fun (left : ec99356_1262_1_531 L j) (heq : @Eq.{1} Nat (ec99356_1262_1_733 L q hq j) (ec99356_1262_1_744 n e L q hq f i)) ↦ @id.{0} (@Eq.{1} Nat (ec99356_1262_1_733 L q hq j) (ec99356_1262_1_756 n e L q hq f i) → And (Nat.Prime (ec99356_1262_1_756 n e L q hq f i)) (And (Not (ec99356_1262_1_20 (ec99356_1262_1_28 (ec99356_1262_1_756 n e L q hq f i)) e)) (And (ec99356_1262_1_40 L (ec99356_1262_1_757 n e L q hq f i)) (ec99356_1262_1_18 (ec99356_1262_1_757 n e L q hq f i) (ec99356_1262_1_330 L))))) (fun (heq : @Eq.{1} Nat (q j) (ec99356_1262_1_756 n e L q hq f i)) ↦ @Eq.mpr.{0} (And (Nat.Prime (ec99356_1262_1_765 n e L q hq f i)) (And (Not (ec99356_1262_1_20 (ec99356_1262_1_28 (ec99356_1262_1_765 n e L q hq f i)) e)) (And (ec99356_1262_1_40 L (ec99356_1262_1_766 n e L q hq f i)) (ec99356_1262_1_18 (ec99356_1262_1_766 n e L q hq f i) (ec99356_1262_1_330 L))))) (And (Nat.Prime (q j)) (And (Not (ec99356_1262_1_20 (ec99356_1262_1_761 L q j) e)) (And (ec99356_1262_1_40 L (ec99356_1262_1_763 L q j)) (ec99356_1262_1_18 (ec99356_1262_1_763 L q j) (ec99356_1262_1_330 L))))) (@id.{0} (@Eq.{1} Prop (And (Nat.Prime (ec99356_1262_1_765 n e L q hq f i)) (And (Not (ec99356_1262_1_20 (ec99356_1262_1_28 (ec99356_1262_1_765 n e L q hq f i)) e)) (And (ec99356_1262_1_40 L (ec99356_1262_1_766 n e L q hq f i)) (ec99356_1262_1_18 (ec99356_1262_1_766 n e L q hq f i) (ec99356_1262_1_330 L))))) (And (Nat.Prime (q j)) (And (Not (ec99356_1262_1_20 (ec99356_1262_1_761 L q j) e)) (And (ec99356_1262_1_40 L (ec99356_1262_1_763 L q j)) (ec99356_1262_1_18 (ec99356_1262_1_763 L q j) (ec99356_1262_1_330 L)))))) (ec99356_1262_1_767 n e L q hq f i j (fun (_a : Nat) ↦ And (Nat.Prime _a) (And (Not (ec99356_1262_1_20 (ec99356_1262_1_28 _a) e)) (And (ec99356_1262_1_40 L (ec99356_1262_1_769 _a)) (ec99356_1262_1_18 (ec99356_1262_1_769 _a) (ec99356_1262_1_330 L))))) (ec99356_1262_1_768 n e L q hq f i j heq))) (@And.intro (Nat.Prime (q j)) (And (Not (ec99356_1262_1_20 (ec99356_1262_1_761 L q j) e)) (And (ec99356_1262_1_40 L (ec99356_1262_1_763 L q j)) (ec99356_1262_1_18 (ec99356_1262_1_763 L q j) (ec99356_1262_1_330 L)))) (hq' j) (@And.intro (Not (ec99356_1262_1_20 (ec99356_1262_1_761 L q j) e)) (And (ec99356_1262_1_40 L (ec99356_1262_1_763 L q j)) (ec99356_1262_1_18 (ec99356_1262_1_763 L q j) (ec99356_1262_1_330 L))) (fun (hd : ec99356_1262_1_20 (ec99356_1262_1_761 L q j) e) ↦ @Eq.mp.{0} (Not (ec99356_1262_1_247 e (ec99356_1262_1_765 n e L q hq f i))) (Not (ec99356_1262_1_247 e (q j))) (ec99356_1262_1_767 n e L q hq f i j (fun (_a : Nat) ↦ Not (ec99356_1262_1_247 e _a)) (ec99356_1262_1_768 n e L q hq f i j heq)) hn (@Nat.Prime.mem_primeFactors (Int.natAbs e) (q j) (hq' j) (@Iff.mpr (@Dvd.dvd.{0} Nat Nat.instDvd (Int.natAbs (ec99356_1262_1_770 L q j)) (Int.natAbs e)) (ec99356_1262_1_20 (ec99356_1262_1_770 L q j) e) (@Int.natAbs_dvd_natAbs (ec99356_1262_1_770 L q j) e) hd) (@Iff.mpr (@Ne.{1} Nat (Int.natAbs e) ec99356_1262_1_68) (@Ne.{1} Int e (@OfNat.ofNat.{0} Int (nat_lit 0) (@instOfNat (nat_lit 0)))) (@Int.natAbs_ne_zero e) he))) (@And.intro (ec99356_1262_1_40 L (ec99356_1262_1_763 L q j)) (ec99356_1262_1_18 (ec99356_1262_1_763 L q j) (ec99356_1262_1_330 L)) (@Iff.mpr (ec99356_1262_1_40 L (ec99356_1262_1_763 L q j)) (ec99356_1262_1_18 (Real.exp L) (ec99356_1262_1_762 L q j)) (@Real.le_log_iff_exp_le L (ec99356_1262_1_762 L q j) (ec99356_1262_1_764 L q hq' j)) (@LE.le.trans.{0} Real (@PartialOrder.toPreorder.{0} Real ec99356_1262_1_141) (Real.exp L) (@Nat.cast.{0} Real (@AddMonoidWithOne.toNatCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec99356_1262_1_3)))) (ec99356_1262_1_294 L)) (ec99356_1262_1_762 L q j) (@Nat.le_ceil.{0} Real ec99356_1262_1_3 Real.linearOrder ec99356_1262_1_65 (Real.exp L)) (@Iff.mpr (ec99356_1262_1_97 (ec99356_1262_1_143 (ec99356_1262_1_294 L)) (ec99356_1262_1_760 L q j)) (ec99356_1262_1_27 (ec99356_1262_1_294 L) (q j)) (@ec99356_1262_1_320 (ec99356_1262_1_294 L) (q j)) (hlo j)))) (@Iff.mpr (ec99356_1262_1_18 (ec99356_1262_1_763 L q j) (ec99356_1262_1_330 L)) (ec99356_1262_1_18 (ec99356_1262_1_762 L q j) (ec99356_1262_1_341 L)) (@Real.log_le_iff_le_exp (ec99356_1262_1_762 L q j) (ec99356_1262_1_330 L) (ec99356_1262_1_764 L q hq' j)) (@LE.le.trans.{0} Real ec99356_1262_1_30 (ec99356_1262_1_760 L q j) (ec99356_1262_1_387 L) (ec99356_1262_1_341 L) (@Iff.mpr (ec99356_1262_1_97 (ec99356_1262_1_760 L q j) (ec99356_1262_1_387 L)) (ec99356_1262_1_27 (q j) (ec99356_1262_1_344 L)) (@ec99356_1262_1_320 (q j) (ec99356_1262_1_344 L)) (hhi j)) (ec99356_1262_1_653 L hL))))))) heq))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- Supply at least `n` primes with log in `[L, 6L]`. -/
theorem helper_primes {n : ℕ} {e : ℤ} {A L : ℝ} (hL : 10 ≤ L) (he : e ≠ 0)
    (he' : |(e : ℝ)| ≤ exp A)
    (h : n + 2 * A ≤ exp L) :
    ∃ f : Fin n → ℕ, Injective f ∧
      ∀ i, (f i).Prime ∧ (¬ (f i : ℤ) ∣ e) ∧ L ≤ log (f i) ∧ log (f i) ≤ 6 * L := by
  exact (ec99356_1262_1_642 n e L hL (ec99356_1262_1_771 n e A L hL he he' h))

end OAI.NumberTheory.EffectiveVojta.Obstruction.Probe
end


