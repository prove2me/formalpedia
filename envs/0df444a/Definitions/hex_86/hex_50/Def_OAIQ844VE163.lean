-- Prove2me | Definitions.hex_86.hex_50.Def_OAIQ844VE163
-- name    : OAIQ844VE163
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T17:54:29.488219+00:00
-- url     : https://prove2.me/theorems/86509484-f7f6-57e9-bcc4-de4aeab6011e
-- title:
--   Definitions bundle OAIQ844VE163 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 145 declarations of OpenAI's Lean: 88 definitions, 3 inductive types or structures, 1 instance and 53 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.ManySortedModel.modestField`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.smallField`, `OAI.NumberTheory.EffectiveVojta.Transfer.Build.costs`, `OAI.NumberTheory.EffectiveVojta.Transfer.HasLimits`, `OAI.NumberTheory.EffectiveVojta.Transfer.Limit.Jac`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Denominators.expand`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Expansion`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Expansion.budget`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Expansion.coords`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Expansion.factor`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Expansion.wt`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Expansion.z`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Finishing`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.FullBound`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Menu`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Menu.Integral`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Menu.ground`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Named`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Noise`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Truncate.box`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Truncate.expand`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.auxiliaryLaws`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec12662_1503_1_210`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec12662_1503_1_211`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec12662_1503_1_212`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec12662_1503_1_213`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec12662_1503_1_214`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec12662_1503_1_215`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec12662_1503_1_216`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec12662_1503_1_217`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec12662_1503_1_218`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec12662_1503_1_219`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec12662_1503_1_220`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec12662_1503_1_221`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec12662_1503_1_222`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec12662_1503_1_223`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec12662_1503_1_224`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec12662_1503_1_225`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec12662_1503_1_226`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec12662_1503_1_227` and 51 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `EffectiveVojta_ManySortedModel_HeightSubfields`, `EffectiveVojta_ManySortedModel_NumberField`, `EffectiveVojta_Obstruction_ObstructionOfNetworks`, `EffectiveVojta_Transfer_ArithmeticLimit`, `EffectiveVojta_Transfer_ArithmeticLimitData`, `EffectiveVojta_Transfer_AuxiliaryExpansion`, `EffectiveVojta_Transfer_DenominatorClearing`, `EffectiveVojta_Transfer_ExpansionBounds`, `EffectiveVojta_Transfer_FinitePlaceCost`, `EffectiveVojta_Transfer_IndependentPerturbations`, `EffectiveVojta_Transfer_IntegralGainBound`, `EffectiveVojta_Transfer_JacobianGain`, `EffectiveVojta_Transfer_JetInterpretation`, `EffectiveVojta_Transfer_PolynomialFamilies`, `EffectiveVojta_Transfer_RationalJacobian`, `EffectiveVojta_Transfer_RationalJacobianBound`, `EffectiveVojta_Transfer_TransferOfAuxiliaries`, `EffectiveVojta_Transfer_TruncatedPenalty`.
--
--   **Imports.** It imports the published bundle `Def_VojtaEffective`; the bundles `OAIQ844VE125`, `OAIQ844VE127`, `OAIQ844VE139` and `OAIQ844VE140` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE182`, `OAIQ844VE183` and `OAIQ844VE271`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Logic.Denumerable
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Field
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
import Mathlib.Algebra.Field.IsField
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
import Mathlib.Algebra.MvPolynomial.PDeriv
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
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Group.Pointwise.Bounds
import Mathlib.Algebra.Order.Monoid.TypeTags
import Mathlib.Algebra.Order.Pi
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Ring.StandardPart
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Fin
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Algebra.TrivSqZeroExt.Ideal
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
import Mathlib.Analysis.Real.Cardinality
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
import Mathlib.Data.Complex.Basic
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Order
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
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Set.Image
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.FreeGroup.Basic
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
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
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
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.OuterMeasure.OfAddContent
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Discriminant.Different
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
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Filter.Ultrafilter.Defs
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
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.Congruence.Hom
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Ideal.Basic
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Kaehler.Basic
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
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.ValuationSubring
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
import Definitions.hex_a8.hex_3e.Def_VojtaEffective
import Definitions.hex_11.hex_25.Def_OAIQ844VE125
import Definitions.hex_c5.hex_dc.Def_OAIQ844VE127
import Definitions.hex_28.hex_7d.Def_OAIQ844VE139
import Definitions.hex_55.hex_ec.Def_OAIQ844VE140

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ManySortedModel_NumberField
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.pull_zero _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Number field arithmetic in a many-sorted model

The number field laws give a step size at each finite place, a
lattice of finitely supported functions with a monotone linear
functional, the product formula and a ramification estimate.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

universe u
variable {C : Type u} (M : ManySortedModel C)
variable (K : Fam C) [∀ c, Field (K c)] [∀ c, NumberField (K c)]

variable [M.Basic] [M.NumberFieldTheory K]

/-! ## The vector lattice of costs -/

namespace Cost
variable {M K}

instance instIsOrderedModuleR : IsOrderedModule M.R (M.Cost K) :=
  .of_smul_nonneg fun x hx a ha =>
    nonneg_iff.mpr fun v => by
      rw [smul_apply]
      exact mul_nonneg hx (nonneg_iff.mp ha v)

end Cost

/-! ## The mean -/

variable {M K}

/-! ## Logarithms -/

/-! ## Charges -/

lemma hit_nonneg (x : M.ty K) : 0 ≤ M.hit x :=
  Cost.nonneg_iff.mpr fun v => by rw [hit_apply]; exact ite_nonneg le_rfl v.step_nonneg

namespace Place

variable (v : M.Place K)

/-- Strictly less than one log-prime's worth? Then the tame ramification
charge suffices (all steps except the last). -/
lemma logAbs_lt_round (x : M.ty K) (h : M.logAbs x v < v.logP) :
    M.logAbs x v ≤ M.ram K v := by
  rcases le_or_gt (M.logAbs x v) 0 with h' | h'
  · exact h'.trans (Cost.nonneg_iff.mp M.ram_nonneg v)
  have hx : x ≠ 0 := by rintro rfl; simp at h'
  let p : M.ty K := M.ofNat v.prime
  have hp : p ≠ 0 := by
    intro hz
    apply (h'.trans h).ne'
    simpa [show M.ofNat v.prime = (0 : M.ty K) from hz] using v.logAbs_prime
  have hh := v.step_le_abs_logAbs (x * p)
  rw [M.logAbs_mul hx hp, Cost.add_apply, v.logAbs_prime, ← sub_eq_add_neg,
    abs_of_neg (sub_neg.mpr h)] at hh
  have hh := hh (sub_neg.mpr h).ne
  linarith only [hh, M.ram_add_step v]

end Place

lemma hit_le_abs_logAbs (x : M.ty K) : M.hit x ≤ |M.logAbs x| :=
  Cost.le_iff.mpr fun v => by
    rw [hit_apply, Cost.abs_apply]
    split
    · exact abs_nonneg _
    · exact v.step_le_abs_logAbs _ ‹_›

/-! ## Degree and the internal rationals -/

variable [M.NumberFieldTheory .rat] (v : M.Place .rat)

lemma Place.step_rat : v.step = v.logP :=
  v.step_le_logP.antisymm (by simpa [M.degree_rat] using v.logP_le)

end OAI.NumberTheory.EffectiveVojta.ManySortedModel
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ManySortedModel_HeightSubfields
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Subfields defined by height

For `H` positive unlimited, we can take all elements with height
`O(H)`, `o(H)`, or `O(1)`, getting subfields by height inequalities.
These are external in general.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

universe u
variable {C : Type u} (M : ManySortedModel C)
variable (K : Fam C) [∀ c, Field (K c)] [∀ c, NumberField (K c)]
variable [M.Basic] [M.NumberFieldTheory K] {H : M.R}

/-- Height is `o(H)`. -/
def smallField (h : Unlimited H) : Subfield (M.ty K) :=
  M.heightField K (Little H) (Limited.one.little h) Little.add Little.of_le

/-- Height is `O(H)`. -/
def modestField (h : Unlimited H) : Subfield (M.ty K) :=
  M.heightField K (Modest H) (Limited.one.modest h) Modest.add Modest.of_le

end OAI.NumberTheory.EffectiveVojta.ManySortedModel
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ObstructionOfNetworks
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedAddMonoid _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.ABC.Effective.Fold.reduceHom_central _root_.OAI.NumberTheory.ABC.Effective.Fold.reduceHom_reduce _root_.OAI.NumberTheory.ABC.Effective.Fold.reduceHom_simple _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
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

/-- Packets simultaneously suited to transport and decoding. -/
theorem packets (m : Polar.Moments A) (f : Fits P.σ T q) (hq : P.s ^ 3 ≤ q)
    (d : Probes P T) :
    ∃ W : PacketSys (G P.s ℤ), W.Strong P.σ.a q ∧
      ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], w.Certified d p →
        CanDecode P.σ.beta (fun i b => red p (d.probe i b)) P.star
          (W p).π (fun i j mask => (W p).F (mask * central P.s (y w A i j))) := by
  let o (p : ℕ) [Fact p.Prime] := (orbitStatement p P.s).some
  have hs : 2 ≤ P.s := le_trans (by norm_num : 2 ≤ 10 ^ 6) P.s_lo
  choose fr strong using fun (p : ℕ) [Fact p.Prime] =>
    frame_realize p P.s (o p) q P.σ.a hs hq P.σ.a_pos P.σ.a_le
  refine ⟨fun p _ => (fr p).packet, strong, ?_⟩
  filter_upwards [Polar.polar (s := P.s) m (NeZero.pos _) f.two_le_q] with p hp
  intro inst cert
  change CanDecode P.σ.beta (fun i b => (d.probe i b).map Int.cast) P.star
    (testProj p P.s q P.σ.a) (fun i j mask => (fr p).frame (mask * central P.s (y w A i j)))
  intro mask
  obtain ⟨pol⟩ := @hp inst
  rw [Fintype.card_fin] at pol
  have hr := mul_le_mul_of_nonneg_right (Assembly.radius P.s_hi f)
    (by positivity : 0 ≤ (p : ℝ) ^ (P.s - 1))
  obtain ⟨F, hdiff, hid⟩ := reads_certificate pol (by positivity) (by
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right (Assembly.degree f) (by positivity))
    P.star cert (o p) mask
  have ha := P.σ.a_le.trans (by norm_num : (1:ℝ)/4 ≤ 1)
  refine ⟨inflate Subtype.val (Aperture.embed ha) F, ?_⟩
  intro i Q J hJ hQ
  constructor
  · refine (readJets (fr p) P.σ.a_pos.le ha hr (centers P.s A w.z mask i) F _ 0 Q J hJ hQ
      (hdiff i true)).trans ?_
    exact Matrix.kronecker_zero _
  · rintro rfl
    exact readJets (fr p) P.σ.a_pos.le ha hr _ F _ _ Q J hJ hQ hid

/-- Height of a signed encoding. -/
theorem y_bound (signs : ∀ j x, |A j x| = 1) (i j) {h : ℝ}
    (hh : ∀ x, |(w.z i x : ℝ)| ≤ exp h) :
    |(y w A i j : ℝ)| ≤ exp (P.σ.n + h) := by
  have hn : card w.Axis ≤ P.σ.n :=
    w.card_le_Q.trans (Nat.le_of_dvd P.σ.n_pos ((dvd_pow_self _ (by decide)).trans w.n_mult))
  unfold y
  push_cast
  calc
    _ ≤ ∑ x, |(A j x : ℝ) * w.z i x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x : w.Axis, exp h := by
      apply Finset.sum_le_sum
      intro x _
      rw [abs_mul, ← Int.cast_abs, signs, Int.cast_one, one_mul]
      exact hh x
    _ = (card w.Axis : ℝ) * exp h := by simp
    _ ≤ _ := by
      rw [exp_add]
      refine mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hn).trans ?_) (exp_pos _).le
      exact (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)

theorem ec91635_4282_1_43 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_4282_1_18 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_4282_1_18 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_4282_1_18 P) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_4282_1_18 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec91635_4282_1_18 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_4282_1_18 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec91635_4282_1_18 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_4282_1_18 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_4282_1_18 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_4282_1_18 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_4282_1_18 P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_4282_1_18 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec91635_4282_1_18 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_4282_1_18 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec91635_4282_1_18 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_4282_1_18 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_4282_1_18 P) → @LE.le.{0} Real Real.instLE (ec91635_4282_1_18 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_4282_1_18 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_4282_1_18 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_4282_1_18 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_4282_1_18 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_4282_1_18 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_4282_1_18 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_4282_1_18 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_4282_1_18 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec91635_4282_1_18 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

end OAI.NumberTheory.EffectiveVojta.Obstruction
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Transfer_ArithmeticLimitData
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false


/-!
# Arithmetic limit of an internal number field

Places in the many-sorted model give the points of the limiting
measure space.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Transfer

open _root_.MeasureTheory

universe u

variable {C : Type u}
variable {M : ManySortedModel C} [M.Basic]
variable {N : Fam C} [∀ c, Field (N c)] [∀ c, NumberField (N c)] [M.NumberFieldTheory N]
variable {E : Type} [Field E]

namespace Limit

variable {H : M.R} {φ : E →+* M.ty N} (ℓ : Limit H φ)

lemma τ_nonneg (v : ℓ.V) : 0 ≤ ℓ.τ v := by
  rw [← ℓ.τ_eq]
  exact st_nonneg (div_nonneg (ℓ.spot v).logP_nonneg (ℓ.scl_pos v).le)

lemma trivial_rat (v : ℓ.V) (q : ℚ) : ℓ.G.abs v (q : E) ≤ 1 := by
  let := φ.charZero
  apply ℓ.trivial
  rw [map_ratCast]
  exact SubfieldClass.ratCast_mem (M.smallField N ℓ.unlimited) q

variable [M.NumberFieldTheory Fam.rat]

/-- Steps and the globally valued field log-Jacobian inequality over ℚ on a subfield
represented in the internal rationals. We require an auxiliary base
field of small height with the right genericity (preservation of
algebraic independence). -/
def Jac : Prop :=
  ∀ {L : Type} [Field L] [CharZero L] (σ : L →+* E) (ev : L →+* M.Q),
    (∀ x, φ (σ x) = M.ratHom N (ev x)) →
    ∀ {k : Type} [Field k] [CharZero k] [Algebra k L],
    (∀ x, ev (algebraMap k L x) ∈ M.smallField Fam.rat ℓ.unlimited) →
    (∀ {I : Type} (x : I → L), AlgebraicIndependent k x →
      AlgebraicIndependent (M.smallField Fam.rat ℓ.unlimited) (ev ∘ x)) →
    (OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit.restrict ℓ.G σ).Steps ℓ.τ ∧
    (OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit.restrict ℓ.G σ).LogJac ℚ ℓ.τ

end Limit

variable (M N) [M.NumberFieldTheory Fam.rat]

def HasLimits : Prop :=
  ∀ {E : Type} [Field E] [Countable E] (H : M.R) (φ : E →+* M.ty N),
    Unlimited H → (∀ x, Modest H (M.height (φ x))) →
    ∃ ℓ : Limit H φ, ℓ.Jac

end OAI.NumberTheory.EffectiveVojta.Transfer
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Transfer_ArithmeticLimit
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.pull_zero _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Constructing an arithmetic limit

Instantiate `Loeb.Costs` with the normalized mean on an internal number field,
and apply `exists_globallyValuedField`.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Transfer

open ManySortedModel

namespace Build

variable {C : Type*} (M : ManySortedModel C)
variable (N : Fam C) [∀ c, Field (N c)] [∀ c, NumberField (N c)]

variable {M N} [M.Basic] [M.NumberFieldTheory N] [M.Saturated]

variable {H : M.R}

def costs (X : Extra M N) (h : Unlimited H) : Loeb.Costs M.R (M.Cost N) (M.Place N) where
  mean := {
    toFun c := M.mean c / H
    map_add' := by simp [add_div]
    map_smul' := by simp [mul_div_assoc] }
  mean_mono := fun _ _ h' => div_le_div_of_nonneg_right (M.mean_mono h') h.nonneg
  eval v := {
    toFun c := c v
    map_add' := fun _ _ => Cost.add_apply ..
    map_smul' := fun _ _ => Cost.smul_apply .. }
  le := Cost.le_iff
  clip := M.exists_mask
  satCost a r := sat _ (fun _ => X.1 ..)
  satPlace b := sat (fun i v => 0 < b i v) fun i => by
    simpa only [Cost.zero_apply] using M.internal_cost_lt 0 (b i)

lemma exists_limit (X : Extra M N) {E : Type} [Field E] [Countable E]
    (φ : E →+* M.ty N) (h : Unlimited H)
    (hb : ∀ x, Modest H (M.height (φ x))) : Nonempty (Limit H φ) := by
  let L := costs X h
  let c := fun x => M.logAbs (φ x)
  have hm {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) : c (x * y) = c x + c y := by
    simpa only [c, map_mul] using M.logAbs_mul ((map_ne_zero φ).mpr hx) ((map_ne_zero φ).mpr hy)
  have ha {x y : E} (hxy : x + y ≠ 0) (v) :
      c (x + y) v ≤ (c x v ⊔ c y v) + (c 2 v ⊔ 0) := by
    have h' : φ x + φ y ≠ 0 := by rw [← map_add]; exact (map_ne_zero φ).mpr hxy
    rw [sup_comm _ 0]
    simpa only [c, map_add, map_ofNat, Cost.add_apply, Cost.sup_apply, Cost.zero_apply] using
      Cost.le_iff.mp (M.logAbs_add_le h') v
  have prod (x : E) : L.mean (c x) = 0 := by
    change M.mean (M.logAbs (φ x)) / H = 0
    rw [mean_logAbs, zero_div]
  have norm (x : E) : L.mean |c x| = 2 * M.height (φ x) / H :=
    congrArg (· / H) (M.mean_abs_logAbs _)
  have bound (x : E) : Limited (L.mean |c x|) := by
    rw [norm]
    exact ((Limited.ofNat 2).mul_modest (hb x)).limited_div
  have tiny (x : E) (hx : Little H (M.height (φ x))) : Tiny (L.mean |c x|) := by
    rw [norm]
    exact ((Limited.ofNat 2).mul_little hx).tiny_div
  have two : Tiny (L.mean |c 2|) := by
    apply tiny
    rw [map_ofNat]
    exact (M.limited_height_natCast N 2).little h
  obtain ⟨D, G, hμ, ctrl, read, trivial⟩ := L.exists_globallyValuedField (inv_pos.mpr h.pos) h.tiny_inv
    c (by simp [c]) hm (fun _ _ => ha) prod bound two
  -- The log-prime cost, localized to the support
  obtain ⟨f, hf⟩ := X.2
  refine ⟨{
    unlimited := h
    V := D.Spot
    G := G
    spot := fun v => v.place
    scl := D.d
    scl_nonneg := D.nonneg
    scl_pos := fun v => v.pos
    τ := D.read (M.onSupport D.d f)
    τ_meas := D.measurable _
    τ_eq := ?_
    val := fun v x => ⟨v.pos, (ctrl x).modest _ (L.eval_mono _), (read v x).symm⟩
    trivial := fun x hx => trivial x (tiny x hx)
    ctrl := ctrl
    integral := ?_ }⟩
  · intro v
    have he : M.onSupport D.d f v.place = v.place.logP := by
      rw [onSupport_apply, ite_eq_right (show D.d v.place ≠ 0 from v.pos.ne'), hf]
    rw [← he]
    rfl
  · intro x g hx hg
    have he : D.read x = g := funext fun v => (hg v).eq
    rw [← he, hμ]
    exact ⟨D.integrable hx, h.pos, (modest_iff_limited_div h.pos).mpr (D.limited hx),
      (D.integral hx).symm⟩

end Build

end OAI.NumberTheory.EffectiveVojta.Transfer
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Transfer_FinitePlaceCost
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Full finite-place cost

Sum over the coordinates of absolute logs, at finite places only. Identify
the cost appearing in the transferred estimate in terms of the external tuple.
-/

noncomputable section

section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Rational

open ManySortedModel

universe u

variable {C : Type u} {M : ManySortedModel C} [M.Basic] [M.NumberFieldTheory .rat]
variable {I : Type} [Fintype I]

variable (y : I → M.Q) {v : M.Place .rat}

theorem mean_full_le : M.mean (full y) ≤ ∑ i, 2 * M.height (y i) := by
  have h : full y ≤ ∑ i, |M.logAbs (y i)| := Cost.le_iff.mpr fun v => by
    simp only [Cost.sum_apply, Cost.abs_apply]
    by_cases hv : v.IsInf
    · rw [full_inf _ hv]; exact Finset.sum_nonneg fun _ _ => abs_nonneg _
    · exact (full_fin _ hv).le
  simpa only [mean_sum, mean_abs_logAbs] using M.mean_mono h

theorem full_mul_le (z : I → M.Q) (hy : ∀ i, y i ≠ 0) (hz : ∀ i, z i ≠ 0) :
    full (y * z) ≤ full y + full z := Cost.le_iff.mpr fun v => by
  rw [Cost.add_apply]
  by_cases hv : v.IsInf
  · rw [full_inf _ hv, full_inf _ hv, full_inf _ hv, add_zero]
  rw [full_fin _ hv, full_fin _ hv, full_fin _ hv, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by
    rw [Pi.mul_apply, M.logAbs_mul (hy i) (hz i), Cost.add_apply]
    exact abs_add_le _ _

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Transfer_TransferOfAuxiliaries
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedAddMonoid _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transferring the auxiliaries

Denominators, rounding and noise grid.
-/

noncomputable section

section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Rational

universe u

variable {C : Type u}

@[reducible, expose] noncomputable def ec12662_1503_1_210.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_139.{ec_u} C) (ec12662_1503_1_52.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_139.{ec_u} C) (ec12662_1503_1_66.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec12662_1503_1_143.{ec_u} C (ec12662_1503_1_52.{ec_u} C) (ec12662_1503_1_66.{ec_u} C) (ec12662_1503_1_147.{ec_u} C (ec12662_1503_1_96.{ec_u} C) ec12662_1503_1_26 (ec12662_1503_1_185.{ec_u} C))

@[reducible, expose] noncomputable def ec12662_1503_1_211.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_153.{ec_u} C) (ec12662_1503_1_52.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_153.{ec_u} C) (ec12662_1503_1_66.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec12662_1503_1_155.{ec_u} C (ec12662_1503_1_52.{ec_u} C) (ec12662_1503_1_66.{ec_u} C) (ec12662_1503_1_159.{ec_u} C (ec12662_1503_1_96.{ec_u} C) ec12662_1503_1_26 (ec12662_1503_1_185.{ec_u} C))

@[reducible, expose] noncomputable def ec12662_1503_1_212.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_162.{ec_u} C) (ec12662_1503_1_55.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec12662_1503_1_170.{ec_u} C (ec12662_1503_1_55.{ec_u} C) (@ec12662_1503_1_156.{ec_u} C (ec12662_1503_1_55.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.int.{ec_u} C) (ec12662_1503_1_197.{ec_u} C))

@[reducible, expose] noncomputable def ec12662_1503_1_213.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_162.{ec_u} C) (ec12662_1503_1_52.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_162.{ec_u} C) (ec12662_1503_1_66.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec12662_1503_1_168.{ec_u} C (ec12662_1503_1_52.{ec_u} C) (ec12662_1503_1_66.{ec_u} C) (ec12662_1503_1_173.{ec_u} C (ec12662_1503_1_96.{ec_u} C) ec12662_1503_1_26 (ec12662_1503_1_185.{ec_u} C))

@[reducible, expose] noncomputable def ec12662_1503_1_214.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_162.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.int.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec12662_1503_1_178.{ec_u} C (@ec12662_1503_1_156.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.int.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.int.{ec_u} C) (@ec12662_1503_1_149.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.int.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec12662_1503_1_196.{ec_u} C)))

@[reducible, expose] noncomputable def ec12662_1503_1_215.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec12662_1503_1_71.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec12662_1503_1_78.{ec_u} C (ec12662_1503_1_174.{ec_u} C (@ec12662_1503_1_83.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@ec12662_1503_1_83.{ec_u} C (ec12662_1503_1_31.{ec_u} C) (ec12662_1503_1_74.{ec_u} C (ec12662_1503_1_13.{ec_u} C (ec12662_1503_1_31.{ec_u} C)) ec12662_1503_1_30 fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c) ↦ @HMul.hMul.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c) (@instHMul.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c) Rat.instMul) a b) (ec12662_1503_1_150.{ec_u} C)) (ec12662_1503_1_132.{ec_u} C)))

@[reducible, expose] noncomputable def ec12662_1503_1_216.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_139.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec12662_1503_1_169.{ec_u} C (ec12662_1503_1_210.{ec_u} C (@ec12662_1503_1_148.{ec_u} C (ec12662_1503_1_52.{ec_u} C) (ec12662_1503_1_203.{ec_u} C))) (ec12662_1503_1_195.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_217.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec12662_1503_1_2.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec12662_1503_1_51.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec12662_1503_1_54.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec12662_1503_1_76.{ec_u} C (ec12662_1503_1_78.{ec_u} C (ec12662_1503_1_174.{ec_u} C (ec12662_1503_1_150.{ec_u} C))) (ec12662_1503_1_76.{ec_u} C (ec12662_1503_1_200.{ec_u} C) (ec12662_1503_1_215.{ec_u} C))))

@[reducible, expose] noncomputable def ec12662_1503_1_218.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_139.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec12662_1503_1_169.{ec_u} C (ec12662_1503_1_210.{ec_u} C (@ec12662_1503_1_143.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec12662_1503_1_52.{ec_u} C) (ec12662_1503_1_147.{ec_u} C (ec12662_1503_1_67.{ec_u} C) ec12662_1503_1_45 (ec12662_1503_1_56.{ec_u} C)) (@ec12662_1503_1_148.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec12662_1503_1_189.{ec_u} C)))) (ec12662_1503_1_195.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_219.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_153.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec12662_1503_1_183.{ec_u} C (ec12662_1503_1_211.{ec_u} C (@ec12662_1503_1_155.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec12662_1503_1_52.{ec_u} C) (ec12662_1503_1_159.{ec_u} C (ec12662_1503_1_67.{ec_u} C) ec12662_1503_1_45 (ec12662_1503_1_56.{ec_u} C)) (@ec12662_1503_1_158.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec12662_1503_1_151.{ec_u} C)))) (ec12662_1503_1_205.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_220.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_103.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec12662_1503_1_135.{ec_u} C (ec12662_1503_1_136.{ec_u} C (ec12662_1503_1_141.{ec_u} C ec12662_1503_1_29 (ec12662_1503_1_142.{ec_u} C)) (ec12662_1503_1_193.{ec_u} C)) (@ec12662_1503_1_107.{ec_u} C (ec12662_1503_1_55.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@ec12662_1503_1_107.{ec_u} C (ec12662_1503_1_52.{ec_u} C) (ec12662_1503_1_66.{ec_u} C) (ec12662_1503_1_108.{ec_u} C (ec12662_1503_1_96.{ec_u} C) ec12662_1503_1_26 (ec12662_1503_1_185.{ec_u} C)) (@ec12662_1503_1_129.{ec_u} C (ec12662_1503_1_52.{ec_u} C) (ec12662_1503_1_108.{ec_u} C (ec12662_1503_1_67.{ec_u} C) ec12662_1503_1_45 (ec12662_1503_1_56.{ec_u} C)) (ec12662_1503_1_182.{ec_u} C))) (@ec12662_1503_1_111.{ec_u} C (ec12662_1503_1_55.{ec_u} C) (@ec12662_1503_1_95.{ec_u} C (ec12662_1503_1_55.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec12662_1503_1_73.{ec_u} C) (ec12662_1503_1_55.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec12662_1503_1_70.{ec_u} C)))))

@[reducible, expose] noncomputable def ec12662_1503_1_221.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_139.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_139.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec12662_1503_1_152.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) (@ec12662_1503_1_152.{ec_u} C (ec12662_1503_1_27.{ec_u} C) (ec12662_1503_1_147.{ec_u} C (ec12662_1503_1_62.{ec_u} C) ec12662_1503_1_34 fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) ↦ @LE.le.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) Real.instLE a b) (ec12662_1503_1_154.{ec_u} C (ec12662_1503_1_164.{ec_u} C (ec12662_1503_1_172.{ec_u} C ec12662_1503_1_42 (ec12662_1503_1_161.{ec_u} C)) (ec12662_1503_1_218.{ec_u} C)) (ec12662_1503_1_154.{ec_u} C (ec12662_1503_1_147.{ec_u} C (ec12662_1503_1_44.{ec_u} C) ec12662_1503_1_36 (ec12662_1503_1_190.{ec_u} C)) (ec12662_1503_1_218.{ec_u} C))))

@[reducible, expose] noncomputable def ec12662_1503_1_222.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_162.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec12662_1503_1_179.{ec_u} C (ec12662_1503_1_184.{ec_u} C (ec12662_1503_1_186.{ec_u} C ec12662_1503_1_29 (ec12662_1503_1_142.{ec_u} C)) (ec12662_1503_1_187.{ec_u} C (ec12662_1503_1_213.{ec_u} C (ec12662_1503_1_206.{ec_u} C (ec12662_1503_1_176.{ec_u} C (ec12662_1503_1_165.{ec_u} C (ec12662_1503_1_151.{ec_u} C))))) (ec12662_1503_1_212.{ec_u} C))) (ec12662_1503_1_179.{ec_u} C (ec12662_1503_1_184.{ec_u} C (ec12662_1503_1_186.{ec_u} C ec12662_1503_1_30 fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) ↦ @HMul.hMul.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) (@instHMul.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) Real.instMul) a b) (ec12662_1503_1_204.{ec_u} C (ec12662_1503_1_201.{ec_u} C))) (ec12662_1503_1_187.{ec_u} C (ec12662_1503_1_213.{ec_u} C (ec12662_1503_1_206.{ec_u} C (ec12662_1503_1_176.{ec_u} C (ec12662_1503_1_165.{ec_u} C (@ec12662_1503_1_149.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec12662_1503_1_189.{ec_u} C)))))) (ec12662_1503_1_212.{ec_u} C)))

@[reducible, expose] noncomputable def ec12662_1503_1_223.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec12662_1503_1_2.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec12662_1503_1_51.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.ex.{ec_u} C (ec12662_1503_1_54.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec12662_1503_1_79.{ec_u} C (ec12662_1503_1_76.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq.{ec_u} C (ec12662_1503_1_71.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec12662_1503_1_132.{ec_u} C) (ec12662_1503_1_74.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) ec12662_1503_1_39 (ec12662_1503_1_123.{ec_u} C))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.false.{ec_u} C (ec12662_1503_1_71.{ec_u} C))) (ec12662_1503_1_79.{ec_u} C (ec12662_1503_1_200.{ec_u} C) (ec12662_1503_1_79.{ec_u} C (ec12662_1503_1_78.{ec_u} C (@ec12662_1503_1_82.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) (@ec12662_1503_1_82.{ec_u} C (ec12662_1503_1_27.{ec_u} C) (ec12662_1503_1_74.{ec_u} C (ec12662_1503_1_62.{ec_u} C) ec12662_1503_1_34 fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) ↦ @LE.le.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) Real.instLE a b) (ec12662_1503_1_191.{ec_u} C (ec12662_1503_1_132.{ec_u} C))) (ec12662_1503_1_191.{ec_u} C (ec12662_1503_1_150.{ec_u} C)))) (ec12662_1503_1_79.{ec_u} C (ec12662_1503_1_215.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec12662_1503_1_71.{ec_u} C) (ec12662_1503_1_55.{ec_u} C) (ec12662_1503_1_113.{ec_u} C (ec12662_1503_1_113.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth.{ec_u} C (ec12662_1503_1_101.{ec_u} C) (@ec12662_1503_1_138.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) (ec12662_1503_1_115.{ec_u} C (ec12662_1503_1_68.{ec_u} C) ec12662_1503_1_40 fun (x : C) ↦ @OAI.NumberTheory.Transcendence.Arith.Place.IsInf.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) x) Rat.instField Rat.numberField) (ec12662_1503_1_188.{ec_u} C))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.false.{ec_u} C (ec12662_1503_1_101.{ec_u} C))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq.{ec_u} C (ec12662_1503_1_101.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec12662_1503_1_140.{ec_u} C (ec12662_1503_1_208.{ec_u} C (ec12662_1503_1_199.{ec_u} C (ec12662_1503_1_125.{ec_u} C (ec12662_1503_1_106.{ec_u} C (ec12662_1503_1_65.{ec_u} C))))) (ec12662_1503_1_188.{ec_u} C)) (ec12662_1503_1_134.{ec_u} C (ec12662_1503_1_115.{ec_u} C (ec12662_1503_1_44.{ec_u} C) ec12662_1503_1_36 fun (c : C) (a : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) ↦ @Neg.neg.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) Real.instNeg a) (ec12662_1503_1_134.{ec_u} C (@ec12662_1503_1_126.{ec_u} C (ec12662_1503_1_44.{ec_u} C) (ec12662_1503_1_115.{ec_u} C (ec12662_1503_1_63.{ec_u} C) ec12662_1503_1_42 fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) ↦ @Max.max.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) Real.instMax a b) (ec12662_1503_1_140.{ec_u} C (ec12662_1503_1_208.{ec_u} C (ec12662_1503_1_199.{ec_u} C (ec12662_1503_1_125.{ec_u} C (ec12662_1503_1_106.{ec_u} C (ec12662_1503_1_93.{ec_u} C))))) (ec12662_1503_1_188.{ec_u} C))) (ec12662_1503_1_115.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) ec12662_1503_1_39 (ec12662_1503_1_75.{ec_u} C))))))))))))

@[reducible, expose] noncomputable def ec12662_1503_1_224.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec12662_1503_1_2.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.ex.{ec_u} C (ec12662_1503_1_2.{ec_u} C) (ec12662_1503_1_55.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.and.{ec_u} C (ec12662_1503_1_73.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.imp.{ec_u} C (ec12662_1503_1_73.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth.{ec_u} C (ec12662_1503_1_73.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec12662_1503_1_73.{ec_u} C) (ec12662_1503_1_55.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{ec_u} C (ec12662_1503_1_73.{ec_u} C) (ec12662_1503_1_68.{ec_u} C) ec12662_1503_1_40 fun (x : C) ↦ @OAI.NumberTheory.Transcendence.Arith.Place.IsInf.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) x) Rat.instField Rat.numberField) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{ec_u} C (ec12662_1503_1_73.{ec_u} C) (ec12662_1503_1_55.{ec_u} C) (ec12662_1503_1_70.{ec_u} C)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.false.{ec_u} C (ec12662_1503_1_73.{ec_u} C))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec12662_1503_1_73.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.imp.{ec_u} C (ec12662_1503_1_90.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth.{ec_u} C (ec12662_1503_1_90.{ec_u} C) (@ec12662_1503_1_99.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) (@ec12662_1503_1_99.{ec_u} C (ec12662_1503_1_27.{ec_u} C) (ec12662_1503_1_94.{ec_u} C (ec12662_1503_1_62.{ec_u} C) ec12662_1503_1_34 fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) ↦ @LE.le.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) Real.instLE a b) (ec12662_1503_1_94.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) ec12662_1503_1_39 (ec12662_1503_1_75.{ec_u} C))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{ec_u} C (ec12662_1503_1_90.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec12662_1503_1_86.{ec_u} C)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.ex.{ec_u} C (ec12662_1503_1_90.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec12662_1503_1_117.{ec_u} C (ec12662_1503_1_120.{ec_u} C (@ec12662_1503_1_129.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) (ec12662_1503_1_108.{ec_u} C (ec12662_1503_1_35.{ec_u} C) ec12662_1503_1_38 fun (x : C) ↦ OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.Whole) (ec12662_1503_1_182.{ec_u} C))) (ec12662_1503_1_117.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.imp.{ec_u} C (ec12662_1503_1_103.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq.{ec_u} C (ec12662_1503_1_103.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec12662_1503_1_182.{ec_u} C) (ec12662_1503_1_108.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) ec12662_1503_1_39 (ec12662_1503_1_123.{ec_u} C))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.false.{ec_u} C (ec12662_1503_1_103.{ec_u} C))) (ec12662_1503_1_117.{ec_u} C (ec12662_1503_1_120.{ec_u} C (ec12662_1503_1_133.{ec_u} C (ec12662_1503_1_202.{ec_u} C (@ec12662_1503_1_129.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec12662_1503_1_108.{ec_u} C (ec12662_1503_1_32.{ec_u} C) ec12662_1503_1_37 (ec12662_1503_1_85.{ec_u} C)) (ec12662_1503_1_182.{ec_u} C))) (ec12662_1503_1_193.{ec_u} C))) (ec12662_1503_1_120.{ec_u} C (ec12662_1503_1_133.{ec_u} C (ec12662_1503_1_202.{ec_u} C (ec12662_1503_1_135.{ec_u} C (ec12662_1503_1_136.{ec_u} C (ec12662_1503_1_141.{ec_u} C ec12662_1503_1_42 (ec12662_1503_1_161.{ec_u} C)) (ec12662_1503_1_220.{ec_u} C)) (ec12662_1503_1_135.{ec_u} C (ec12662_1503_1_108.{ec_u} C (ec12662_1503_1_44.{ec_u} C) ec12662_1503_1_36 (ec12662_1503_1_190.{ec_u} C)) (ec12662_1503_1_220.{ec_u} C)))) (ec12662_1503_1_108.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) ec12662_1503_1_28 fun (c : C) ↦ @OfNat.ofNat.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) (nat_lit 1) (@One.toOfNat1.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) Real.instOne)))))))))))

@[reducible, expose] noncomputable def ec12662_1503_1_225.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec12662_1503_1_139.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec12662_1503_1_146.{ec_u} C (ec12662_1503_1_144.{ec_u} C (ec12662_1503_1_221.{ec_u} C (ec12662_1503_1_154.{ec_u} C (ec12662_1503_1_164.{ec_u} C (ec12662_1503_1_172.{ec_u} C ec12662_1503_1_29 (ec12662_1503_1_142.{ec_u} C)) (ec12662_1503_1_169.{ec_u} C (ec12662_1503_1_147.{ec_u} C (ec12662_1503_1_66.{ec_u} C) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 161775231832732435215261530) (instOfNatNat (nat_lit 161775231832732435215261530)))) fun (x : C) ↦ @OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.step (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) x) Rat.instField Rat.numberField) (ec12662_1503_1_195.{ec_u} C))) (ec12662_1503_1_154.{ec_u} C (ec12662_1503_1_164.{ec_u} C (ec12662_1503_1_172.{ec_u} C ec12662_1503_1_33 (ec12662_1503_1_157.{ec_u} C)) (ec12662_1503_1_216.{ec_u} C)) (@ec12662_1503_1_143.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.int.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec12662_1503_1_147.{ec_u} C (ec12662_1503_1_25.{ec_u} C) ec12662_1503_1_43 (ec12662_1503_1_59.{ec_u} C)) (@ec12662_1503_1_148.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.int.{ec_u} C) (ec12662_1503_1_196.{ec_u} C))))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec12662_1503_1_139.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.imp.{ec_u} C (ec12662_1503_1_153.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth.{ec_u} C (ec12662_1503_1_153.{ec_u} C) (@ec12662_1503_1_160.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) (@ec12662_1503_1_160.{ec_u} C (ec12662_1503_1_27.{ec_u} C) (ec12662_1503_1_159.{ec_u} C (ec12662_1503_1_62.{ec_u} C) ec12662_1503_1_34 fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) ↦ @LE.le.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) Real.instLE a b) (ec12662_1503_1_166.{ec_u} C (@ec12662_1503_1_160.{ec_u} C (ec12662_1503_1_44.{ec_u} C) (ec12662_1503_1_159.{ec_u} C (ec12662_1503_1_63.{ec_u} C) ec12662_1503_1_42 (ec12662_1503_1_161.{ec_u} C)) (ec12662_1503_1_219.{ec_u} C)) (ec12662_1503_1_166.{ec_u} C (ec12662_1503_1_159.{ec_u} C (ec12662_1503_1_44.{ec_u} C) ec12662_1503_1_36 (ec12662_1503_1_190.{ec_u} C)) (ec12662_1503_1_219.{ec_u} C)))) (ec12662_1503_1_183.{ec_u} C (ec12662_1503_1_211.{ec_u} C (@ec12662_1503_1_158.{ec_u} C (ec12662_1503_1_52.{ec_u} C) (ec12662_1503_1_209.{ec_u} C))) (ec12662_1503_1_205.{ec_u} C)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.ex.{ec_u} C (ec12662_1503_1_153.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.int.{ec_u} C) (ec12662_1503_1_167.{ec_u} C (ec12662_1503_1_171.{ec_u} C (ec12662_1503_1_180.{ec_u} C (ec12662_1503_1_207.{ec_u} C (@ec12662_1503_1_175.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.int.{ec_u} C) (ec12662_1503_1_173.{ec_u} C (ec12662_1503_1_10.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.int.{ec_u} C)) ec12662_1503_1_36 fun (c : C) (a : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.int.{ec_u} C) c) ↦ @Neg.neg.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.int.{ec_u} C) c) Int.instNegInt a) (ec12662_1503_1_214.{ec_u} C))) (ec12662_1503_1_201.{ec_u} C))) (ec12662_1503_1_167.{ec_u} C (ec12662_1503_1_171.{ec_u} C (ec12662_1503_1_180.{ec_u} C (ec12662_1503_1_207.{ec_u} C (ec12662_1503_1_201.{ec_u} C)) (ec12662_1503_1_214.{ec_u} C))) (ec12662_1503_1_171.{ec_u} C (@ec12662_1503_1_177.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) (@ec12662_1503_1_177.{ec_u} C (ec12662_1503_1_27.{ec_u} C) (ec12662_1503_1_173.{ec_u} C (ec12662_1503_1_62.{ec_u} C) ec12662_1503_1_34 fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) ↦ @LE.le.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) Real.instLE a b) (ec12662_1503_1_179.{ec_u} C (ec12662_1503_1_184.{ec_u} C (ec12662_1503_1_186.{ec_u} C ec12662_1503_1_42 (ec12662_1503_1_161.{ec_u} C)) (ec12662_1503_1_222.{ec_u} C)) (ec12662_1503_1_179.{ec_u} C (ec12662_1503_1_173.{ec_u} C (ec12662_1503_1_44.{ec_u} C) ec12662_1503_1_36 (ec12662_1503_1_190.{ec_u} C)) (ec12662_1503_1_222.{ec_u} C)))) (ec12662_1503_1_179.{ec_u} C (ec12662_1503_1_184.{ec_u} C (ec12662_1503_1_186.{ec_u} C ec12662_1503_1_33 (ec12662_1503_1_157.{ec_u} C)) (ec12662_1503_1_187.{ec_u} C (ec12662_1503_1_213.{ec_u} C (@ec12662_1503_1_170.{ec_u} C (ec12662_1503_1_52.{ec_u} C) (@ec12662_1503_1_156.{ec_u} C (ec12662_1503_1_52.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.int.{ec_u} C) (ec12662_1503_1_209.{ec_u} C)))) (ec12662_1503_1_212.{ec_u} C))) (ec12662_1503_1_204.{ec_u} C (ec12662_1503_1_214.{ec_u} C))))))))))

@[reducible, expose] noncomputable def ec12662_1503_1_226.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec12662_1503_1_139.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec12662_1503_1_146.{ec_u} C (ec12662_1503_1_144.{ec_u} C (ec12662_1503_1_221.{ec_u} C (ec12662_1503_1_216.{ec_u} C))) (ec12662_1503_1_225.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_227.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec12662_1503_1_139.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec12662_1503_1_145.{ec_u} C (ec12662_1503_1_145.{ec_u} C (ec12662_1503_1_144.{ec_u} C (@ec12662_1503_1_163.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) (ec12662_1503_1_147.{ec_u} C (ec12662_1503_1_68.{ec_u} C) ec12662_1503_1_40 fun (x : C) ↦ @OAI.NumberTheory.Transcendence.Arith.Place.IsInf.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) x) Rat.instField Rat.numberField) (ec12662_1503_1_195.{ec_u} C))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.false.{ec_u} C (ec12662_1503_1_139.{ec_u} C))) (ec12662_1503_1_226.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_228.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec12662_1503_1_104.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec12662_1503_1_104.{ec_u} C) (ec12662_1503_1_55.{ec_u} C) (ec12662_1503_1_227.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_229.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec12662_1503_1_104.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec12662_1503_1_114.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth.{ec_u} C (ec12662_1503_1_104.{ec_u} C) (@ec12662_1503_1_127.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) (@ec12662_1503_1_127.{ec_u} C (ec12662_1503_1_27.{ec_u} C) (ec12662_1503_1_116.{ec_u} C (ec12662_1503_1_62.{ec_u} C) ec12662_1503_1_34 fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) ↦ @LE.le.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) Real.instLE a b) (@ec12662_1503_1_110.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec12662_1503_1_116.{ec_u} C (ec12662_1503_1_32.{ec_u} C) ec12662_1503_1_37 (ec12662_1503_1_85.{ec_u} C)) (ec12662_1503_1_181.{ec_u} C))) (@ec12662_1503_1_110.{ec_u} C (ec12662_1503_1_52.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec12662_1503_1_116.{ec_u} C (ec12662_1503_1_58.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 161775225832663434959261219) (instOfNatNat (nat_lit 161775225832663434959261219)))) fun (x : C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.RealWorld.mean (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) x) Rat.instField Rat.numberField) (@ec12662_1503_1_109.{ec_u} C (ec12662_1503_1_52.{ec_u} C) (ec12662_1503_1_192.{ec_u} C))))) (ec12662_1503_1_228.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_230.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec12662_1503_1_104.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec12662_1503_1_114.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.imp.{ec_u} C (ec12662_1503_1_104.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq.{ec_u} C (ec12662_1503_1_104.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec12662_1503_1_181.{ec_u} C) (ec12662_1503_1_116.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) ec12662_1503_1_39 (ec12662_1503_1_123.{ec_u} C))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.false.{ec_u} C (ec12662_1503_1_104.{ec_u} C))) (ec12662_1503_1_229.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_231.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec12662_1503_1_89.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.ex.{ec_u} C (ec12662_1503_1_89.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec12662_1503_1_230.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_232.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec12662_1503_1_89.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.imp.{ec_u} C (ec12662_1503_1_89.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth.{ec_u} C (ec12662_1503_1_89.{ec_u} C) (@ec12662_1503_1_98.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) (@ec12662_1503_1_98.{ec_u} C (ec12662_1503_1_46.{ec_u} C) (ec12662_1503_1_91.{ec_u} C (ec12662_1503_1_61.{ec_u} C) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000114000449) (instOfNatNat (nat_lit 1000114000449)))) fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.int.{ec_u} C) c) ↦ @LT.lt.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.int.{ec_u} C) c) Int.instLTInt a b) (ec12662_1503_1_91.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.int.{ec_u} C) ec12662_1503_1_39 fun (c : C) ↦ @OfNat.ofNat.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.int.{ec_u} C) c) (nat_lit 0) (@Zero.toOfNat0.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.int.{ec_u} C) c) (@MulZeroClass.toZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.int.{ec_u} C) c) (@instMulZeroClassOfSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.int.{ec_u} C) c) Int.instSemiring))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{ec_u} C (ec12662_1503_1_89.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.int.{ec_u} C) (ec12662_1503_1_88.{ec_u} C)))) (ec12662_1503_1_231.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_233.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec12662_1503_1_72.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec12662_1503_1_81.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.int.{ec_u} C) (ec12662_1503_1_232.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_234.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec12662_1503_1_72.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.imp.{ec_u} C (ec12662_1503_1_72.{ec_u} C) (@ec12662_1503_1_81.{ec_u} C (ec12662_1503_1_55.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth.{ec_u} C (ec12662_1503_1_105.{ec_u} C) (@ec12662_1503_1_131.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) (@ec12662_1503_1_131.{ec_u} C (ec12662_1503_1_27.{ec_u} C) (ec12662_1503_1_121.{ec_u} C (ec12662_1503_1_62.{ec_u} C) ec12662_1503_1_34 fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) ↦ @LE.le.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) Real.instLE a b) (ec12662_1503_1_121.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) ec12662_1503_1_39 (ec12662_1503_1_75.{ec_u} C))) (@ec12662_1503_1_124.{ec_u} C (ec12662_1503_1_55.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@ec12662_1503_1_124.{ec_u} C (ec12662_1503_1_52.{ec_u} C) (ec12662_1503_1_66.{ec_u} C) (ec12662_1503_1_121.{ec_u} C (ec12662_1503_1_96.{ec_u} C) ec12662_1503_1_26 (ec12662_1503_1_185.{ec_u} C)) (@ec12662_1503_1_122.{ec_u} C (ec12662_1503_1_52.{ec_u} C) (@ec12662_1503_1_102.{ec_u} C (ec12662_1503_1_55.{ec_u} C) (ec12662_1503_1_69.{ec_u} C)))) (@ec12662_1503_1_122.{ec_u} C (ec12662_1503_1_55.{ec_u} C) (@ec12662_1503_1_80.{ec_u} C (ec12662_1503_1_55.{ec_u} C))))))) (ec12662_1503_1_233.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_235.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec12662_1503_1_2.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec12662_1503_1_23.{ec_u} C (ec12662_1503_1_52.{ec_u} C) (ec12662_1503_1_234.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_236.{ec_u} :
    (C : Type ec_u) → (∀ (c : C), @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_235.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.std.{ec_u} C c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_235.{ec_u} C)) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer.{ec_u} C (ec12662_1503_1_235.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_237.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_235.{ec_u} C)) :=
  fun (C : Type ec_u) ↦ ec12662_1503_1_236.{ec_u} C fun (c : C) ↦ OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.rounding

@[reducible, expose] noncomputable def ec12662_1503_1_238.{ec_u} :
    (C : Type ec_u) → {Q : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C → Prop} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_235.{ec_u} C)) → (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_235.{ec_u} C) M → Q M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C Q :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_235.{ec_u} C))

@[reducible, expose] noncomputable def ec12662_1503_1_239.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_235.{ec_u} C)) → (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_235.{ec_u} C) M → @OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_224.{ec_u} C)) (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M], @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.AuxiliaryLaws.{ec_u} C M inst) M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_224.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M], @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.AuxiliaryLaws.{ec_u} C M inst) :=
  fun (C : Type ec_u) ↦ @ec12662_1503_1_238.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_224.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M], @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.AuxiliaryLaws.{ec_u} C M inst)

@[reducible, expose] noncomputable def ec12662_1503_1_240.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_223.{ec_u} C)) → (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_223.{ec_u} C) M → @OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_235.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_224.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M], @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.AuxiliaryLaws.{ec_u} C M inst) M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_235.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_224.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M], @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.AuxiliaryLaws.{ec_u} C M inst)) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_223.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_235.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_224.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M], @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.AuxiliaryLaws.{ec_u} C M inst))

@[reducible, expose] noncomputable def ec12662_1503_1_241.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_217.{ec_u} C)) → (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_217.{ec_u} C) M → @OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_223.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_235.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_224.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M], @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.AuxiliaryLaws.{ec_u} C M inst)) M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_223.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_235.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_224.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M], @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.AuxiliaryLaws.{ec_u} C M inst))) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_217.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_223.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_235.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_224.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M], @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.AuxiliaryLaws.{ec_u} C M inst)))

@[reducible, expose] noncomputable def ec12662_1503_1_242.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_198.{ec_u} C)) → (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_198.{ec_u} C) M → @OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_217.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_223.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_235.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_224.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M], @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.AuxiliaryLaws.{ec_u} C M inst))) M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_217.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_223.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_235.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_224.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M], @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.AuxiliaryLaws.{ec_u} C M inst)))) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_198.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_217.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_223.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_235.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_224.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M], @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.AuxiliaryLaws.{ec_u} C M inst))))

@[reducible, expose] noncomputable def ec12662_1503_1_243.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_194.{ec_u} C)) → (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_194.{ec_u} C) M → @OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_198.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_217.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_223.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_235.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_224.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M], @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.AuxiliaryLaws.{ec_u} C M inst)))) M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_198.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_217.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_223.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_235.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_224.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M], @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.AuxiliaryLaws.{ec_u} C M inst))))) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_194.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_198.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_217.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_223.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_235.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_224.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M], @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.AuxiliaryLaws.{ec_u} C M inst)))))

@[reducible, expose] noncomputable def ec12662_1503_1_244.{ec_u} :
    (C : Type ec_u) → (∀ (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C), @OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_194.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_198.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_217.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_223.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_235.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_224.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M], @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.AuxiliaryLaws.{ec_u} C M inst))))) M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_194.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_198.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_217.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_223.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_235.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_224.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M], @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.AuxiliaryLaws.{ec_u} C M inst)))))) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.of_forall.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_194.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_198.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_217.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_223.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_235.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_224.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M], @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.AuxiliaryLaws.{ec_u} C M inst))))))

theorem ec12662_1503_1_245.{ec_u} :
    ∀ (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C), @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_194.{ec_u} C) M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_198.{ec_u} C) M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_217.{ec_u} C) M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_223.{ec_u} C) M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_235.{ec_u} C) M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_224.{ec_u} C) M → ∀ (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M), @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.AuxiliaryLaws.{ec_u} C M inst :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (ticket : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_194.{ec_u} C) M) (ticket_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_198.{ec_u} C) M) (ticket_2 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_217.{ec_u} C) M) (ticket_3 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_223.{ec_u} C) M) (ticket_4 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_235.{ec_u} C) M) (ticket_5 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_224.{ec_u} C) M) [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.AuxiliaryLaws.mk.{ec_u} C M inst ticket ticket_1 ((no_implicit_lambda% ticket_2)) ticket_3 ticket_4 ticket_5

@[reducible, expose] noncomputable def ec12662_1503_1_246.{ec_u} :
    (C : Type ec_u) → (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_198.{ec_u} C) M → @OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_217.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_223.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_235.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_224.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M], @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.AuxiliaryLaws.{ec_u} C M inst))) M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_217.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_223.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_235.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_224.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M], @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.AuxiliaryLaws.{ec_u} C M inst)))) :=
  fun (C : Type ec_u) ↦ ec12662_1503_1_242.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer.{ec_u} C (ec12662_1503_1_198.{ec_u} C) fun (c : C) ↦ @Exists.intro.{1} Int (fun (z : Int) ↦ @Eq.{1} Rat (ec12662_1503_1_1 z) (@OfNat.ofNat.{0} Rat (nat_lit 1) (@One.toOfNat1.{0} Rat (@AddMonoidWithOne.toOne.{0} Rat (@AddGroupWithOne.toAddMonoidWithOne.{0} Rat ec12662_1503_1_21))))) (@OfNat.ofNat.{0} Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@Int.cast_one.{0} Rat ec12662_1503_1_21))

@[reducible, expose] noncomputable def ec12662_1503_1_247.{ec_u} :
    (C : Type ec_u) → (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_194.{ec_u} C) M → @OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_198.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_217.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_223.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_235.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_224.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M], @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.AuxiliaryLaws.{ec_u} C M inst)))) M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_198.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_217.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_223.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_235.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_224.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M], @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.AuxiliaryLaws.{ec_u} C M inst))))) :=
  fun (C : Type ec_u) ↦ ec12662_1503_1_243.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer.{ec_u} C (ec12662_1503_1_194.{ec_u} C) fun (c : C) ↦ @Exists.intro.{1} Int (fun (z : Int) ↦ @Eq.{1} Rat (ec12662_1503_1_1 z) ec12662_1503_1_57) (@OfNat.ofNat.{0} Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@Int.cast_zero.{0} Rat ec12662_1503_1_21))

@[reducible, expose] noncomputable def ec12662_1503_1_248 :
    Int → Rat → Rat :=
  fun (a : Int) ↦ ec12662_1503_1_50 (ec12662_1503_1_1 a)

@[reducible, expose] noncomputable def ec12662_1503_1_249.{ec_u} :
    (C : Type ec_u) → (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_217.{ec_u} C) M → @OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_223.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_235.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_224.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M], @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.AuxiliaryLaws.{ec_u} C M inst)) M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_223.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_235.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_224.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M], @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.AuxiliaryLaws.{ec_u} C M inst))) :=
  fun (C : Type ec_u) ↦ ec12662_1503_1_241.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer.{ec_u} C (ec12662_1503_1_217.{ec_u} C) fun (c : C) {x y : Rat} (a : OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.Whole x) ↦ @Exists.casesOn.{1} Int (fun (z : Int) ↦ @Eq.{1} Rat (ec12662_1503_1_1 z) x) (fun (x_1 : OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.Whole x) ↦ OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.Whole y → OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.Whole (ec12662_1503_1_50 x y)) a fun (a : Int) (h : @Eq.{1} Rat (ec12662_1503_1_1 a) x) ↦ @Eq.ndrec.{0, 1} Rat (ec12662_1503_1_1 a) (fun {x : Rat} ↦ OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.Whole y → OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.Whole (ec12662_1503_1_50 x y)) (fun (a_1 : OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.Whole y) ↦ @Exists.casesOn.{1} Int (fun (z : Int) ↦ @Eq.{1} Rat (ec12662_1503_1_1 z) y) (fun (x : OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.Whole y) ↦ OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.Whole (ec12662_1503_1_248 a y)) a_1 fun (b : Int) (h : @Eq.{1} Rat (ec12662_1503_1_1 b) y) ↦ @Eq.ndrec.{0, 1} Rat (ec12662_1503_1_1 b) (fun {y : Rat} ↦ OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.Whole (ec12662_1503_1_248 a y)) (@Exists.intro.{1} Int (fun (z : Int) ↦ @Eq.{1} Rat (ec12662_1503_1_1 z) (ec12662_1503_1_248 a (ec12662_1503_1_1 b))) (@HMul.hMul.{0, 0, 0} Int Int Int (@instHMul.{0} Int Int.instMul) a b) (@Int.cast_mul.{0} Rat (@NonAssocCommRing.toNonAssocRing.{0} Rat (@CommRing.toNonAssocCommRing.{0} Rat Rat.commRing)) a b)) y h) x h)

@[reducible, expose] noncomputable def ec12662_1503_1_250 :
    Rat → @OAI.NumberTheory.Transcendence.Arith.Place.{0} Rat Rat.instField → Real :=
  fun (x : Rat) ↦ ec12662_1503_1_87 (ec12662_1503_1_12 x)

@[reducible, expose] noncomputable def ec12662_1503_1_251.{ec_u} :
    (C : Type ec_u) → C → Rat → Real :=
  fun (C : Type ec_u) (c : C) ↦ ec12662_1503_1_3 (ec12662_1503_1_53.{ec_u} C c)

@[reducible, expose] noncomputable def ec12662_1503_1_252.{ec_u} :
    (C : Type ec_u) → C → Rat → Real :=
  fun (C : Type ec_u) (c : C) (x : Rat) ↦ ec12662_1503_1_251.{ec_u} C c x

@[reducible, expose] noncomputable def ec12662_1503_1_253.{ec_u} :
    (C : Type ec_u) → C → Rat → Real :=
  fun (C : Type ec_u) (c : C) ↦ ec12662_1503_1_251.{ec_u} C c

@[reducible, expose] noncomputable def ec12662_1503_1_254 :
    Rat → Rat → Rat :=
  fun (x r : Rat) ↦ ec12662_1503_1_50 x r

@[reducible, expose] noncomputable def ec12662_1503_1_255 :
    Rat → @OAI.NumberTheory.Transcendence.Arith.Place.{0} Rat Rat.instField → Real :=
  fun (r : Rat) ↦ ec12662_1503_1_87 (ec12662_1503_1_12 r)

@[reducible, expose] noncomputable def ec12662_1503_1_256.{ec_u} :
    (C : Type ec_u) → C → Rat → Real :=
  fun (C : Type ec_u) (c : C) (x : Rat) ↦ ec12662_1503_1_252.{ec_u} C c x

@[reducible, expose] noncomputable def ec12662_1503_1_257 :
    Rat → Rat → Rat :=
  fun (x r : Rat) ↦ ec12662_1503_1_254 x r

@[reducible, expose] noncomputable def ec12662_1503_1_258.{ec_u} :
    (C : Type ec_u) → C → Rat → Real :=
  fun (C : Type ec_u) (c : C) ↦ ec12662_1503_1_253.{ec_u} C c

@[reducible, expose] noncomputable def ec12662_1503_1_259.{ec_u} :
    (C : Type ec_u) → C → Rat → Real :=
  fun (C : Type ec_u) (c : C) (x : Rat) ↦ ec12662_1503_1_256.{ec_u} C c x

@[reducible, expose] noncomputable def ec12662_1503_1_260.{ec_u} :
    (C : Type ec_u) → C → Rat → Real :=
  fun (C : Type ec_u) (c : C) ↦ ec12662_1503_1_258.{ec_u} C c

@[reducible, expose] noncomputable def ec12662_1503_1_261 :
    Rat → Rat → Rat :=
  fun (x r : Rat) ↦ ec12662_1503_1_257 x r

@[reducible, expose] noncomputable def ec12662_1503_1_262.{ec_u} :
    (C : Type ec_u) → C → Rat → Real :=
  fun (C : Type ec_u) (c : C) (x : Rat) ↦ ec12662_1503_1_259.{ec_u} C c x

@[reducible, expose] noncomputable def ec12662_1503_1_263 :
    Rat → Rat → Rat :=
  fun (x r : Rat) ↦ ec12662_1503_1_261 x r

@[reducible, expose] noncomputable def ec12662_1503_1_264.{ec_u} :
    (C : Type ec_u) → C → Rat → Real :=
  fun (C : Type ec_u) (c : C) ↦ ec12662_1503_1_260.{ec_u} C c

@[reducible, expose] noncomputable def ec12662_1503_1_265.{ec_u} :
    (C : Type ec_u) → C → Rat → Real :=
  fun (C : Type ec_u) (c : C) (x : Rat) ↦ ec12662_1503_1_262.{ec_u} C c x

@[reducible, expose] noncomputable def ec12662_1503_1_266 :
    Rat → Rat → Rat :=
  fun (x r : Rat) ↦ ec12662_1503_1_263 x r

@[reducible, expose] noncomputable def ec12662_1503_1_267.{ec_u} :
    (C : Type ec_u) → C → Rat → Real :=
  fun (C : Type ec_u) (c : C) ↦ ec12662_1503_1_264.{ec_u} C c

@[reducible, expose] noncomputable def ec12662_1503_1_268.{ec_u} :
    (C : Type ec_u) → C → Rat → Real :=
  fun (C : Type ec_u) (c : C) (x : Rat) ↦ ec12662_1503_1_265.{ec_u} C c x

@[reducible, expose] noncomputable def ec12662_1503_1_269.{ec_u} :
    (C : Type ec_u) → (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_223.{ec_u} C) M → @OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_235.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_224.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M], @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.AuxiliaryLaws.{ec_u} C M inst) M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_235.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_224.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M], @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.AuxiliaryLaws.{ec_u} C M inst)) :=
  fun (C : Type ec_u) ↦ ec12662_1503_1_240.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer.{ec_u} C (ec12662_1503_1_223.{ec_u} C) fun (c : C) (x : Rat) ↦ @Exists.casesOn.{1} Rat (fun (r : Rat) ↦ And (@Ne.{1} Rat r ec12662_1503_1_20) (And (@IsIntegral.{0, 0} Int Rat Int.instCommRing ec12662_1503_1_0 ec12662_1503_1_15 r) (And (@LE.le.{0} Real Real.instLE (ec12662_1503_1_14 r) (ec12662_1503_1_14 x)) (And (@IsIntegral.{0, 0} Int Rat Int.instCommRing ec12662_1503_1_0 ec12662_1503_1_15 (ec12662_1503_1_50 x r)) (∀ (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} Rat Rat.instField), @Eq.{1} Real (OAI.NumberTheory.Vojta.Geometry.Boundary.logv (@OAI.NumberTheory.Transcendence.Arith.Place.fin.{0} Rat Rat.instField v) r) (ec12662_1503_1_9 (ec12662_1503_1_5 (OAI.NumberTheory.Vojta.Geometry.Boundary.logv (@OAI.NumberTheory.Transcendence.Arith.Place.fin.{0} Rat Rat.instField v) x) ec12662_1503_1_41))))))) (fun (x_1 : @Exists.{1} Rat fun (r : Rat) ↦ And (@Ne.{1} Rat r ec12662_1503_1_20) (And (@IsIntegral.{0, 0} Int Rat Int.instCommRing ec12662_1503_1_0 ec12662_1503_1_15 r) (And (@LE.le.{0} Real Real.instLE (ec12662_1503_1_14 r) (ec12662_1503_1_14 x)) (And (@IsIntegral.{0, 0} Int Rat Int.instCommRing ec12662_1503_1_0 ec12662_1503_1_15 (ec12662_1503_1_50 x r)) (∀ (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} Rat Rat.instField), @Eq.{1} Real (OAI.NumberTheory.Vojta.Geometry.Boundary.logv (@OAI.NumberTheory.Transcendence.Arith.Place.fin.{0} Rat Rat.instField v) r) (ec12662_1503_1_9 (ec12662_1503_1_5 (OAI.NumberTheory.Vojta.Geometry.Boundary.logv (@OAI.NumberTheory.Transcendence.Arith.Place.fin.{0} Rat Rat.instField v) x) ec12662_1503_1_41))))))) ↦ @Exists.{1} Rat fun (r : Rat) ↦ And (@Ne.{1} Rat r ec12662_1503_1_57) (And (OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.Whole r) (And (@LE.le.{0} Real Real.instLE (ec12662_1503_1_251.{ec_u} C c r) (ec12662_1503_1_252.{ec_u} C c x)) (And (OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.Whole (ec12662_1503_1_50 x r)) (∀ (v : @OAI.NumberTheory.Transcendence.Arith.Place.{0} Rat Rat.instField), Not (@OAI.NumberTheory.Transcendence.Arith.Place.IsInf.{0} Rat Rat.instField Rat.numberField v) → @Eq.{1} Real (ec12662_1503_1_87 (ec12662_1503_1_12 r) v) (ec12662_1503_1_9 (ec12662_1503_1_5 (ec12662_1503_1_250 x v) ec12662_1503_1_41))))))) (OAI.NumberTheory.Vojta.Geometry.Boundary.exists_den x) fun (r : Rat) (h : And (@Ne.{1} Rat r ec12662_1503_1_20) (And (@IsIntegral.{0, 0} Int Rat Int.instCommRing ec12662_1503_1_0 ec12662_1503_1_15 r) (And (@LE.le.{0} Real Real.instLE (ec12662_1503_1_14 r) (ec12662_1503_1_14 x)) (And (@IsIntegral.{0, 0} Int Rat Int.instCommRing ec12662_1503_1_0 ec12662_1503_1_15 (ec12662_1503_1_50 x r)) (∀ (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} Rat Rat.instField), @Eq.{1} Real (OAI.NumberTheory.Vojta.Geometry.Boundary.logv (@OAI.NumberTheory.Transcendence.Arith.Place.fin.{0} Rat Rat.instField v) r) (ec12662_1503_1_9 (ec12662_1503_1_5 (OAI.NumberTheory.Vojta.Geometry.Boundary.logv (@OAI.NumberTheory.Transcendence.Arith.Place.fin.{0} Rat Rat.instField v) x) ec12662_1503_1_41))))))) ↦ @And.casesOn.{0} (@Ne.{1} Rat r ec12662_1503_1_20) (And (@IsIntegral.{0, 0} Int Rat Int.instCommRing ec12662_1503_1_0 ec12662_1503_1_15 r) (And (@LE.le.{0} Real Real.instLE (ec12662_1503_1_14 r) (ec12662_1503_1_14 x)) (And (@IsIntegral.{0, 0} Int Rat Int.instCommRing ec12662_1503_1_0 ec12662_1503_1_15 (ec12662_1503_1_254 x r)) (∀ (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} Rat Rat.instField), @Eq.{1} Real (OAI.NumberTheory.Vojta.Geometry.Boundary.logv (@OAI.NumberTheory.Transcendence.Arith.Place.fin.{0} Rat Rat.instField v) r) (ec12662_1503_1_9 (ec12662_1503_1_5 (OAI.NumberTheory.Vojta.Geometry.Boundary.logv (@OAI.NumberTheory.Transcendence.Arith.Place.fin.{0} Rat Rat.instField v) x) ec12662_1503_1_41)))))) (fun (x_1 : And (@Ne.{1} Rat r ec12662_1503_1_20) (And (@IsIntegral.{0, 0} Int Rat Int.instCommRing ec12662_1503_1_0 ec12662_1503_1_15 r) (And (@LE.le.{0} Real Real.instLE (ec12662_1503_1_14 r) (ec12662_1503_1_14 x)) (And (@IsIntegral.{0, 0} Int Rat Int.instCommRing ec12662_1503_1_0 ec12662_1503_1_15 (ec12662_1503_1_254 x r)) (∀ (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} Rat Rat.instField), @Eq.{1} Real (OAI.NumberTheory.Vojta.Geometry.Boundary.logv (@OAI.NumberTheory.Transcendence.Arith.Place.fin.{0} Rat Rat.instField v) r) (ec12662_1503_1_9 (ec12662_1503_1_5 (OAI.NumberTheory.Vojta.Geometry.Boundary.logv (@OAI.NumberTheory.Transcendence.Arith.Place.fin.{0} Rat Rat.instField v) x) ec12662_1503_1_41))))))) ↦ @Exists.{1} Rat fun (r : Rat) ↦ And (@Ne.{1} Rat r ec12662_1503_1_57) (And (OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.Whole r) (And (@LE.le.{0} Real Real.instLE (ec12662_1503_1_253.{ec_u} C c r) (ec12662_1503_1_256.{ec_u} C c x)) (And (OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.Whole (ec12662_1503_1_50 x r)) (∀ (v : @OAI.NumberTheory.Transcendence.Arith.Place.{0} Rat Rat.instField), Not (@OAI.NumberTheory.Transcendence.Arith.Place.IsInf.{0} Rat Rat.instField Rat.numberField v) → @Eq.{1} Real (ec12662_1503_1_87 (ec12662_1503_1_12 r) v) (ec12662_1503_1_9 (ec12662_1503_1_5 (ec12662_1503_1_250 x v) ec12662_1503_1_41))))))) h fun (hr : @Ne.{1} Rat r ec12662_1503_1_20) (right : And (@IsIntegral.{0, 0} Int Rat Int.instCommRing ec12662_1503_1_0 ec12662_1503_1_15 r) (And (@LE.le.{0} Real Real.instLE (ec12662_1503_1_14 r) (ec12662_1503_1_14 x)) (And (@IsIntegral.{0, 0} Int Rat Int.instCommRing ec12662_1503_1_0 ec12662_1503_1_15 (ec12662_1503_1_254 x r)) (∀ (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} Rat Rat.instField), @Eq.{1} Real (OAI.NumberTheory.Vojta.Geometry.Boundary.logv (@OAI.NumberTheory.Transcendence.Arith.Place.fin.{0} Rat Rat.instField v) r) (ec12662_1503_1_9 (ec12662_1503_1_5 (OAI.NumberTheory.Vojta.Geometry.Boundary.logv (@OAI.NumberTheory.Transcendence.Arith.Place.fin.{0} Rat Rat.instField v) x) ec12662_1503_1_41)))))) ↦ @And.casesOn.{0} (@IsIntegral.{0, 0} Int Rat Int.instCommRing ec12662_1503_1_0 ec12662_1503_1_15 r) (And (@LE.le.{0} Real Real.instLE (ec12662_1503_1_14 r) (ec12662_1503_1_14 x)) (And (@IsIntegral.{0, 0} Int Rat Int.instCommRing ec12662_1503_1_0 ec12662_1503_1_15 (ec12662_1503_1_257 x r)) (∀ (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} Rat Rat.instField), @Eq.{1} Real (OAI.NumberTheory.Vojta.Geometry.Boundary.logv (@OAI.NumberTheory.Transcendence.Arith.Place.fin.{0} Rat Rat.instField v) r) (ec12662_1503_1_9 (ec12662_1503_1_5 (OAI.NumberTheory.Vojta.Geometry.Boundary.logv (@OAI.NumberTheory.Transcendence.Arith.Place.fin.{0} Rat Rat.instField v) x) ec12662_1503_1_41))))) (fun (x_1 : And (@IsIntegral.{0, 0} Int Rat Int.instCommRing ec12662_1503_1_0 ec12662_1503_1_15 r) (And (@LE.le.{0} Real Real.instLE (ec12662_1503_1_14 r) (ec12662_1503_1_14 x)) (And (@IsIntegral.{0, 0} Int Rat Int.instCommRing ec12662_1503_1_0 ec12662_1503_1_15 (ec12662_1503_1_257 x r)) (∀ (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} Rat Rat.instField), @Eq.{1} Real (OAI.NumberTheory.Vojta.Geometry.Boundary.logv (@OAI.NumberTheory.Transcendence.Arith.Place.fin.{0} Rat Rat.instField v) r) (ec12662_1503_1_9 (ec12662_1503_1_5 (OAI.NumberTheory.Vojta.Geometry.Boundary.logv (@OAI.NumberTheory.Transcendence.Arith.Place.fin.{0} Rat Rat.instField v) x) ec12662_1503_1_41)))))) ↦ @Exists.{1} Rat fun (r : Rat) ↦ And (@Ne.{1} Rat r ec12662_1503_1_57) (And (OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.Whole r) (And (@LE.le.{0} Real Real.instLE (ec12662_1503_1_258.{ec_u} C c r) (ec12662_1503_1_259.{ec_u} C c x)) (And (OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.Whole (ec12662_1503_1_50 x r)) (∀ (v : @OAI.NumberTheory.Transcendence.Arith.Place.{0} Rat Rat.instField), Not (@OAI.NumberTheory.Transcendence.Arith.Place.IsInf.{0} Rat Rat.instField Rat.numberField v) → @Eq.{1} Real (ec12662_1503_1_87 (ec12662_1503_1_12 r) v) (ec12662_1503_1_9 (ec12662_1503_1_5 (ec12662_1503_1_250 x v) ec12662_1503_1_41))))))) right fun (hd : @IsIntegral.{0, 0} Int Rat Int.instCommRing ec12662_1503_1_0 ec12662_1503_1_15 r) (right : And (@LE.le.{0} Real Real.instLE (ec12662_1503_1_14 r) (ec12662_1503_1_14 x)) (And (@IsIntegral.{0, 0} Int Rat Int.instCommRing ec12662_1503_1_0 ec12662_1503_1_15 (ec12662_1503_1_257 x r)) (∀ (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} Rat Rat.instField), @Eq.{1} Real (OAI.NumberTheory.Vojta.Geometry.Boundary.logv (@OAI.NumberTheory.Transcendence.Arith.Place.fin.{0} Rat Rat.instField v) r) (ec12662_1503_1_9 (ec12662_1503_1_5 (OAI.NumberTheory.Vojta.Geometry.Boundary.logv (@OAI.NumberTheory.Transcendence.Arith.Place.fin.{0} Rat Rat.instField v) x) ec12662_1503_1_41))))) ↦ @And.casesOn.{0} (@LE.le.{0} Real Real.instLE (ec12662_1503_1_14 r) (ec12662_1503_1_14 x)) (And (@IsIntegral.{0, 0} Int Rat Int.instCommRing ec12662_1503_1_0 ec12662_1503_1_15 (ec12662_1503_1_261 x r)) (∀ (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} Rat Rat.instField), @Eq.{1} Real (OAI.NumberTheory.Vojta.Geometry.Boundary.logv (@OAI.NumberTheory.Transcendence.Arith.Place.fin.{0} Rat Rat.instField v) r) (ec12662_1503_1_9 (ec12662_1503_1_5 (OAI.NumberTheory.Vojta.Geometry.Boundary.logv (@OAI.NumberTheory.Transcendence.Arith.Place.fin.{0} Rat Rat.instField v) x) ec12662_1503_1_41)))) (fun (x_1 : And (@LE.le.{0} Real Real.instLE (ec12662_1503_1_14 r) (ec12662_1503_1_14 x)) (And (@IsIntegral.{0, 0} Int Rat Int.instCommRing ec12662_1503_1_0 ec12662_1503_1_15 (ec12662_1503_1_261 x r)) (∀ (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} Rat Rat.instField), @Eq.{1} Real (OAI.NumberTheory.Vojta.Geometry.Boundary.logv (@OAI.NumberTheory.Transcendence.Arith.Place.fin.{0} Rat Rat.instField v) r) (ec12662_1503_1_9 (ec12662_1503_1_5 (OAI.NumberTheory.Vojta.Geometry.Boundary.logv (@OAI.NumberTheory.Transcendence.Arith.Place.fin.{0} Rat Rat.instField v) x) ec12662_1503_1_41))))) ↦ @Exists.{1} Rat fun (r : Rat) ↦ And (@Ne.{1} Rat r ec12662_1503_1_57) (And (OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.Whole r) (And (@LE.le.{0} Real Real.instLE (ec12662_1503_1_260.{ec_u} C c r) (ec12662_1503_1_262.{ec_u} C c x)) (And (OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.Whole (ec12662_1503_1_50 x r)) (∀ (v : @OAI.NumberTheory.Transcendence.Arith.Place.{0} Rat Rat.instField), Not (@OAI.NumberTheory.Transcendence.Arith.Place.IsInf.{0} Rat Rat.instField Rat.numberField v) → @Eq.{1} Real (ec12662_1503_1_87 (ec12662_1503_1_12 r) v) (ec12662_1503_1_9 (ec12662_1503_1_5 (ec12662_1503_1_250 x v) ec12662_1503_1_41))))))) right fun (hh : @LE.le.{0} Real Real.instLE (ec12662_1503_1_14 r) (ec12662_1503_1_14 x)) (right : And (@IsIntegral.{0, 0} Int Rat Int.instCommRing ec12662_1503_1_0 ec12662_1503_1_15 (ec12662_1503_1_261 x r)) (∀ (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} Rat Rat.instField), @Eq.{1} Real (OAI.NumberTheory.Vojta.Geometry.Boundary.logv (@OAI.NumberTheory.Transcendence.Arith.Place.fin.{0} Rat Rat.instField v) r) (ec12662_1503_1_9 (ec12662_1503_1_5 (OAI.NumberTheory.Vojta.Geometry.Boundary.logv (@OAI.NumberTheory.Transcendence.Arith.Place.fin.{0} Rat Rat.instField v) x) ec12662_1503_1_41)))) ↦ @And.casesOn.{0} (@IsIntegral.{0, 0} Int Rat Int.instCommRing ec12662_1503_1_0 ec12662_1503_1_15 (ec12662_1503_1_263 x r)) (∀ (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} Rat Rat.instField), @Eq.{1} Real (OAI.NumberTheory.Vojta.Geometry.Boundary.logv (@OAI.NumberTheory.Transcendence.Arith.Place.fin.{0} Rat Rat.instField v) r) (ec12662_1503_1_9 (ec12662_1503_1_5 (OAI.NumberTheory.Vojta.Geometry.Boundary.logv (@OAI.NumberTheory.Transcendence.Arith.Place.fin.{0} Rat Rat.instField v) x) ec12662_1503_1_41))) (fun (x_1 : And (@IsIntegral.{0, 0} Int Rat Int.instCommRing ec12662_1503_1_0 ec12662_1503_1_15 (ec12662_1503_1_263 x r)) (∀ (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} Rat Rat.instField), @Eq.{1} Real (OAI.NumberTheory.Vojta.Geometry.Boundary.logv (@OAI.NumberTheory.Transcendence.Arith.Place.fin.{0} Rat Rat.instField v) r) (ec12662_1503_1_9 (ec12662_1503_1_5 (OAI.NumberTheory.Vojta.Geometry.Boundary.logv (@OAI.NumberTheory.Transcendence.Arith.Place.fin.{0} Rat Rat.instField v) x) ec12662_1503_1_41)))) ↦ @Exists.{1} Rat fun (r : Rat) ↦ And (@Ne.{1} Rat r ec12662_1503_1_57) (And (OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.Whole r) (And (@LE.le.{0} Real Real.instLE (ec12662_1503_1_264.{ec_u} C c r) (ec12662_1503_1_265.{ec_u} C c x)) (And (OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.Whole (ec12662_1503_1_50 x r)) (∀ (v : @OAI.NumberTheory.Transcendence.Arith.Place.{0} Rat Rat.instField), Not (@OAI.NumberTheory.Transcendence.Arith.Place.IsInf.{0} Rat Rat.instField Rat.numberField v) → @Eq.{1} Real (ec12662_1503_1_87 (ec12662_1503_1_12 r) v) (ec12662_1503_1_9 (ec12662_1503_1_5 (ec12662_1503_1_250 x v) ec12662_1503_1_41))))))) right fun (hn : @IsIntegral.{0, 0} Int Rat Int.instCommRing ec12662_1503_1_0 ec12662_1503_1_15 (ec12662_1503_1_263 x r)) (he : ∀ (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} Rat Rat.instField), @Eq.{1} Real (OAI.NumberTheory.Vojta.Geometry.Boundary.logv (@OAI.NumberTheory.Transcendence.Arith.Place.fin.{0} Rat Rat.instField v) r) (ec12662_1503_1_9 (ec12662_1503_1_5 (OAI.NumberTheory.Vojta.Geometry.Boundary.logv (@OAI.NumberTheory.Transcendence.Arith.Place.fin.{0} Rat Rat.instField v) x) ec12662_1503_1_41))) ↦ @Exists.intro.{1} Rat (fun (r : Rat) ↦ And (@Ne.{1} Rat r ec12662_1503_1_57) (And (OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.Whole r) (And (@LE.le.{0} Real Real.instLE (ec12662_1503_1_267.{ec_u} C c r) (ec12662_1503_1_268.{ec_u} C c x)) (And (OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.Whole (ec12662_1503_1_50 x r)) (∀ (v : @OAI.NumberTheory.Transcendence.Arith.Place.{0} Rat Rat.instField), Not (@OAI.NumberTheory.Transcendence.Arith.Place.IsInf.{0} Rat Rat.instField Rat.numberField v) → @Eq.{1} Real (ec12662_1503_1_87 (ec12662_1503_1_12 r) v) (ec12662_1503_1_9 (ec12662_1503_1_5 (ec12662_1503_1_250 x v) ec12662_1503_1_41))))))) r (@And.intro (@Ne.{1} Rat r ec12662_1503_1_57) (And (OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.Whole r) (And (@LE.le.{0} Real Real.instLE (ec12662_1503_1_267.{ec_u} C c r) (ec12662_1503_1_268.{ec_u} C c x)) (And (OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.Whole (ec12662_1503_1_266 x r)) (∀ (v : @OAI.NumberTheory.Transcendence.Arith.Place.{0} Rat Rat.instField), Not (@OAI.NumberTheory.Transcendence.Arith.Place.IsInf.{0} Rat Rat.instField Rat.numberField v) → @Eq.{1} Real (ec12662_1503_1_255 r v) (ec12662_1503_1_9 (ec12662_1503_1_5 (ec12662_1503_1_250 x v) ec12662_1503_1_41)))))) hr (@And.intro (OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.Whole r) (And (@LE.le.{0} Real Real.instLE (ec12662_1503_1_267.{ec_u} C c r) (ec12662_1503_1_268.{ec_u} C c x)) (And (OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.Whole (ec12662_1503_1_266 x r)) (∀ (v : @OAI.NumberTheory.Transcendence.Arith.Place.{0} Rat Rat.instField), Not (@OAI.NumberTheory.Transcendence.Arith.Place.IsInf.{0} Rat Rat.instField Rat.numberField v) → @Eq.{1} Real (ec12662_1503_1_255 r v) (ec12662_1503_1_9 (ec12662_1503_1_5 (ec12662_1503_1_250 x v) ec12662_1503_1_41))))) (@Iff.mp (@IsIntegral.{0, 0} Int Rat Int.instCommRing (@CommRing.toRing.{0} Rat Rat.commRing) ec12662_1503_1_15 r) (@Exists.{1} Int fun (y : Int) ↦ @Eq.{1} Rat (@DFunLike.coe.{1, 1, 1} (@RingHom.{0, 0} Int Rat ec12662_1503_1_47 ec12662_1503_1_49) Int (fun (x : Int) ↦ Rat) (@RingHom.instFunLike.{0, 0} Int Rat ec12662_1503_1_47 ec12662_1503_1_49) (@Algebra.algebraMap.{0, 0} Int Rat ec12662_1503_1_6 ec12662_1503_1_19 ec12662_1503_1_15) y) r) (@ec12662_1503_1_100 r) hd) (@And.intro (@LE.le.{0} Real Real.instLE (ec12662_1503_1_267.{ec_u} C c r) (ec12662_1503_1_268.{ec_u} C c x)) (And (OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.Whole (ec12662_1503_1_266 x r)) (∀ (v : @OAI.NumberTheory.Transcendence.Arith.Place.{0} Rat Rat.instField), Not (@OAI.NumberTheory.Transcendence.Arith.Place.IsInf.{0} Rat Rat.instField Rat.numberField v) → @Eq.{1} Real (ec12662_1503_1_255 r v) (ec12662_1503_1_9 (ec12662_1503_1_5 (ec12662_1503_1_250 x v) ec12662_1503_1_41)))) hh (@And.intro (OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.Whole (ec12662_1503_1_266 x r)) (∀ (v : @OAI.NumberTheory.Transcendence.Arith.Place.{0} Rat Rat.instField), Not (@OAI.NumberTheory.Transcendence.Arith.Place.IsInf.{0} Rat Rat.instField Rat.numberField v) → @Eq.{1} Real (ec12662_1503_1_255 r v) (ec12662_1503_1_9 (ec12662_1503_1_5 (ec12662_1503_1_250 x v) ec12662_1503_1_41))) (@Iff.mp (@IsIntegral.{0, 0} Int Rat Int.instCommRing (@CommRing.toRing.{0} Rat Rat.commRing) ec12662_1503_1_15 (ec12662_1503_1_266 x r)) (@Exists.{1} Int fun (y : Int) ↦ @Eq.{1} Rat (@DFunLike.coe.{1, 1, 1} (@RingHom.{0, 0} Int Rat ec12662_1503_1_47 ec12662_1503_1_49) Int (fun (x : Int) ↦ Rat) (@RingHom.instFunLike.{0, 0} Int Rat ec12662_1503_1_47 ec12662_1503_1_49) (@Algebra.algebraMap.{0, 0} Int Rat ec12662_1503_1_6 ec12662_1503_1_19 ec12662_1503_1_15) y) (ec12662_1503_1_266 x r)) (@ec12662_1503_1_100 (ec12662_1503_1_266 x r)) hn) fun (v : @OAI.NumberTheory.Transcendence.Arith.Place.{0} Rat Rat.instField) ↦ @OAI.NumberTheory.Transcendence.Arith.Place.casesOn.{0, 0} Rat Rat.instField (fun (x_1 : @OAI.NumberTheory.Transcendence.Arith.Place.{0} Rat Rat.instField) ↦ Not (@OAI.NumberTheory.Transcendence.Arith.Place.IsInf.{0} Rat Rat.instField Rat.numberField x_1) → @Eq.{1} Real (ec12662_1503_1_255 r x_1) (ec12662_1503_1_9 (ec12662_1503_1_5 (ec12662_1503_1_250 x x_1) ec12662_1503_1_41))) v (fun (v : @NumberField.InfinitePlace.{0} Rat Rat.instField) (h : Not (@OAI.NumberTheory.Transcendence.Arith.Place.IsInf.{0} Rat Rat.instField Rat.numberField (ec12662_1503_1_4 v))) ↦ @False.elim.{0} (@Eq.{1} Real (ec12662_1503_1_255 r (ec12662_1503_1_4 v)) (ec12662_1503_1_9 (ec12662_1503_1_5 (ec12662_1503_1_250 x (ec12662_1503_1_4 v)) ec12662_1503_1_41))) (h (@rfl.{1} (Option.{0} Nat.Primes) (@OAI.NumberTheory.Transcendence.Arith.Place.base.{0} Rat Rat.instField Rat.numberField (ec12662_1503_1_4 v))))) fun (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} Rat Rat.instField) (h : Not (@OAI.NumberTheory.Transcendence.Arith.Place.IsInf.{0} Rat Rat.instField Rat.numberField (@OAI.NumberTheory.Transcendence.Arith.Place.fin.{0} Rat Rat.instField v))) ↦ he v)))))

@[reducible, expose] noncomputable def ec12662_1503_1_270.{ec_u} :
    (C : Type ec_u) → (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_235.{ec_u} C) M → @OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_224.{ec_u} C)) (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M], @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.AuxiliaryLaws.{ec_u} C M inst) M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_224.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M], @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.AuxiliaryLaws.{ec_u} C M inst) :=
  fun (C : Type ec_u) ↦ ec12662_1503_1_239.{ec_u} C (ec12662_1503_1_237.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_271.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_194.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_198.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_217.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_223.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_235.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_224.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M], @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.AuxiliaryLaws.{ec_u} C M inst)))))) :=
  fun (C : Type ec_u) ↦ ec12662_1503_1_244.{ec_u} C (ec12662_1503_1_245.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_272.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_198.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_217.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_223.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_235.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_224.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M], @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.AuxiliaryLaws.{ec_u} C M inst))))) :=
  fun (C : Type ec_u) ↦ ec12662_1503_1_247.{ec_u} C (ec12662_1503_1_271.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_273.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_217.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_223.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_235.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_224.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M], @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.AuxiliaryLaws.{ec_u} C M inst)))) :=
  fun (C : Type ec_u) ↦ ec12662_1503_1_246.{ec_u} C (ec12662_1503_1_272.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_274.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_223.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_235.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_224.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M], @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.AuxiliaryLaws.{ec_u} C M inst))) :=
  fun (C : Type ec_u) ↦ ec12662_1503_1_249.{ec_u} C (ec12662_1503_1_273.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_275.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_235.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_224.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M], @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.AuxiliaryLaws.{ec_u} C M inst)) :=
  fun (C : Type ec_u) ↦ ec12662_1503_1_269.{ec_u} C (ec12662_1503_1_274.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_276.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec12662_1503_1_224.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M], @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.AuxiliaryLaws.{ec_u} C M inst) :=
  fun (C : Type ec_u) ↦ ec12662_1503_1_270.{ec_u} C (ec12662_1503_1_275.{ec_u} C)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
def auxiliaryLaws : ManySortedModel.Event (fun M : ManySortedModel C => ∀ [M.Basic], AuxiliaryLaws M) := by
  exact (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred C (ec12662_1503_1_224 C)) (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M], @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.AuxiliaryLaws C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer C (ec12662_1503_1_224 C) fun (c : C) ↦ OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.grid) (ec12662_1503_1_276 C))

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Transfer_JetInterpretation
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.pull_zero _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Jets and avoidance interpreted externally

We can name the coordinates of external algebraic charts over the small field,
with their derivatives in finitely many directions, as ratios of polynomials
in our jet predicate. This gives the crucial bounded jet hypotheses of the
transferred estimate. Conversely in external finite dimensions and bounded depth,
the pairs used for avoidance give actual external polynomial evaluations.
-/

noncomputable section

section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Rational

open ManySortedModel

universe u

variable {C : Type u} {M : ManySortedModel C} [M.Basic] [M.NumberFieldTheory .rat]
variable {I : Type} {d : ℕ} (e : I ≃ Fin d) {H : M.R} (h : Unlimited H)

section Naming

open IntermediateField

variable [Packing M .rat] [Packing M vec]

abbrev small : Subfield M.Q := M.smallField .rat h

variable (D : I → Derivation (small h) M.Q M.Q) (x : I → M.Q)

/-- Having a jet at `x` correct in value and all given directions. -/
def Named (B L : M.R) (v : M.Q) : Prop :=
  Jet d (bundle e x) (bundle e fun j => bundle e fun i => D j (x i))
    B L v (bundle e fun j => D j v)

variable {e h D x} [Rules M]

theorem named_small {v : M.Q} (hv : v ∈ small h) (hz : Whole v) :
    Named e h D x 0 (M.height v) v := by
  apply Rules.const hz
  refine all_idx M e ?_
  intro j
  rw [bundle_apply]
  exact (D j).map_algebraMap ⟨v, hv⟩

variable [AuxiliaryLaws M]
variable (e h D x)

def namedRing : Subring M.Q where
  carrier := {v | ∃ B L, Limited B ∧ Little H L ∧ Named e h D x B L v}
  zero_mem' := ⟨0, _, Limited.zero, show (0 : M.Q) ∈ small h from zero_mem _,
    named_small (zero_mem _) AuxiliaryLaws.zero⟩
  one_mem' := ⟨0, _, Limited.zero, show (1 : M.Q) ∈ small h from one_mem _,
    named_small (one_mem _) AuxiliaryLaws.one⟩
  neg_mem' := by
    rintro v ⟨B, L, hb, hl, hv⟩
    refine ⟨_, _, hb, hl, Rules.neg hv (all_idx M e (fun j => ?_))⟩
    simp [bundle_apply]
  add_mem' := by
    rintro v w ⟨B, L, hb, hl, hv⟩ ⟨B', L', hb', hl', hw⟩
    refine ⟨_, _, hb.max hb', (Limited.one.little h).add (hl.max hl'),
      Rules.add hv hw (all_idx M e (fun j => ?_))⟩
    simp [bundle_apply]
  mul_mem' := by
    rintro v w ⟨B, L, hb, hl, hv⟩ ⟨B', L', hb', hl', hw⟩
    refine ⟨_, _, hb.add hb', hl.add hl', Rules.mul hv hw (all_idx M e (fun j => ?_))⟩
    simp [bundle_apply]

theorem named_of_mem {v : M.Q} (hv : v ∈ adjoin (small h) (Set.range x)) :
    v ∈ Subfield.closure (namedRing e h D x : Set M.Q) := by
  induction hv using adjoin_induction with
  | mem v hv =>
    obtain ⟨i, rfl⟩ := hv
    refine Subfield.subset_closure ⟨1, 0, Limited.one, Little.zero h.nonneg, ?_⟩
    unfold Named
    nth_rw 1 [← bundle_apply e x i]
    refine Rules.coord (idx_lt M e i) (all_idx M e (fun j => ?_))
    simp [bundle_apply]
  | algebraMap a =>
    obtain ⟨r, hr, wr, hd, wn, -⟩ := AuxiliaryLaws.den (a : M.Q)
    have hr' : r ∈ small h := (show Little H _ from a.property).of_le (M.height_nonneg r) hd
    have hn : a.val * r ∈ small h := mul_mem a.property hr'
    rw [show algebraMap (small h) M.Q a = a.val * r / r by rw [mul_div_cancel_right₀ _ hr]; rfl]
    exact div_mem
      (Subfield.subset_closure ⟨_, _, Limited.zero, hn, named_small hn wn⟩)
      (Subfield.subset_closure ⟨_, _, Limited.zero, hr', named_small hr' wr⟩)
  | add _ _ _ _ h1 h2 => exact add_mem h1 h2
  | mul _ _ _ _ h1 h2 => exact mul_mem h1 h2
  | inv _ _ h => exact inv_mem h

/-- Name all coordinates with common denominator, degree and size bounds. -/
theorem named {J : Type} [Fintype J] (y : J → M.Q)
    (hy : ∀ j, y j ∈ adjoin (small h) (Set.range x)) (hy0 : ∀ j, y j ≠ 0) :
    ∃ B L z, Limited B ∧ Little H L ∧ z ≠ 0 ∧ Named e h D x B L z ∧
      ∀ j, Named e h D x B L (z * y j) := by
  obtain ⟨z, hz, hz0, hn⟩ := exists_denominator _ y
    (fun j => named_of_mem e h D x (hy j)) hy0
  let f : Option J → M.Q := fun o => o.elim z (fun j => z * y j)
  have hf : ∀ o, f o ∈ namedRing e h D x := by
    rintro (_|j)
    · exact hz
    · exact hn j
  choose B L hb hl hf' using hf
  obtain ⟨p, -, hp⟩ := Finset.exists_max_image _ B Finset.univ_nonempty
  obtain ⟨q, -, hq⟩ := Finset.exists_max_image _ L Finset.univ_nonempty
  have hn' (o) : Named e h D x (B p) (L q) (f o) :=
    Rules.mono (hf' o) (hp _ (Finset.mem_univ o)) (hq _ (Finset.mem_univ o))
  exact ⟨_, _, _, hb p, hl q, hz0, hn' none, fun j => hn' (some j)⟩

end Naming

open MvPolynomial

theorem avoidance [Packing M .rat] [Rules M]
    (x : I → M.Q) (hi : AlgebraicIndependent (small h) x)
    {L} (hL : Little H L) (D : ℕ) (y : Vec M) :
    ∀ b, Pair d (bundle e x) y L ((D : M.N) + M.pow ((D : M.N) + 1) d) 0 b → b = 0 := by
  let y' : I → M.Q := fun i => y (idx M e i)
  have realize (n : ℕ) (a b : M.Q) (hp : Pair d (bundle e x) y L n a b) :
      ∃ p : MvPolynomial I (small h), aeval x p = a ∧ aeval y' p = b := by
    induction n generalizing a b with
    | zero =>
      rw [Nat.cast_zero] at hp
      obtain ⟨rfl, ha⟩ := Rules.pair_zero hp
      exact ⟨MvPolynomial.C ⟨a, hL.of_le (M.height_nonneg a) ha⟩, aeval_C _ _, aeval_C _ _⟩
    | succ n ih =>
      rw [Nat.cast_succ] at hp
      rcases Rules.pair_succ hp with h₁ | h₂ | h₃
      · exact ih _ _ h₁
      · obtain ⟨u, v, s, t, huv, hst, rfl, rfl⟩ := h₂
        obtain ⟨p, rfl, rfl⟩ := ih _ _ huv
        obtain ⟨q, rfl, rfl⟩ := ih _ _ hst
        exact ⟨p + q, map_add .., map_add ..⟩
      · obtain ⟨u, v, k, huv, hk, rfl, rfl⟩ := h₃
        obtain ⟨p, rfl, rfl⟩ := ih _ _ huv
        obtain ⟨i, rfl⟩ := exists_idx M e hk
        exact ⟨p * X i, by simp [bundle_apply], by simp [y']⟩
  intro b hb
  obtain ⟨p, hp, rfl⟩ := realize (D + (D + 1) ^ d) 0 b (by push_cast; exact hb)
  rw [algebraicIndependent_iff.mp hi p hp, map_zero]

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Transfer_PolynomialFamilies
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Menus over the small field

A system of charts in external finite dimensions and their directional derivatives.
We will bound the mean gain for such a menu under various conditions.
-/

noncomputable section

section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Rational

open ManySortedModel

universe u

variable {C : Type u} {M : ManySortedModel C} [M.Basic] [M.NumberFieldTheory .rat] {H : M.R}

/-- A family of charts in `I` coordinates with nondegenerate dlog Jacobian
for common directions over the field of small elements. The charts lie at the
given height scale; one of them generates the others over the small field. -/
structure Menu (h : Unlimited H) (I A : Type) [Fintype I] [DecidableEq I] where
  D : I → Derivation (small h) M.Q M.Q
  y : A → I → M.Q
  j : A → M.Q
  base : A
  jacobian (a) : jac D (y a) = j a
  j_ne (a) : j a ≠ 0
  generates (a i) : y a i ∈ IntermediateField.adjoin (small h) (Set.range (y base))
  modest (a i) : y a i ∈ M.modestField .rat h

namespace Menu

variable {h : Unlimited H} {I A : Type} [Fintype I] [DecidableEq I] (P : Menu h I A)

def Integral : Prop := ∀ a i, Whole (P.y a i)

theorem jac_ne (a) : jac P.D (P.y a) ≠ 0 := by rw [P.jacobian]; exact P.j_ne _

theorem y_ne (a i) : P.y a i ≠ 0 := ne_of_jac (P.jac_ne a) i

end Menu

/-- Mean gain bound with full charge. Stated in the form that for any cost `g`
dominated pointwise by gains, its mean is bounded above by little-o of the scale. -/
def FullBound (h : Unlimited H) (integral : Prop) : Prop :=
  ∀ {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] (P : Menu h I A),
    (integral → P.Integral) →
  ∀ (g : M.Cost .rat),
    (∀ v, ∃ a, g v ≤ M.logAbs (P.j a) v - full (P.y a) v) →
    Minor H (M.mean g)

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Transfer_IndependentPerturbations
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Small perturbations independent over the small field

For each positive standard integer `N`, construct infinitely many
integral elements of height at most `H / N` that are algebraically
independent over the subfield of elements of height `o(H)`.

Choose rationally independent values of a rescaled logarithmic
absolute value at one prime. Each nonzero monomial with coefficients
in the small field then has a distinct value.
-/

noncomputable section

section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Rational

open ManySortedModel

universe u

variable {C : Type u} {M : ManySortedModel C} [M.Basic] [M.NumberFieldTheory .rat] {H : M.R}

/-- Extra laws used to finish going from integers to rationals. -/
class Finishing (M : ManySortedModel C) [M.Basic] : Prop extends AuxiliaryLaws M where
  exists_st (r : ℝ) : ∃ x : M.R, Limited x ∧ st x = r
  integer {x : M.Z} : Limited (M.ofInt x : M.R) → ∃ z : ℤ, x = z

variable (h : Unlimited H) {N : ℕ} (hN : 0 < N)

def Noise (H : M.R) (N : ℕ) (x : M.Q) : Prop :=
  x ≠ 0 ∧ Whole x ∧ M.height x ≤ H / N

include hN

theorem Noise.modest {x} (hx : Noise H N x) : x ∈ M.modestField .rat h :=
  (Modest.self h.nonneg).of_le (M.height_nonneg _)
    (hx.2.2.trans (div_le_self h.nonneg (Nat.one_le_cast.mpr hN)))

theorem noise [Finishing M] : ∃ u : ℕ → M.Q, (∀ i, Noise H N (u i)) ∧
    AlgebraicIndependent (small h) u := by
  obtain ⟨v, hv, hg⟩ := AuxiliaryLaws.grid (M := M)
  have mods (x) (hx : x ∈ M.modestField .rat h) : Modest H (M.logAbs x v) :=
    (show Modest H (M.height x) from hx).of_abs_le ((v.abs_logAbs_rat_le x).trans (le_abs_self _))

  let σ := fun x => st (M.logAbs x v / H)
  have hab : -(N : ℝ)⁻¹ < 0 := neg_lt_zero.mpr (by positivity)
  refine exists_independent_of_slopes v.abv (v.isNonarchimedean hv)
    (M.modestField .rat h) ?_ σ ?_ ?_ ?_ _ hab ?_
  · intro z; exact (show Little H (M.height z.val) from z.property).modest
  · intro x y he
    simp only [σ, logAbs_apply, he]
  · intro z
    exact ((show Little H (M.height z.val) from z.property).of_abs_le
      ((v.abs_logAbs_rat_le z.val).trans (le_abs_self _))).st_div_eq_zero
  · intro x hx y hy hx0 hy0
    unfold σ
    rw [M.logAbs_mul hx0 hy0, Cost.add_apply, add_div]
    exact (mods x hx).limited_div.st_add (mods y hy).limited_div

  -- Achieve any slope in the interval.
  intro r hr
  obtain ⟨t, ht, et⟩ := Finishing.exists_st (M := M) (-r)
  have hinv : Limited (N : M.R)⁻¹ :=
    limited_inv_of_st_ne (by rw [st_natCast]; positivity)
  have ht0 : 0 < t := Limited.zero.lt ht (by rw [et, st_zero]; exact neg_pos.mpr hr.2)
  have htN : t < (N : M.R)⁻¹ :=
    ht.lt hinv (by rw [et, st_inv, st_natCast]; exact neg_lt.mp hr.1)
  obtain ⟨x, hxw, hx0, hxh, hxe⟩ := hg (H * t) (mul_nonneg h.nonneg ht0.le)
  have hn : Noise H N x := by
    refine ⟨hx0, hxw, hxh.trans ?_⟩
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left htN.le h.nonneg
  refine ⟨x, hn.modest h hN, hx0, hn, ?_⟩
  have hl : Little H (H * t + M.logAbs x v) :=
    (Limited.one.little h).of_abs_le (hxe.trans (le_abs_self _))
  have e := hl.st_div_eq_zero
  rw [add_div, mul_div_cancel_left₀ _ h.pos.ne',
    ht.st_add (mods x (hn.modest h hN)).limited_div, et] at e
  exact (neg_add_eq_zero.mp e).symm

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Transfer_AuxiliaryExpansion
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Expanding menus with auxiliary coordinates

An expansion uses auxiliaries, modifying old coordinates and introducing new
ones by monomial scalings. Provided the expanded coordinates have room to be
independent (certified by derivations), it gives a new menu and preserves the
logarithmic Jacobians.

For arbitrary proposed auxiliary values, we will achieve the independence
condition by perturbing each of them slightly (multiplicatively by small-height
integers, with height as small a fraction of the scale as desired). See
`Expansion.exists_menu`.
-/

noncomputable section

section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Rational

open ManySortedModel

universe u

variable {C : Type u} {M : ManySortedModel C} [M.Basic] [M.NumberFieldTheory .rat] {H : M.R}

variable {h : Unlimited H} {I A : Type} [Fintype I] [DecidableEq I]

open IntermediateField

def Menu.ground (P : Menu h I A) :=
  adjoin (small h) (Set.range (P.y P.base))

/-- An expansion with auxiliary index set `J`, extra options parametrized by `B`.
Auxiliary coordinate `j` of each new chart will be chosen from a common tuple,
times a chart-dependent factor `w` from the ground field.
Old coordinate `i` changes by `n`-th power of the auxiliary coordinate
indexed by `key`. -/
structure Expansion (P : Menu h I A) (J B : Type) where
  key : A × B → I → J
  n : A × B → I → ℤ
  w : A × B → J → M.Q
  w_ne (p j) : w p j ≠ 0
  w_mem (p j) : w p j ∈ P.ground
  w_mod (p j) : w p j ∈ M.modestField .rat h

namespace Expansion

variable {P : Menu h I A} {J B : Type} (e : Expansion P J B)

def z (t : J → M.Q) (p : A × B) (j : J) : M.Q := e.w p j * t j

def coords (t : J → M.Q) (p : A × B) : I ⊕ J → M.Q :=
  Sum.elim (fun i => P.y p.1 i * e.z t p (e.key p i) ^ e.n p i) (e.z t p)

variable {t : J → M.Q}

theorem z_ne (ht : ∀ j, t j ≠ 0) (p j) : e.z t p j ≠ 0 :=
  mul_ne_zero (e.w_ne p j) (ht j)

theorem coords_ne (ht : ∀ j, t j ≠ 0) (p k) : e.coords t p k ≠ 0 := by
  cases k with
  | inl i => exact mul_ne_zero (P.y_ne _ _) (zpow_ne_zero _ (e.z_ne ht p _))
  | inr j => exact e.z_ne ht p j

theorem coords_mod (ht : ∀ j, t j ∈ M.modestField .rat h) (p k) :
    e.coords t p k ∈ M.modestField .rat h := by
  have hz (j) : e.z t p j ∈ M.modestField .rat h := mul_mem (e.w_mod p j) (ht j)
  cases k with
  | inl i => exact mul_mem (P.modest _ _) (zpow_mem (hz _) _)
  | inr j => exact hz j

theorem generates (ht : ∀ j, t j ≠ 0) (b : B) (p k) :
    e.coords t p k ∈ adjoin (small h) (Set.range (e.coords t (P.base, b))) := by
  let a := (P.base, b)
  let F := adjoin (small h) (Set.range (e.coords t a))
  have mem k' : e.coords t a k' ∈ F := subset_adjoin _ _ ⟨_, rfl⟩
  have hz j : e.z t a j ∈ F := mem (.inr j)
  have hF : P.ground ≤ F := by
    rw [Menu.ground, adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    have hm := F.div_mem (mem (.inl i)) (zpow_mem (hz (e.key a i)) (e.n a i))
    rw [coords, Sum.elim_inl, mul_div_cancel_right₀ _ (zpow_ne_zero _ (e.z_ne ht a _))] at hm
    exact hm
  have ht' j : t j ∈ F := by
    have hm := F.div_mem (hz j) (hF (e.w_mem a j))
    rw [z, mul_div_cancel_left₀ _ (e.w_ne a j)] at hm
    exact hm
  have hz' j : e.z t p j ∈ F := F.mul_mem (hF (e.w_mem p j)) (ht' j)
  cases k with
  | inl i => exact F.mul_mem (hF (P.generates _ _)) (zpow_mem (hz' _) _)
  | inr j => exact hz' j

theorem z_mul (r u : J → M.Q) (p j) : e.z (r * u) p j = e.z r p j * u j :=
  (mul_assoc ..).symm

theorem exists_menu [Finishing M] [Fintype J] [DecidableEq J]
    [Nonempty B] [Finite B] [Finite A]
    {r : J → M.Q} (hr : ∀ j, r j ≠ 0) (hm : ∀ j, r j ∈ M.modestField .rat h)
    {N : ℕ} (hN : 0 < N) :
    ∃ (u : J → M.Q) (P' : Menu h (I ⊕ J) (A × B)), (∀ j, Noise H N (u j)) ∧
      P'.y = e.coords (r * u) ∧ ∀ p, P'.j p = P.j p.1 := by
  obtain ⟨w, hw, hi⟩ := noise h hN
  let S := Set.range (Function.uncurry P.y) ∪ Set.range (Function.uncurry (e.z r))
  have hs : S.Finite := (Set.finite_range _).union (Set.finite_range _)
  obtain ⟨f, E, h0, hid⟩ := select J hi hs
  let u := w ∘ f
  have ht (j) : (r * u) j ≠ 0 := mul_ne_zero (hr j) (hw (f j)).1
  refine ⟨u, {
    D := Sum.elim P.D E
    y := e.coords (r * u)
    j := fun p => P.j p.1
    base := (P.base, Classical.ofNonempty)
    jacobian := ?_
    j_ne := fun _ => P.j_ne _
    generates := e.generates ht _
    modest := e.coords_mod (fun j => mul_mem (hm j) ((hw _).modest h hN))
  }, fun _ => hw _, rfl, fun _ => rfl⟩
  intro p
  rw [← P.jacobian]
  refine jac_expand _ (P.y_ne _) (e.z_ne ht p) ?_ ?_ _ _
  · intro j i; exact h0 j _ (.inl ⟨(p.1, i), rfl⟩)
  · intro j l
    rw [z_mul, ld_mul _ (e.z_ne hr p l) (show u l ≠ 0 from (hw _).1),
      h0 j (e.z r p l) (.inr ⟨(p, l), rfl⟩), zero_add]
    exact hid j l

end Expansion

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Transfer_ExpansionBounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.pull_zero _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Comparing gain bounds under expansion

The full bound is assumed for the expanded menu (possibly only if integral).
This gives a bound in the original menu if at each place we can choose an
expansion with suitable costs. Integrality and costs may be checked on a
`target` expansion, *before* perturbing for independence.
-/

noncomputable section

section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Rational

/-- Negligible loss after varying the denominator of the error budget. -/
theorem minor_of_error {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {H B x : K} (h : Unlimited H) (hB : Modest H B)
    (hx : ∀ n : ℕ, 0 < n → Minor H (x - B / n)) : Minor H x := by
  intro k
  obtain ⟨m, hm⟩ := hB
  let n := 2 * k * m + 1
  have hn : 0 < n := Nat.succ_pos _
  have h1 := hx n hn (2 * k)
  rw [Nat.cast_mul, Nat.cast_ofNat] at h1
  have h2 : 2 * k * (B / n) ≤ H := by
    rw [← mul_div_assoc, div_le_iff₀ (Nat.cast_pos.mpr hn), mul_comm H]
    refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hm) (by positivity)).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ h.nonneg
    exact_mod_cast (Nat.le_succ _ : 2 * k * m ≤ n)
  linarith only [h1, h2]

open ManySortedModel

universe u

variable {C : Type u} {M : ManySortedModel C} [M.Basic] [M.NumberFieldTheory .rat] {H : M.R}

theorem height_zpow_le (x : M.Q) (n : ℤ) :
    M.height (x ^ n) ≤ n.natAbs * M.height x := by
  have hn (k : ℕ) : M.height (x ^ k) ≤ k * M.height x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
      exact (M.height_mul_le _ _).trans (add_le_add_left ih _)
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact hn n
  | negSucc n => rw [zpow_negSucc, M.height_inv]; exact hn n.succ

namespace Expansion
variable {h : Unlimited H} {I A : Type} [Fintype I] [DecidableEq I]
variable {P : Menu h I A} {J B : Type} (e : Expansion P J B)

def factor (u : J → M.Q) (p : A × B) : I ⊕ J → M.Q :=
  Sum.elim (fun i => u (e.key p i) ^ e.n p i) u

theorem coords_mul (r u : J → M.Q) (p) :
    e.coords (r * u) p = e.coords r p * e.factor u p := by
  funext k
  cases k with
  | inl i =>
    simp only [coords, factor, Pi.mul_apply, Sum.elim_inl, z_mul, mul_zpow, mul_assoc]
  | inr j => exact e.z_mul ..

theorem factor_ne {u : J → M.Q} (hu : ∀ j, u j ≠ 0) (p k) :
    e.factor u p k ≠ 0 := by
  cases k with
  | inr j => exact hu j
  | inl i => exact zpow_ne_zero _ (hu _)

/-- Weight of the perturbation effect. -/
def wt (p : A × B) : I ⊕ J → ℕ :=
  Sum.elim (fun i => (e.n p i).natAbs) (fun _ => 1)

theorem factor_small {u : J → M.Q} {N : ℕ} (hu : ∀ j, Noise H N (u j)) (p k) :
    M.height (e.factor u p k) ≤ e.wt p k * (H / N) := by
  cases k with
  | inr j =>
    simp only [wt, Sum.elim_inr, Nat.cast_one, one_mul]
    exact (hu j).2.2
  | inl i =>
    exact (height_zpow_le _ _).trans
      (mul_le_mul_of_nonneg_left (hu _).2.2 (Nat.cast_nonneg _))

variable [Fintype A] [Fintype J] [Fintype B]

def budget : M.R :=
  ∑ p, ∑ k, 2 * (e.wt p k * H)

theorem budget_modest : Modest H e.budget :=
  Modest.sum fun _ _ => Modest.sum fun _ _ => (Limited.ofNat 2).mul_modest
    ((Limited.natCast _).mul_modest (Modest.self h.nonneg))

theorem mean_factors {u : J → M.Q} {N : ℕ} (hu : ∀ j, Noise H N (u j)) :
    M.mean (∑ p, full (e.factor u p)) ≤ e.budget / N := by
  simp only [mean_sum, budget, Finset.sum_div]
  refine Finset.sum_le_sum fun p _ =>
    (mean_full_le _).trans (Finset.sum_le_sum fun k _ => ?_)
  simp only [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (e.factor_small hu p k) zero_le_two

/-- If `g` can be covered using expansions with the target `r`, its mean
is negligible (upper bound). This uses the full gain bound for genuine
menus obtained by small perturbations. We only need the integrality variant
when all expansion exponents are one. -/
theorem compare [Finishing M] [Nonempty B] {integral : Prop}
    (hb : FullBound h integral)
    {r : J → M.Q} (hr : ∀ j, r j ≠ 0) (hm : ∀ j, r j ∈ M.modestField .rat h)
    (hi : integral → (∀ p i, e.n p i = 1) ∧ ∀ p k, Whole (e.coords r p k))
    {g : M.Cost .rat}
    (hg : ∀ v, ∃ p : A × B, g v ≤ M.logAbs (P.j p.1) v - full (e.coords r p) v) :
    Minor H (M.mean g) := by
  classical
  refine minor_of_error h e.budget_modest fun N hN => ?_
  obtain ⟨u, P', hu, hy, hj⟩ := e.exists_menu hr hm hN
  have hi' (hi₀ : integral) : P'.Integral := by
    intro p k
    rw [hy, coords_mul]
    refine AuxiliaryLaws.mul ((hi hi₀).2 p k) ?_
    cases k with
    | inl i =>
      rw [factor, Sum.elim_inl, (hi hi₀).1, zpow_one]
      exact (hu _).2.1
    | inr j => exact (hu j).2.1
  let err := ∑ p, full (e.factor u p)
  refine (hb P' hi' (g - err) ?_).of_le ?_
  · intro v
    obtain ⟨p, hp⟩ := hg v
    have hs : full (e.factor u p) ≤ err :=
      Finset.single_le_sum (fun i _ => full_nonneg (e.factor u i)) (Finset.mem_univ p)
    have hc : full (P'.y p) ≤ full (e.coords r p) + err := by
      rw [hy, e.coords_mul]
      exact (full_mul_le _ _ (e.coords_ne hr p) (e.factor_ne (fun j => (hu j).1) p)).trans
        (add_le_add_right hs _)
    have hv := Cost.le_iff.mp hc v
    rw [Cost.add_apply] at hv
    refine ⟨p, ?_⟩
    rw [hj, Cost.sub_apply]
    linarith only [hp, hv]
  · simpa only [mean_sub] using sub_le_sub_left (e.mean_factors hu) (M.mean g)

end Expansion

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Transfer_DenominatorClearing
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.pull_zero _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Full bound over rationals via denominator expansions

We use all denominators of all menu coordinates as target auxiliaries for a
single expansion. Each local choice of chart takes:

* Its own numerator and denominator coordinates. At each finite place the
  sum of absolute logs for numerator and denominator is the absolute log
  for the original coordinate.
* For all other charts, just one of numerator or denominator per coordinate,
  chosen free at this place.

This yields exactly the original log enhancement (net of the full cost), now
with all integral coordinates.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Rational

open ManySortedModel

universe u

variable {C : Type u} {M : ManySortedModel C} [M.Basic] [M.NumberFieldTheory .rat] {H : M.R}

variable {h : Unlimited H} {I A : Type} [Fintype I] [DecidableEq I] (P : Menu h I A)

namespace Denominators

variable [DecidableEq A]

def expand : Expansion P (A × I) (A × I → Bool) where
  key p i := (p.1, i)
  n _ _ := 1
  w p j := if j.1 ≠ p.1 ∧ p.2 j then P.y j.1 j.2 else 1
  w_ne p j := by
    split
    · exact P.y_ne _ _
    · exact one_ne_zero
  w_mem p j := by
    split
    · exact P.generates _ _
    · exact one_mem _
  w_mod p j := by
    split
    · exact P.modest _ _
    · exact one_mem _

variable (r : A × I → M.Q)

lemma right (p j) :
    (expand P).coords r p (.inr j) =
      if j.1 ≠ p.1 ∧ p.2 j then P.y j.1 j.2 * r j else r j := by
  simp [Expansion.coords, Expansion.z, expand, ite_mul]

lemma own (p i) : (expand P).coords r p (.inr (p.1, i)) = r (p.1, i) := by
  simp [right]

lemma left (p i) :
    (expand P).coords r p (.inl i) = P.y p.1 i * r (p.1, i) := by
  change P.y p.1 i * (expand P).coords r p (.inr (p.1, i)) ^ (1 : ℤ) = _
  rw [zpow_one, own]

lemma pair (v : M.Place .rat) {x d : M.Q} (hx : x ≠ 0) (hd : d ≠ 0)
    (he : M.logAbs d v = -max (M.logAbs x v) 0) :
    |M.logAbs (x * d) v| + |M.logAbs d v| = |M.logAbs x v| := by
  rw [M.logAbs_mul hx hd, Cost.add_apply, he]
  rcases le_total (M.logAbs x v) 0 with h | h
  · rw [max_eq_right h, neg_zero, add_zero, abs_zero, add_zero]
  · rw [max_eq_left h, add_neg_cancel, abs_zero, zero_add, abs_neg]

lemma choice [Fintype A] (v : M.Place .rat) (hr : ∀ j, r j ≠ 0)
    (he : ∀ j, ¬v.IsInf → M.logAbs (r j) v = -max (M.logAbs (P.y j.1 j.2) v) 0)
    (a : A) :
    ∃ b, full ((expand P).coords r (a, b)) v = full (P.y a) v := by
  by_cases hv : v.IsInf
  · exact ⟨default, by rw [full_inf _ hv, full_inf _ hv]⟩
  let b (j : A × I) := decide (0 ≤ M.logAbs (P.y j.1 j.2) v)
  have hz (j : A × I) (hj : j.1 ≠ a) :
      M.logAbs ((expand P).coords r (a, b) (.inr j)) v = 0 := by
    rw [right]
    dsimp only
    by_cases h : 0 ≤ M.logAbs (P.y j.1 j.2) v
    · rw [ite_eq_left ⟨hj, decide_eq_true h⟩, M.logAbs_mul (P.y_ne _ _) (hr _), Cost.add_apply,
        he _ hv, max_eq_left h, add_neg_cancel]
    · rw [ite_eq_right (fun he' => h (of_decide_eq_true he'.2)), he _ hv,
        max_eq_right (not_le.mp h).le, neg_zero]

  use b
  rw [full_fin _ hv, full_fin _ hv, Fintype.sum_sum_type, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [left, own]
    exact pair v (P.y_ne _ _) (hr _) (he (a, i) hv)
  · intro a' _ ha'
    exact Finset.sum_eq_zero fun i _ => abs_eq_zero.mpr (hz (a', i) ha')

end Denominators

open Denominators

theorem fullBound [Finishing M] (hb : FullBound h True) : FullBound h False := by
  classical
  intro I A _ _ _ P _ g hg
  choose r hr hd hm hn he using fun j : A × I => AuxiliaryLaws.den (P.y j.1 j.2)
  refine (expand P).compare hb hr ?_ ?_ ?_
  · intro j
    exact (show Modest H _ from P.modest j.1 j.2).of_le (M.height_nonneg _) (hm j)
  · refine fun _ => ⟨fun _ _ => rfl, fun p k => ?_⟩
    cases k with
    | inl i =>
      rw [left]
      exact hn (p.1, i)
    | inr j =>
      rw [right]
      split
      · exact hn j
      · exact hd j
  · intro v
    obtain ⟨a, ha⟩ := hg v
    obtain ⟨b, eb⟩ := choice P r v hr (fun j => he j v) a
    exact ⟨(a, b), by rwa [eb]⟩

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Transfer_IntegralGainBound
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.pull_zero _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Integral menus satisfy the full gain bound

The names and avoidances from external interpretation let us apply the transferred
effective estimate.
-/

noncomputable section

section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Rational

open ManySortedModel

universe u

variable {C : Type u} {M : ManySortedModel C} [M.Basic] [M.NumberFieldTheory .rat] {H : M.R}

variable [AuxiliaryLaws M] [Rules M] [DetLaws M] [TowerLaws M] [FullLaws M]
  [Packing M .rat] [Packing M vec] [Packing M mat]

theorem minor_integral (he : Estimate (T M))
    {I A : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype A]
    {h : Unlimited H} (P : Menu h I A) (hi : P.Integral)
    (g : M.Cost .rat)
    (hg : ∀ v, ∃ a, g v = M.logAbs (P.j a) v - full (P.y a) v) :
    Minor H (M.mean g) := by
  have : Nonempty A := ⟨P.base⟩
  let d := Fintype.card I
  let s := Fintype.card A
  let e : I ≃ Fin d := Fintype.equivFin I
  let e' : A ≃ Fin s := Fintype.equivFin A

  -- The generating chart; name the other coordinates.
  let x := P.y P.base
  have hx : jac P.D x ≠ 0 := P.jac_ne P.base
  obtain ⟨B, L, z, hB, hL, hz, hden, hnum⟩ :=
    named e h P.D x (fun p : A × I => P.y p.1 p.2)
      (fun _ => P.generates _ _) (fun _ => P.y_ne _ _)

  -- Choose a height bound and prepare the estimate parameters.
  obtain ⟨⟨a₀, i₀⟩, -, h0⟩ := Finset.exists_max_image _
    (fun p : A × I => M.height (P.y p.1 p.2)) Finset.univ_nonempty
  let H' := max H (M.height (P.y a₀ i₀))
  have hh' : H ≤ H' := le_max_left ..
  have hm : Modest H H' := (Modest.self h.nonneg).max (P.modest _ _)
  have ht (a i) : M.height (P.y a i) ≤ H' :=
    (h0 (a, i) (Finset.mem_univ _)).trans (le_max_right ..)
  refine minor_of_parameters h hh' hm
    ((hB.max (Limited.natCast d)).max (Limited.natCast s)) hL ?_
  intro n c D hn hbn hc hT hD hl ha
  obtain ⟨⟨hB', hd⟩, hs⟩ := (max_le_iff.mp hbn).imp_left max_le_iff.mp

  -- Encode the charts and their dlog matrices.
  let Y := bundle e' fun a => bundle e (P.y a)
  let η := bundle e' fun a => bundle e fun j => bundle e fun i =>
    ld (P.D j) (P.y a i)
  have hdet (a) : det d (η (idx M e' a)) = P.j a := by
    unfold η
    rw [bundle_apply, det_bundle]
    exact P.jacobian a

  -- Apply the estimate.
  refine he d s n c H' D (Nat.cast_pos.mpr Fintype.card_pos)
    (Nat.cast_pos.mpr Fintype.card_pos)
    (by rwa [M.ofNat_natCast]) (by rwa [M.ofNat_natCast])
    hn hc (h.nonneg.trans hh') hT (by rwa [M.ofNat_natCast])
    (bundle e x) (avoidance e h x (independent hx) ha D) ?_
    _ z _ ?_ hz (Rules.mono hden hB' hl)
    Y η ?_ ?_ ?_ g ?_
  · refine all_idx M e fun i => ?_
    rw [bundle_apply]
    exact ⟨hi _ _, ht _ _⟩
  · rw [det_bundle]
    exact det_diff_ne hx
  · refine all_idx M e' fun a => ?_
    rw [hdet]
    exact P.j_ne _
  · refine all_idx M e' fun a => all_idx M e fun i => ?_
    simp only [Y, bundle_apply]
    exact ⟨hi _ _, P.y_ne a i, ht a i⟩
  · refine all_idx M e' fun a => all_idx M e fun i => ?_
    simp only [Y, bundle_apply]
    refine ⟨_, Rules.mono (hnum (a, i)) hB' hl, all_idx M e (fun j => ?_)⟩
    simp only [η, bundle_apply, ld, mul_div_cancel₀ _ (P.y_ne a i),
      Derivation.leibniz, smul_eq_mul]
  · intro v
    obtain ⟨a, ha⟩ := hg v
    refine ⟨idx M e' a, idx_lt M e' a, ?_⟩
    simpa only [Y, hdet, bundle_apply, cost_bundle] using ha

theorem fullBound_integral (he : Estimate (T M)) (h : Unlimited H) :
    FullBound h True := by
  intro I A _ _ _ P hi g hg
  have : Nonempty A := ⟨P.base⟩
  cases isEmpty_or_nonempty I with
  | inl hempty =>
    -- In zero dimensions this is trivial.
    have g0 : g ≤ 0 := Cost.le_iff.mpr fun v => by
      obtain ⟨a, ha⟩ := hg v
      rw [← P.jacobian a, jac, Matrix.det_isEmpty, M.logAbs_one (K := .rat)] at ha
      exact ha.trans (sub_le_self _ ((Cost.nonneg_iff (M := M) (K := .rat)).mp (full_nonneg _) v))
    exact .of_nonpos h.nonneg (by simpa using M.mean_mono g0)
  | inr _ =>
    let z (a) := M.logAbs (P.j a) - full (P.y a)
    let f := Finset.univ.sup' Finset.univ_nonempty z
    apply (minor_integral he P (hi trivial) f ?_).of_le
    · apply M.mean_mono
      refine Cost.le_iff.mpr fun v => ?_
      obtain ⟨a, ha⟩ := hg v
      have ha' : g v ≤ z a v := by simpa [z] using ha
      exact ha'.trans (Cost.le_iff.mp (Finset.le_sup' z (Finset.mem_univ a)) v)
    · intro v
      simpa [f, z] using (Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun a => z a v)).imp (fun _ => And.right)

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Transfer_JacobianGain
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Gain

Costs in a many-sorted model. The gain for a finite list of charts is the pointwise
maximum of log absolute value (e.g. of a Jacobian determinant) minus a
penalty for the chart. The penalty charges one value-group step in case
some coordinate has nonzero log absolute value.

By convention log absolute value is zero on zero; in intended applications,
coordinates and determinants are nonzero.
-/

section

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Transfer
open ManySortedModel

universe u
variable {C : Type u} {M : ManySortedModel C} [M.Basic] {F : Fam C}
variable [∀ c, Field (F c)] [∀ c, NumberField (F c)] [M.NumberFieldTheory F]
variable {I A : Type} [Fintype I] [Fintype A] [Nonempty A]

section
variable (x : I → M.ty F) (v : M.Place F)

lemma penalty_nonneg : 0 ≤ penalty x :=
  Cost.nonneg_iff.mpr fun v => by
    rw [penalty_apply]
    exact ite_nonneg le_rfl v.step_nonneg

end

variable (J : A → M.ty F) (y : A → I → M.ty F) (v : M.Place F)

lemma exists_chart : ∃ a, gain J y v = M.logAbs (J a) v - penalty (y a) v := by
  rw [gain_apply]
  exact (Finset.exists_mem_eq_sup' ..).imp fun _ => And.right

end OAI.NumberTheory.EffectiveVojta.Transfer
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Transfer_RationalJacobian
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Rational logarithmic Jacobian bound

For a purely transcendental field embedding into the internal rationals of
a model; assume height control, small constants and independence of the image
of its basis over the small field. For any finite family of charts, the mean
net gain (log absolute value of Jacobian determinant, minus one-step penalty,
pointwise maximum over the charts) is bounded above by little-o of the height
scale.
-/

noncomputable section

section

namespace OAI.NumberTheory.EffectiveVojta.Transfer

open Module IntermediateField

universe u

def RationalLogJacobianBound {C : Type u} (M : ManySortedModel C) [M.Basic] [M.NumberFieldTheory .rat] : Prop :=
  ∀ (H : M.R) (h : Unlimited H)
    {k E : Type} [Field k] [CharZero k] [Field E] [Algebra k E] (φ : E →+* M.Q),
    (∀ z : k, φ (algebraMap k E z) ∈ M.smallField .rat h) →
    (∀ z : E, Modest H (M.height (φ z))) →
  ∀ {I : Type} [Fintype I] [DecidableEq I] (x : I → E),
    AlgebraicIndependent k x →
    AlgebraicIndependent (M.smallField .rat h) (φ ∘ x) →
    adjoin k (Set.range x) = ⊤ →
  ∀ (b : Basis I E Ω[E⁄k])
    {A : Type} [Fintype A] [Nonempty A]
    (y : A → I → E) (J : A → E),
    (∀ a, J a = b.det (fun i => OAI.NumberTheory.Vojta.Geometry.dlog k (y a i))) →
    (∀ a, J a ≠ 0) →
    Minor H (M.mean (gain (φ ∘ J) (fun a i => φ (y a i))))

end OAI.NumberTheory.EffectiveVojta.Transfer
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Transfer_TruncatedPenalty
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.pull_zero _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# From full to truncated penalties via an expansion

Choose one auxiliary target to round away all finite-place log terms in shifted
coordinates, up to small error; for the auxiliary coordinate itself we only pay
the one-step penalty (up to small error).
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Rational

open ManySortedModel

universe u

variable {C : Type u} {M : ManySortedModel C} [M.Basic] [M.NumberFieldTheory .rat] {H : M.R}

namespace Truncate

/-- Given costs `c a` and local eligibility conditions (`d a` nonpositive),
select a cost `f` that pointwise agrees with some eligible `c a`. It matters
that the new cost still belongs to the internal cost space. -/
theorem selectCost {A : Type} [Fintype A] [Nonempty A]
    (c d : A → M.Cost .rat) (hc : ∀ a, 0 ≤ c a)
    (hd : ∀ v, ∃ a, d a v ≤ 0) :
    ∃ f : M.Cost .rat, ∀ v, ∃ a, d a v ≤ 0 ∧ f v = c a v := by
  choose m hm using fun a => M.exists_mask (c a) (d a)
  refine ⟨Finset.univ.sup' Finset.univ_nonempty (fun a => c a - m a), fun v => ?_⟩
  simp only [Cost.sup'_apply, Cost.sub_apply]
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun a => c a v - m a v)
  rcases le_or_gt (d a v) 0 with h|h
  · exact ⟨a, h, by rw [ha, hm a, ite_eq_right (not_lt.mpr h), sub_zero]⟩
  · obtain ⟨b, hb⟩ := hd v
    refine ⟨b, hb, le_antisymm ?_ ?_⟩
    · rw [ha, hm a, ite_eq_left h, sub_self]
      exact (Cost.nonneg_iff (M := M) (K := .rat)).mp (hc _) v
    · refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ b))
      rw [hm b, ite_eq_right (not_lt.mpr hb), sub_zero]

variable {h : Unlimited H} {I A : Type} [Fintype I] [DecidableEq I] (P : Menu h I A)

theorem mass [Fintype A] {g : M.Cost .rat}
    (hg : ∀ v, ∃ a, g v ≤ M.logAbs (P.j a) v - penalty (P.y a) v) :
    ∃ f : M.Cost .rat, (∀ v, 0 ≤ f v) ∧ Modest H (M.mean f) ∧
      ∀ v, ∃ a, g v ≤ M.logAbs (P.j a) v - penalty (P.y a) v ∧ f v = full (P.y a) v := by
  have : Nonempty A := ⟨P.base⟩
  let c (a) := full (P.y a)
  have hc (a) : 0 ≤ c a := full_nonneg _
  let d (a) := g - (M.logAbs (P.j a) - penalty (P.y a))
  obtain ⟨f, hf⟩ := selectCost c d hc (by simpa only [d, Cost.sub_apply, sub_nonpos] using hg)
  have hf0 (v) : 0 ≤ f v := by
    obtain ⟨a, -, e⟩ := hf v
    rw [e]
    exact (Cost.nonneg_iff (M := M) (K := .rat)).mp (hc a) v
  refine ⟨f, hf0, ?_, by simpa only [d, c, Cost.sub_apply, sub_nonpos] using hf⟩

  have hle : f ≤ ∑ a, c a := Cost.le_iff.mpr fun v => by
    obtain ⟨a, -, e⟩ := hf v
    rw [e]
    exact Cost.le_iff.mp (Finset.single_le_sum (fun i _ => hc i) (Finset.mem_univ a)) v
  refine Modest.of_le ?_ (M.mean_nonneg ((Cost.nonneg_iff (M := M) (K := .rat)).mpr hf0))
    (M.mean_mono hle)
  simp only [mean_sum]
  exact Modest.sum fun a _ =>
    Modest.of_le
      (Modest.sum (fun i _ => (Limited.ofNat 2).mul_modest (P.modest a i)))
      (M.mean_nonneg (hc _)) (mean_full_le _)

abbrev box (N : ℕ) := Set.Icc (-(N : ℤ)) N

lemma box_nonempty (N : ℕ) : Nonempty (box N) := ⟨⟨0, by simp, by simp⟩⟩

def expand (N : ℕ) : Expansion P Unit (I → box N) where
  key _ _ := ()
  n p i := p.2 i
  w _ _ := 1
  w_ne _ _ := one_ne_zero
  w_mem _ _ := one_mem _
  w_mod _ _ := one_mem _

lemma move (v : M.Place .rat) {x r : M.Q} (hx : x ≠ 0) (hr : r ≠ 0) (n : ℤ) :
    M.logAbs (x * r ^ n) v = M.logAbs x v + n * M.logAbs r v := by
  rw [M.logAbs_mul hx (zpow_ne_zero _ hr), Cost.add_apply,
    M.logAbs_apply (r ^ n), M.logAbs_apply r, map_zpow₀]
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast, M.log_pow]
  | negSucc n =>
      rw [zpow_negSucc, M.log_inv, M.log_pow, Int.cast_negSucc, Nat.cast_succ, neg_mul]

variable [Finishing M] {N : ℕ}

omit [M.NumberFieldTheory .rat] in
/-- Small internal integer coefficients are standard. -/
lemma in_box {n : M.Z} (lo : -(N : M.Z) ≤ n) (hi : n ≤ N) :
    ∃ z : box N, (z.val : M.R) = M.ofInt n := by
  have hl : Limited (M.ofInt n : M.R) := by
    refine (Limited.natCast N).neg.of_le_of_le (Limited.natCast N) ?_ ?_
    · simpa [M.ofInt_neg] using M.ofInt_le.mpr lo
    · simpa using M.ofInt_le.mpr hi
  obtain ⟨z, rfl⟩ := Finishing.integer hl
  rw [← Int.cast_natCast (R := M.Z), ← Int.cast_neg, Int.cast_le] at lo
  rw [← Int.cast_natCast (R := M.Z), Int.cast_le] at hi
  exact ⟨⟨z, lo, hi⟩, (M.ofInt_intCast _).symm⟩

lemma auxiliary (hN : 0 < N) {f : M.Cost .rat} (hf : ∀ v, 0 ≤ f v) :
    ∃ r : M.Q, r ≠ 0 ∧ M.height r ≤ M.mean f ∧
      ∀ v a, f v = full (P.y a) v →
        ∃ b, full ((expand P N).coords (fun _ => r) (a, b)) v ≤
          penalty (P.y a) v + ((Fintype.card I + 1 : M.R) / N) * f v := by
  obtain ⟨r, hr, hh, hs⟩ := AuxiliaryLaws.rounding f hf N (Nat.cast_pos.mpr hN)
  simp only [ofInt_natCast] at hs
  refine ⟨r, hr, hh, fun v a he => ?_⟩
  by_cases hv : v.IsInf
  · have : Nonempty (box N) := box_nonempty N
    refine ⟨Classical.ofNonempty, ?_⟩
    rw [full_inf _ hv, he, full_inf _ hv, mul_zero, add_zero]
    exact (Cost.nonneg_iff (M := M) (K := .rat)).mp (penalty_nonneg _) v

  obtain ⟨h1, h2, h3⟩ := hs v hv
  have hd : |M.logAbs r v| ≤ penalty (P.y a) v + f v / N := by
    rw [penalty_apply _ v]
    split
    · rename_i hz
      simp [full_fin _ hv, hz] at he
      simpa [he] using h1
    · exact h2

  have shift (i : I) : ∃ z : box N, |M.logAbs (P.y a i * r ^ z.val) v| ≤ f v / N := by
    have hi : |M.logAbs (P.y a i) v| ≤ f v := by
      rw [he, full_fin _ hv]
      exact Finset.single_le_sum (f := fun i => |M.logAbs (P.y a i) v|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    obtain ⟨n, hlo, hhi, hn⟩ := h3 _ hi
    obtain ⟨z, ez⟩ := in_box hlo hhi
    exact ⟨z, by rwa [move v (P.y_ne _ _) hr, ez]⟩
  choose b hb using shift
  refine ⟨b, ?_⟩
  rw [full_fin _ hv, Fintype.sum_sum_type]
  simp only [expand, Expansion.coords, Expansion.z, Sum.elim_inl, Sum.elim_inr, one_mul,
    Fintype.sum_unique]
  refine (add_le_add (Finset.sum_le_sum (fun i _ => hb i)) hd).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact le_of_eq (by ring)

end Truncate

open Truncate
variable {h : Unlimited H} {I A : Type} [Fintype I] [DecidableEq I]

/-- Mean gain bound with one-step penalty. -/
theorem truncated [Finishing M] [Fintype A] (hb : FullBound h False) (P : Menu h I A)
    (g : M.Cost .rat)
    (hg : ∀ v, ∃ a, g v ≤ M.logAbs (P.j a) v - penalty (P.y a) v) :
    Minor H (M.mean g) := by
  obtain ⟨f, hf, hm, he⟩ := mass P hg
  let C₀ : M.R := Fintype.card I + 1
  have hC : Limited C₀ := (Limited.natCast _).add Limited.one
  refine minor_of_error h (hC.mul_modest hm) fun N hN => ?_
  obtain ⟨r, hr, hh, hs⟩ := auxiliary P hN hf
  have : Nonempty (box N) := box_nonempty _
  have ev : Minor H (M.mean (g - (C₀ / N) • f)) := by
    refine (expand P N).compare hb (r := fun _ => r)
      (fun _ => hr) (fun _ => hm.of_le (M.height_nonneg _) hh) False.elim ?_
    intro v
    obtain ⟨a, ha, ea⟩ := he v
    obtain ⟨b, hcost⟩ := hs v a ea
    refine ⟨(a, b), ?_⟩
    rw [Cost.sub_apply, Cost.smul_apply]
    change _ ≤ M.logAbs (P.j a) v - _
    unfold C₀
    linarith only [ha, hcost]
  simpa only [mean_sub, mean_smul, div_mul_eq_mul_div] using ev

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Transfer_RationalJacobianBound
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# From the integer estimate to the rational logarithmic Jacobian bound

Clear denominators in the integral estimate and apply an auxiliary
expansion to pass from the full penalty to the one-step penalty.
-/

noncomputable section

section

namespace OAI.NumberTheory.EffectiveVojta.Transfer

open ManySortedModel Rational

universe u

variable {C : Type u}

theorem Rational.of_integral {M : ManySortedModel C} [M.Basic] [M.NumberFieldTheory .rat] [Finishing M]
    (hb : ∀ {H : M.R} (h : Unlimited H), FullBound h True) :
    RationalLogJacobianBound M := by
  intro H h k E _ _ _ _ φ hk hm I _ _ x hx hi hg b A _ _ y J hJ hn
  have heq : J = _ := funext hJ
  subst J
  obtain ⟨D, hd⟩ := det_directions φ (small h) hk hg hi b
  let y' (a : Option A) := a.elim x y
  let P : Menu h I (Option A) := {
    D := D
    y := fun a i => φ (y' a i)
    j := fun a => φ (b.det (fun i => OAI.NumberTheory.Vojta.Geometry.dlog k (y' a i)))
    base := none
    jacobian := fun a => (hd (y' a)).symm
    j_ne := fun a => by
      apply (map_ne_zero _).mpr
      cases a with
      | none => exact det_ne b hx
      | some a => exact hn a
    generates := fun _ _ => generated φ (small h) hk hg _
    modest := fun _ _ => hm _
  }
  refine truncated (fullBound (hb h)) P _ (fun v => ?_)
  obtain ⟨a, e⟩ := exists_chart (φ ∘ (fun a => b.det (fun i => OAI.NumberTheory.Vojta.Geometry.dlog k (y a i))))
    (fun a i => φ (y a i)) v
  exact ⟨some a, e.le⟩

end OAI.NumberTheory.EffectiveVojta.Transfer
end
end
end


