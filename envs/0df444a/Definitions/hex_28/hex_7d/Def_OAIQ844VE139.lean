-- Prove2me | Definitions.hex_28.hex_7d.Def_OAIQ844VE139
-- name    : OAIQ844VE139
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T17:38:11.519053+00:00
-- url     : https://prove2.me/theorems/287de218-d40f-54c5-a0e0-e97363845465
-- title:
--   Definitions bundle OAIQ844VE139 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 585 declarations of OpenAI's Lean: 472 definitions and 113 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.Stage.B`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.Stage.C`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.Stage.U`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.Stage.diff`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.Stage.helpers`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.Stage.shift`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.Stage.spike`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.Stage.stack`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_156`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_193`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_301`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_399`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_432`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_434`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_437`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_442`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_455`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_479`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_491`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_499`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_500`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_524`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_529`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_544`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_552`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_565`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_577`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_592`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_602`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_609`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_618`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_638`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_644`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_645`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_651`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_661`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_664`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_666`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_669`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.ec4604_2880_1_672` and 432 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_AsymptoticEstimates`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/AsymptoticEstimates.lean), [`EffectiveVojta_Obstruction_CongruenceCostBound`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/CongruenceCostBound.lean), [`EffectiveVojta_Obstruction_CostContradiction`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/CostContradiction.lean), [`EffectiveVojta_Obstruction_DecoderTest`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/DecoderTest.lean), [`EffectiveVojta_Obstruction_HelperAndTargetStacks`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HelperAndTargetStacks.lean), [`EffectiveVojta_Obstruction_IntegralStackSizes`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/IntegralStackSizes.lean), [`EffectiveVojta_Obstruction_ObstructionOfNetworks`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ObstructionOfNetworks.lean), [`EffectiveVojta_Obstruction_StackBounds`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/StackBounds.lean), [`Vojta_Geometry_Jacobian_PowerSplitting`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Geometry/Jacobian/PowerSplitting.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE110`, `OAIQ844VE119`, `OAIQ844VE120`, `OAIQ844VE121`, `OAIQ844VE122` and `OAIQ844VE123` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE161`, `OAIQ844VE162` and `OAIQ844VE163`.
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
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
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
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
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
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Finite.GaloisField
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
import Mathlib.RingTheory.Congruence.Defs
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
import Definitions.hex_54.hex_ca.Def_OAIQ844VE110
import Definitions.hex_17.hex_27.Def_OAIQ844VE119
import Definitions.hex_1d.hex_21.Def_OAIQ844VE120
import Definitions.hex_c9.hex_4a.Def_OAIQ844VE121
import Definitions.hex_52.hex_94.Def_OAIQ844VE122
import Definitions.hex_22.hex_f8.Def_OAIQ844VE123

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_HelperAndTargetStacks
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The helper and target stacks

Same layout as in the earlier many-target obstruction. We use:
* `U`, containing the difference at each helper (target block zero);
* `B`, with just the target difference;
* `C`, with just the target first probe.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.Stage

open OAI.NumberTheory.ABC.Cost OAI.NumberTheory.Transcendence.Tensor

variable {P : ProbeParameters} {T : ℕ} (d : Stage P T)

/-- Stack transports tensored with their probe blocks, masks copied. -/
def stack (z : d.Blocks) : d.Index → ℤ :=
  fun ((a, x, (i, _, y, c), b), r) =>
    if a = d.minus ∘ x ∧ b = d.plus ∘ y then d.coeff i y x * z i r c else 0

lemma stack_apply (z : d.Blocks) (a x i u y c b r) :
    d.stack z ((a, x, (i, u, y, c), b), r) =
      if a = d.minus ∘ x ∧ b = d.plus ∘ y then d.coeff i y x * z i r c else 0 := rfl

/-- Works for embedding in ℚ or reduction at `p`. -/
lemma cast_stack_apply {k : Type} [CommRing k]
    (z : d.Blocks) (a x i u y c b r) :
    (Int.castRingHom k ∘ d.stack z) ((a, x, (i, u, y, c), b), r) =
      if a = d.minus ∘ x ∧ b = d.plus ∘ y then
        (∏ j, (d.R i j (y j) (x j) : k)) * (z i r c : k)
      else 0 := by
  simp only [Function.comp_apply, stack_apply, Int.coe_castRingHom,
    apply_ite Int.cast, coeff, Int.cast_mul, Int.cast_prod, Int.cast_zero]

/-- Probe difference. -/
def diff : d.Blocks :=
  fun i => d.probe i false - d.probe i true

/-- Differences except at target. -/
def helpers : d.Blocks :=
  fun i => if i = P.star then 0 else d.diff i

/-- Just one block, at target. -/
def spike (z : Matrix d.Row d.Col ℤ) : d.Blocks :=
  fun i => if i = P.star then z else 0

/-- Helper stack. -/
def U : d.Index → ℤ :=
  d.stack d.helpers

/-- Target difference stack. -/
def B : d.Index → ℤ :=
  d.stack (d.spike (d.diff P.star))

/-- Target first probe stack. -/
def C : d.Index → ℤ :=
  d.stack (d.spike (d.probe P.star false))

end OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.Stage
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_AsymptoticEstimates
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Size estimates at large degree

For fixed parameters and polynomial size bounds, the budget `ζ T H` eventually
dominates the logarithmic size of every marked tensor layout. The sum of the
logarithms of the simulation moduli eventually exceeds the height allowance
for one distinguished probe.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost

open OAI.NumberTheory.ABC Filter
open Fintype (card)
open Real (exp log)

variable (P : ProbeParameters)

theorem ec4604_2031_1_312 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4604_2031_1_193 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4604_2031_1_193 P) (ec4604_2031_1_191 P).1

theorem ec4604_2031_1_394 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec4604_2031_1_271 P T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 3) (ec4604_2031_1_232 P T))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec4604_2031_1_271 P T) (ec4604_2031_1_232 P T) Bool.false (nat_lit 3) (nat_lit 0) (ec4604_2031_1_269 P T)

theorem ec4604_2031_1_451 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec4604_2031_1_3 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec4604_2031_1_24 P).2.1 (ec4604_2031_1_450 P)

theorem ec4604_2031_1_762 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec4604_2031_1_271 P T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 3) (ec4604_2031_1_232 P T))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec4604_2031_1_394 P T

theorem ec4604_2031_1_787 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2031_1_462 P T m) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) ↦ ec4604_2031_1_474 P T m

theorem ec4604_2031_1_797 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), Not (@LE.le.{0} Real Real.instLE (ec4604_2031_1_295 P T m) (ec4604_2031_1_199 P T)) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4604_2031_1_792 P T m) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) (h : Not (@LE.le.{0} Real Real.instLE (ec4604_2031_1_295 P T m) (ec4604_2031_1_199 P T))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4604_2031_1_754 P T) (ec4604_2031_1_792 P T m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 20) ec4604_2031_1_26 (ec4604_2031_1_769 P T) ec4604_2031_1_143 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4604_2031_1_754 P T) (nat_lit 0) ec4604_2031_1_50 (ec4604_2031_1_766 P T) (ec4604_2031_1_757 P T) (nat_lit 3) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec4604_2031_1_773 P T Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec4604_2031_1_763 P T) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4604_2031_1_770 P T) (nat_lit 0) ec4604_2031_1_80 (ec4604_2031_1_759 P T) (ec4604_2031_1_779 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4604_2031_1_767 P T) (ec4604_2031_1_770 P T) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec4604_2031_1_768 P T) (ec4604_2031_1_46 P)).2.2.2.2.1 (ec4604_2031_1_774 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4604_2031_1_46 P) (ec4604_2031_1_451 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec4604_2031_1_770 P T) (ec4604_2031_1_767 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec4604_2031_1_768 P T) (ec4604_2031_1_107 P) (ec4604_2031_1_46 P) (ec4604_2031_1_770 P T) (ec4604_2031_1_767 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec4604_2031_1_120 P T (ec4604_2031_1_107 P)) (ec4604_2031_1_770 P T) (ec4604_2031_1_782 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec4604_2031_1_768 P T) (ec4604_2031_1_107 P) (ec4604_2031_1_780 P T) (ec4604_2031_1_144 P) (ec4604_2031_1_782 P T) (ec4604_2031_1_765 P T) (ec4604_2031_1_118 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (ec4604_2031_1_101 T) (ec4604_2031_1_144 P) (ec4604_2031_1_777 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec4604_2031_1_107 P) (ec4604_2031_1_101 T) ec4604_2031_1_42 (ec4604_2031_1_101 T) (ec4604_2031_1_102 T)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec4604_2031_1_107 P) (ec4604_2031_1_768 P T) (ec4604_2031_1_144 P) (ec4604_2031_1_780 P T) (ec4604_2031_1_782 P T) (ec4604_2031_1_118 P) (ec4604_2031_1_765 P T) (ec4604_2031_1_2 P (ec4604_2031_1_144 P) (ec4604_2031_1_101 T) (ec4604_2031_1_777 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec4604_2031_1_107 P) ec4604_2031_1_42 (ec4604_2031_1_101 T) (ec4604_2031_1_101 T) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec4604_2031_1_101 T)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec4604_2031_1_767 P T)) (ec4604_2031_1_169 P))))) (ec4604_2031_1_781 P T))) (ec4604_2031_1_796 P T m h)

theorem ec4604_2031_1_798 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), Not (@LE.le.{0} Real Real.instLE (ec4604_2031_1_295 P T m) (ec4604_2031_1_199 P T)) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4604_2031_1_21 m) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) (h : Not (@LE.le.{0} Real Real.instLE (ec4604_2031_1_295 P T m) (ec4604_2031_1_199 P T))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec4604_2031_1_21 m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec4604_2031_1_21 m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec4604_2031_1_792 P T m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec4604_2031_1_21 m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4604_2031_1_775 P T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec4604_2031_1_792 P T m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec4604_2031_1_791 P T m).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 16) ec4604_2031_1_34 (ec4604_2031_1_348 P T) (Nat.add ec4604_2031_1_97 ec4604_2031_1_104) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4604_2031_1_775 P T) (nat_lit 0) ec4604_2031_1_56 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec4604_2031_1_760 P T)) (ec4604_2031_1_772 P T (nat_lit 1) (ec4604_2031_1_775 P T) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec4604_2031_1_761 P T)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec4604_2031_1_760 P T) ec4604_2031_1_97 ec4604_2031_1_104 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec4604_2031_1_760 P T) ec4604_2031_1_87 Bool.false (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec4604_2031_1_760 P T) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4604_2031_1_758 P T) (nat_lit 0) ec4604_2031_1_74 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec4604_2031_1_760 P T)) (ec4604_2031_1_771 P T ec4604_2031_1_9 (ec4604_2031_1_758 P T) (ec4604_2031_1_764 P T) (ec4604_2031_1_756 P T)) ((ec4604_2031_1_227 P T).1 (ec4604_2031_1_312 P) (ec4604_2031_1_774 P T)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec4604_2031_1_760 P T) (ec4604_2031_1_778 P T) (ec4604_2031_1_775 P T) ec4604_2031_1_85 ec4604_2031_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec4604_2031_1_760 P T) (ec4604_2031_1_758 P T) ec4604_2031_1_71 (nat_lit 3) (ec4604_2031_1_772 P T ec4604_2031_1_9 (ec4604_2031_1_758 P T) (ec4604_2031_1_764 P T) (ec4604_2031_1_756 P T))) (ec4604_2031_1_771 P T (nat_lit 1) (ec4604_2031_1_775 P T) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec4604_2031_1_761 P T)) (ec4604_2031_1_762 P T))))) (ec4604_2031_1_797 P T m h))

theorem ec4604_2031_1_799 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), Not (@LE.le.{0} Real Real.instLE (ec4604_2031_1_295 P T m) (ec4604_2031_1_199 P T)) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4604_2031_1_758 P T) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) (h : Not (@LE.le.{0} Real Real.instLE (ec4604_2031_1_295 P T m) (ec4604_2031_1_199 P T))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec4604_2031_1_758 P T) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec4604_2031_1_758 P T) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec4604_2031_1_790 P T m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec4604_2031_1_38 m (ec4604_2031_1_758 P T)).2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules m).1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 16) ec4604_2031_1_34 (ec4604_2031_1_367 P T m) (Nat.add ec4604_2031_1_87 ec4604_2031_1_112) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4604_2031_1_790 P T m) (nat_lit 0) ec4604_2031_1_56 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec4604_2031_1_784 P T m)) (ec4604_2031_1_789 P T m (nat_lit 1) (ec4604_2031_1_790 P T m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec4604_2031_1_788 P T m)) (nat_lit 2) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec4604_2031_1_784 P T m) ec4604_2031_1_87 ec4604_2031_1_112 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec4604_2031_1_784 P T m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4604_2031_1_792 P T m) (nat_lit 0) ec4604_2031_1_74 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec4604_2031_1_784 P T m)) (ec4604_2031_1_794 P T m ec4604_2031_1_9 (ec4604_2031_1_792 P T m) (ec4604_2031_1_793 P T m) (ec4604_2031_1_795 P T m)) (ec4604_2031_1_797 P T m h)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec4604_2031_1_784 P T m) (ec4604_2031_1_792 P T m) (ec4604_2031_1_785 P T m) ec4604_2031_1_71 ec4604_2031_1_77 (ec4604_2031_1_789 P T m ec4604_2031_1_9 (ec4604_2031_1_792 P T m) (ec4604_2031_1_793 P T m) (ec4604_2031_1_795 P T m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec4604_2031_1_784 P T m) (ec4604_2031_1_790 P T m) ec4604_2031_1_49 (nat_lit 3) (ec4604_2031_1_794 P T m (nat_lit 1) (ec4604_2031_1_790 P T m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec4604_2031_1_788 P T m))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec4604_2031_1_21 m) (ec4604_2031_1_775 P T) (ec4604_2031_1_778 P T) (ec4604_2031_1_792 P T m) (ec4604_2031_1_785 P T m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec4604_2031_1_792 P T m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec4604_2031_1_21 m) (nat_lit 3) (ec4604_2031_1_758 P T) (ec4604_2031_1_790 P T m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec4604_2031_1_790 P T m))) (ec4604_2031_1_762 P T))))))

theorem ec4604_2031_1_800 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), Not (@LE.le.{0} Real Real.instLE (ec4604_2031_1_295 P T m) (ec4604_2031_1_199 P T)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_103 P) (ec4604_2031_1_95 P T)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) (h : Not (@LE.le.{0} Real Real.instLE (ec4604_2031_1_295 P T m) (ec4604_2031_1_199 P T))) ↦ (ec4604_2031_1_776 P T).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4604_2031_1_46 P) (ec4604_2031_1_107 P) (ec4604_2031_1_451 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec4604_2031_1_107 P) (ec4604_2031_1_46 P) (ec4604_2031_1_169 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec4604_2031_1_768 P T) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec4604_2031_1_768 P T) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec4604_2031_1_758 P T) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec4604_2031_1_755 P T).1 (ec4604_2031_1_312 P)) (ec4604_2031_1_799 P T m h)))

theorem ec4604_2031_1_801 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat), @LE.le.{0} Nat instLENat m (OAI.NumberTheory.ABC.Scale.mstar (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) → Not (@LE.le.{0} Real Real.instLE (ec4604_2031_1_295 P T m) (ec4604_2031_1_199 P T)) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T m : Nat) (hm : @LE.le.{0} Nat instLENat m (OAI.NumberTheory.ABC.Scale.mstar (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))) (h : Not (@LE.le.{0} Real Real.instLE (ec4604_2031_1_295 P T m) (ec4604_2031_1_199 P T))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 3226793415307388) ec4604_2031_1_195 (ec4604_2031_1_458 P T m) (Nat.add ec4604_2031_1_478 ec4604_2031_1_479) (ec4604_2031_1_787 P T m ec4604_2031_1_478 ec4604_2031_1_479 Bool.true Bool.true (ec4604_2031_1_787 P T m ec4604_2031_1_442 ec4604_2031_1_453 Bool.true Bool.false (ec4604_2031_1_787 P T m ec4604_2031_1_417 ec4604_2031_1_428 Bool.true Bool.false (ec4604_2031_1_787 P T m ec4604_2031_1_397 ec4604_2031_1_366 Bool.true Bool.true (ec4604_2031_1_787 P T m ec4604_2031_1_379 ec4604_2031_1_213 Bool.false Bool.true (ec4604_2031_1_783 P T m ec4604_2031_1_378 Bool.false (nat_lit 12799) (ec4604_2031_1_524 P T m (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec4604_2031_1_40 P) (ec4604_2031_1_239 P) (OAI.NumberTheory.ABC.Scale.mstar_le (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4604_2031_1_21 m) (ec4604_2031_1_40 P) (ec4604_2031_1_798 P T m h) (ec4604_2031_1_786 P m hm))))) (ec4604_2031_1_648 P T m)) (ec4604_2031_1_741 P T m)) (ec4604_2031_1_748 P T m)) (ec4604_2031_1_751 P T m)) (ec4604_2031_1_753 P T m (ec4604_2031_1_787 P T m ec4604_2031_1_436 ec4604_2031_1_437 Bool.true Bool.true (ec4604_2031_1_787 P T m ec4604_2031_1_419 ec4604_2031_1_414 Bool.true Bool.false (ec4604_2031_1_715 P T m (ec4604_2031_1_783 P T m ec4604_2031_1_380 Bool.false (nat_lit 12799) (ec4604_2031_1_733 P T m ((ec4604_2031_1_791 P T m).2.2.2.2.1 (ec4604_2031_1_797 P T m h))))) (ec4604_2031_1_787 P T m ec4604_2031_1_351 ec4604_2031_1_389 Bool.false Bool.false (ec4604_2031_1_783 P T m ec4604_2031_1_349 Bool.false (nat_lit 12799) (ec4604_2031_1_649 P T m (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec4604_2031_1_21 m) (ec4604_2031_1_40 P) (ec4604_2031_1_786 P m hm) (ec4604_2031_1_798 P T m h)))) (ec4604_2031_1_783 P T m ec4604_2031_1_387 Bool.false (nat_lit 12799) (ec4604_2031_1_724 P T m ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec4604_2031_1_775 P T) (ec4604_2031_1_758 P T) Bool.false (nat_lit 3) (nat_lit 1) (ec4604_2031_1_269 P T) (@Eq.refl.{1} Bool Bool.true)).1 (ec4604_2031_1_799 P T m h)))))) (ec4604_2031_1_787 P T m ec4604_2031_1_421 ec4604_2031_1_416 Bool.false Bool.true (ec4604_2031_1_787 P T m ec4604_2031_1_393 ec4604_2031_1_388 Bool.false Bool.false (ec4604_2031_1_783 P T m ec4604_2031_1_391 Bool.false (nat_lit 12799) (ec4604_2031_1_719 P T m ((ec4604_2031_1_755 P T).2.2.2.2.2.1 (ec4604_2031_1_799 P T m h)))) (ec4604_2031_1_783 P T m ec4604_2031_1_386 Bool.false (nat_lit 12799) (ec4604_2031_1_725 P T m ((ec4604_2031_1_776 P T).2.2.2.2.2.2.2.2.2.2.1 (ec4604_2031_1_800 P T m h))))) (ec4604_2031_1_787 P T m ec4604_2031_1_392 ec4604_2031_1_363 Bool.false Bool.true (ec4604_2031_1_783 P T m ec4604_2031_1_390 Bool.false (nat_lit 12799) (ec4604_2031_1_714 P T m ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec4604_2031_1_754 P T) (ec4604_2031_1_770 P T) Bool.false (nat_lit 1) (nat_lit 4) (ec4604_2031_1_245 P T) (@Eq.refl.{1} Bool Bool.true)).1 (ec4604_2031_1_800 P T m h)))) (ec4604_2031_1_783 P T m ec4604_2031_1_357 Bool.true (nat_lit 12799) (ec4604_2031_1_613 P T m (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec4604_2031_1_754 P T) (ec4604_2031_1_792 P T m) (ec4604_2031_1_796 P T m h) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 20) ec4604_2031_1_26 (ec4604_2031_1_769 P T) ec4604_2031_1_143 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4604_2031_1_754 P T) (nat_lit 0) ec4604_2031_1_50 (ec4604_2031_1_766 P T) (ec4604_2031_1_757 P T) (nat_lit 3) (@Eq.refl.{1} Bool Bool.true) (ec4604_2031_1_773 P T Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec4604_2031_1_763 P T) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4604_2031_1_770 P T) (nat_lit 0) ec4604_2031_1_80 (ec4604_2031_1_759 P T) (ec4604_2031_1_779 P T) (ec4604_2031_1_800 P T m h)) (ec4604_2031_1_781 P T))))))))))) (@Eq.refl.{1} Bool Bool.true)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- Multiples of the helper budget are negligible on the target scale,
even at maximum test length. -/
lemma helperHeight_small (T : ℕ) {m : ℕ} (hm : m ≤ P.σ.mstar) :
    m * (3 * helperHeight P T) ≤ P.σ.zeta * (T * P.H) / 4 := by
  exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec4604_2031_1_295 P T m) (ec4604_2031_1_199 P T)) (ec4604_2031_1_801 P T m hm))

lemma helper_nonempty : Nonempty (Helper P) := by
  rw [← Fintype.card_pos_iff, count]
  exact Nat.sub_pos_of_lt P.σ.N_gt_one

@[reducible] noncomputable def ec4604_2880_1_156 :
    Nat :=
  ec4604_2880_1_105 (nat_lit 1)

@[reducible] noncomputable def ec4604_2880_1_193 :
    Nat :=
  ec4604_2880_1_105 ec4604_2880_1_30

@[reducible] noncomputable def ec4604_2880_1_301 :
    Nat :=
  Nat.add ec4604_2880_1_193 ec4604_2880_1_156

theorem ec4604_2880_1_383 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec4604_2880_1_375 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec4604_2880_1_379 P).1

@[reducible] noncomputable def ec4604_2880_1_399 :
    Nat :=
  Nat.add ec4604_2880_1_301 ec4604_2880_1_228

@[reducible] noncomputable def ec4604_2880_1_432 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec4604_2880_1_411

@[reducible] noncomputable def ec4604_2880_1_434 :
    Nat :=
  ec4604_2880_1_403 ec4604_2880_1_19

@[reducible] noncomputable def ec4604_2880_1_437 :
    Nat :=
  ec4604_2880_1_403 ec4604_2880_1_57

@[reducible] noncomputable def ec4604_2880_1_442 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 43556142965880026611607527793020388769783)) ec4604_2880_1_423

@[reducible] noncomputable def ec4604_2880_1_455 :
    Nat :=
  ec4604_2880_1_403 ec4604_2880_1_94

@[reducible] noncomputable def ec4604_2880_1_479 :
    Nat :=
  ec4604_2880_1_403 ec4604_2880_1_142

@[reducible] noncomputable def ec4604_2880_1_491 :
    Nat :=
  ec4604_2880_1_403 ec4604_2880_1_194

@[reducible] noncomputable def ec4604_2880_1_499 :
    Nat :=
  Nat.add ec4604_2880_1_201 ec4604_2880_1_399

@[reducible] noncomputable def ec4604_2880_1_500 :
    Nat :=
  Nat.mul (nat_lit 10) ec4604_2880_1_479

@[reducible] noncomputable def ec4604_2880_1_524 :
    Nat :=
  ec4604_2880_1_403 ec4604_2880_1_261

@[reducible] noncomputable def ec4604_2880_1_529 :
    Nat :=
  ec4604_2880_1_403 ec4604_2880_1_281

@[reducible] noncomputable def ec4604_2880_1_544 :
    Nat :=
  ec4604_2880_1_403 ec4604_2880_1_286

@[reducible] noncomputable def ec4604_2880_1_552 :
    Nat :=
  ec4604_2880_1_403 ec4604_2880_1_306

@[reducible] noncomputable def ec4604_2880_1_565 :
    Nat :=
  ec4604_2880_1_403 ec4604_2880_1_318

@[reducible] noncomputable def ec4604_2880_1_577 :
    Nat :=
  ec4604_2880_1_403 ec4604_2880_1_338

@[reducible] noncomputable def ec4604_2880_1_592 :
    Nat :=
  ec4604_2880_1_403 ec4604_2880_1_353

@[reducible] noncomputable def ec4604_2880_1_602 :
    Nat :=
  ec4604_2880_1_403 ec4604_2880_1_364

@[reducible] noncomputable def ec4604_2880_1_609 :
    Nat :=
  ec4604_2880_1_403 ec4604_2880_1_373

@[reducible] noncomputable def ec4604_2880_1_618 :
    Nat :=
  ec4604_2880_1_403 ec4604_2880_1_387

@[reducible] noncomputable def ec4604_2880_1_638 :
    Nat :=
  Nat.add ec4604_2880_1_415 ec4604_2880_1_437

@[reducible] noncomputable def ec4604_2880_1_644 :
    Nat :=
  ec4604_2880_1_27 ec4604_2880_1_638

@[reducible] noncomputable def ec4604_2880_1_645 :
    Nat :=
  Nat.add ec4604_2880_1_451 ec4604_2880_1_434

@[reducible] noncomputable def ec4604_2880_1_651 :
    Nat :=
  ec4604_2880_1_25 ec4604_2880_1_645

@[reducible] noncomputable def ec4604_2880_1_661 :
    Nat :=
  Nat.add ec4604_2880_1_491 ec4604_2880_1_439

@[reducible] noncomputable def ec4604_2880_1_664 :
    Nat :=
  Nat.add ec4604_2880_1_524 ec4604_2880_1_432

@[reducible] noncomputable def ec4604_2880_1_666 :
    Nat :=
  Nat.add ec4604_2880_1_500 ec4604_2880_1_455

@[reducible] noncomputable def ec4604_2880_1_669 :
    Nat :=
  Nat.add ec4604_2880_1_529 ec4604_2880_1_432

@[reducible] noncomputable def ec4604_2880_1_672 :
    Nat :=
  ec4604_2880_1_25 ec4604_2880_1_666

@[reducible] noncomputable def ec4604_2880_1_692 :
    Nat :=
  Nat.add ec4604_2880_1_565 ec4604_2880_1_411

@[reducible] noncomputable def ec4604_2880_1_693 :
    Nat :=
  Nat.add ec4604_2880_1_498 ec4604_2880_1_511

@[reducible] noncomputable def ec4604_2880_1_695 :
    Nat :=
  Nat.add ec4604_2880_1_509 ec4604_2880_1_511

@[reducible] noncomputable def ec4604_2880_1_698 :
    Nat :=
  ec4604_2880_1_8 ec4604_2880_1_693

@[reducible] noncomputable def ec4604_2880_1_702 :
    Nat :=
  Nat.add ec4604_2880_1_425 ec4604_2880_1_577

@[reducible] noncomputable def ec4604_2880_1_704 :
    Nat :=
  ec4604_2880_1_23 ec4604_2880_1_695

@[reducible] noncomputable def ec4604_2880_1_707 :
    Nat :=
  Nat.add ec4604_2880_1_592 ec4604_2880_1_432

@[reducible] noncomputable def ec4604_2880_1_715 :
    Nat :=
  ec4604_2880_1_27 ec4604_2880_1_702

@[reducible] noncomputable def ec4604_2880_1_716 :
    Nat :=
  Nat.add ec4604_2880_1_512 ec4604_2880_1_544

@[reducible] noncomputable def ec4604_2880_1_724 :
    Nat :=
  ec4604_2880_1_21 ec4604_2880_1_716

@[reducible] noncomputable def ec4604_2880_1_746 :
    Nat :=
  Nat.add ec4604_2880_1_615 ec4604_2880_1_552

@[reducible] noncomputable def ec4604_2880_1_751 :
    Nat :=
  Nat.add ec4604_2880_1_596 ec4604_2880_1_602

@[reducible] noncomputable def ec4604_2880_1_756 :
    Nat :=
  Nat.add ec4604_2880_1_570 ec4604_2880_1_609

@[reducible] noncomputable def ec4604_2880_1_758 :
    Nat :=
  ec4604_2880_1_25 ec4604_2880_1_746

@[reducible] noncomputable def ec4604_2880_1_760 :
    Nat :=
  ec4604_2880_1_27 ec4604_2880_1_756

@[reducible] noncomputable def ec4604_2880_1_763 :
    Nat :=
  ec4604_2880_1_3 ec4604_2880_1_751

@[reducible] noncomputable def ec4604_2880_1_770 :
    Nat :=
  Nat.add ec4604_2880_1_698 ec4604_2880_1_442

@[reducible] noncomputable def ec4604_2880_1_772 :
    Nat :=
  Nat.add ec4604_2880_1_547 ec4604_2880_1_664

@[reducible] noncomputable def ec4604_2880_1_774 :
    Nat :=
  ec4604_2880_1_25 ec4604_2880_1_772

@[reducible] noncomputable def ec4604_2880_1_776 :
    Nat :=
  Nat.add ec4604_2880_1_556 ec4604_2880_1_669

@[reducible] noncomputable def ec4604_2880_1_783 :
    Nat :=
  ec4604_2880_1_7 ec4604_2880_1_776

@[reducible] noncomputable def ec4604_2880_1_787 :
    Nat :=
  Nat.add ec4604_2880_1_612 ec4604_2880_1_661

@[reducible] noncomputable def ec4604_2880_1_789 :
    Nat :=
  ec4604_2880_1_27 ec4604_2880_1_787

@[reducible] noncomputable def ec4604_2880_1_790 :
    Nat :=
  Nat.add ec4604_2880_1_662 ec4604_2880_1_618

@[reducible] noncomputable def ec4604_2880_1_793 :
    Nat :=
  Nat.add ec4604_2880_1_603 ec4604_2880_1_692

@[reducible] noncomputable def ec4604_2880_1_795 :
    Nat :=
  Nat.add ec4604_2880_1_561 ec4604_2880_1_707

@[reducible] noncomputable def ec4604_2880_1_797 :
    Nat :=
  ec4604_2880_1_25 ec4604_2880_1_790

@[reducible] noncomputable def ec4604_2880_1_799 :
    Nat :=
  ec4604_2880_1_3 ec4604_2880_1_793

@[reducible] noncomputable def ec4604_2880_1_800 :
    Nat :=
  ec4604_2880_1_3 ec4604_2880_1_795

@[reducible] noncomputable def ec4604_2880_1_808 :
    Nat :=
  Nat.add ec4604_2880_1_644 ec4604_2880_1_672

@[reducible] noncomputable def ec4604_2880_1_825 :
    Nat :=
  Nat.add ec4604_2880_1_760 ec4604_2880_1_715

@[reducible] noncomputable def ec4604_2880_1_826 :
    Nat :=
  Nat.add ec4604_2880_1_789 ec4604_2880_1_651

@[reducible] noncomputable def ec4604_2880_1_835 :
    Nat :=
  Nat.add ec4604_2880_1_763 ec4604_2880_1_758

@[reducible] noncomputable def ec4604_2880_1_837 :
    Nat :=
  Nat.add ec4604_2880_1_704 ec4604_2880_1_800

@[reducible] noncomputable def ec4604_2880_1_841 :
    Nat :=
  Nat.add ec4604_2880_1_724 ec4604_2880_1_799

@[reducible] noncomputable def ec4604_2880_1_844 :
    Nat :=
  Nat.add ec4604_2880_1_774 ec4604_2880_1_783

@[reducible] noncomputable def ec4604_2880_1_854 :
    Nat :=
  Nat.add ec4604_2880_1_797 ec4604_2880_1_825

@[reducible] noncomputable def ec4604_2880_1_855 :
    Nat :=
  Nat.add ec4604_2880_1_770 ec4604_2880_1_841

@[reducible] noncomputable def ec4604_2880_1_858 :
    Nat :=
  Nat.add ec4604_2880_1_826 ec4604_2880_1_808

@[reducible] noncomputable def ec4604_2880_1_869 :
    Nat :=
  Nat.add ec4604_2880_1_837 ec4604_2880_1_844

@[reducible] noncomputable def ec4604_2880_1_873 :
    Nat :=
  Nat.add ec4604_2880_1_835 ec4604_2880_1_854

@[reducible] noncomputable def ec4604_2880_1_880 :
    Nat :=
  Nat.add ec4604_2880_1_855 ec4604_2880_1_858

@[reducible] noncomputable def ec4604_2880_1_884 :
    Nat :=
  Nat.add ec4604_2880_1_869 ec4604_2880_1_873

theorem ec4604_2880_1_903 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec4604_2880_1_372 P) (ec4604_2880_1_282 P) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4604_2880_1_282 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4604_2880_1_372 P) (ec4604_2880_1_282 P) (ec4604_2880_1_899 P)

theorem ec4604_2880_1_905 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4604_2880_1_282 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec4604_2880_1_903 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec4604_2880_1_282 P) (ec4604_2880_1_372 P) (ec4604_2880_1_165 P))

theorem ec4604_2880_1_1122 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_1027 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec4604_2880_1_74) (Nat.mul (nat_lit 1048576) ec4604_2880_1_411) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1032 P i ec4604_2880_1_74 ec4604_2880_1_411 (nat_lit 1048576) (ec4604_2880_1_1116 P i)

theorem ec4604_2880_1_1134 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1027 P i) (Nat.add ec4604_2880_1_774 ec4604_2880_1_783) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i) ↦ ec4604_2880_1_1037 P i ec4604_2880_1_774 ec4604_2880_1_783 Bool.true Bool.true (ec4604_2880_1_1042 P i ec4604_2880_1_772 Bool.true (nat_lit 524287) (ec4604_2880_1_1045 P i (ec4604_2880_1_955 i) (ec4604_2880_1_940 i) ec4604_2880_1_547 ec4604_2880_1_664 (ec4604_2880_1_1040 P i (ec4604_2880_1_945 i) ec4604_2880_1_539 (nat_lit 65536) (ec4604_2880_1_1026 P i ec4604_2880_1_281 (ec4604_2880_1_945 i) (ec4604_2880_1_960 P i) (ec4604_2880_1_1091 P i))) (ec4604_2880_1_1047 P i (ec4604_2880_1_934 i) ec4604_2880_1_116 ec4604_2880_1_524 ec4604_2880_1_432 (ec4604_2880_1_1025 P i ec4604_2880_1_261 (ec4604_2880_1_934 i) (ec4604_2880_1_779 P) (ec4604_2880_1_1093 P i)) (ec4604_2880_1_1122 P i)) (ec4604_2880_1_1006 P i genericMarker))) (ec4604_2880_1_1042 P i ec4604_2880_1_776 Bool.true (nat_lit 34359738367) (ec4604_2880_1_1045 P i (ec4604_2880_1_962 i) (ec4604_2880_1_951 i) ec4604_2880_1_556 ec4604_2880_1_669 (ec4604_2880_1_1040 P i (ec4604_2880_1_953 i) ec4604_2880_1_543 (nat_lit 65536) (ec4604_2880_1_1026 P i ec4604_2880_1_286 (ec4604_2880_1_953 i) (ec4604_2880_1_974 P i) (ec4604_2880_1_1088 P i))) (ec4604_2880_1_1047 P i (ec4604_2880_1_945 i) ec4604_2880_1_116 ec4604_2880_1_529 ec4604_2880_1_432 (ec4604_2880_1_1025 P i ec4604_2880_1_281 (ec4604_2880_1_945 i) (ec4604_2880_1_960 P i) (ec4604_2880_1_1091 P i)) (ec4604_2880_1_1122 P i)) (ec4604_2880_1_1014 P i genericMarker)))

theorem ec4604_2880_1_1138 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1027 P i) (Nat.add ec4604_2880_1_835 ec4604_2880_1_854) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i) ↦ ec4604_2880_1_1037 P i ec4604_2880_1_835 ec4604_2880_1_854 Bool.false Bool.true (ec4604_2880_1_1037 P i ec4604_2880_1_763 ec4604_2880_1_758 Bool.false Bool.false (ec4604_2880_1_1042 P i ec4604_2880_1_751 Bool.false (nat_lit 7) (ec4604_2880_1_1043 P i (ec4604_2880_1_941 P i) (ec4604_2880_1_933 P i) ec4604_2880_1_596 ec4604_2880_1_602 (ec4604_2880_1_1026 P i ec4604_2880_1_353 (ec4604_2880_1_941 P i) (ec4604_2880_1_1002 P i) (ec4604_2880_1_1077 P i)) (ec4604_2880_1_1025 P i ec4604_2880_1_364 (ec4604_2880_1_933 P i) (ec4604_2880_1_1008 P i) (ec4604_2880_1_1074 P i)) (ec4604_2880_1_983 P i))) (ec4604_2880_1_1042 P i ec4604_2880_1_746 Bool.false (nat_lit 524287) (ec4604_2880_1_1036 P i (ec4604_2880_1_942 P i) (ec4604_2880_1_956 P i) ec4604_2880_1_615 ec4604_2880_1_552 (ec4604_2880_1_1026 P i ec4604_2880_1_387 (ec4604_2880_1_942 P i) (ec4604_2880_1_1015 P i) (ec4604_2880_1_1030 P i)) (ec4604_2880_1_1025 P i ec4604_2880_1_306 (ec4604_2880_1_956 P i) (ec4604_2880_1_986 P i) (ec4604_2880_1_1086 P i)) (ec4604_2880_1_990 P i)))) (ec4604_2880_1_1037 P i ec4604_2880_1_797 ec4604_2880_1_825 Bool.false Bool.true (ec4604_2880_1_1042 P i ec4604_2880_1_790 Bool.false (nat_lit 524287) (ec4604_2880_1_1036 P i (ec4604_2880_1_947 P i) (ec4604_2880_1_942 P i) ec4604_2880_1_662 ec4604_2880_1_618 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec4604_2880_1_1027 P i) (ec4604_2880_1_321 P) (ec4604_2880_1_934 i) ec4604_2880_1_419 ec4604_2880_1_522 (ec4604_2880_1_1026 P i ec4604_2880_1_19 (ec4604_2880_1_321 P) ec4604_2880_1_190 (ec4604_2880_1_1112 P i)) (ec4604_2880_1_1026 P i ec4604_2880_1_261 (ec4604_2880_1_934 i) (ec4604_2880_1_779 P) (ec4604_2880_1_1093 P i))) (ec4604_2880_1_1025 P i ec4604_2880_1_387 (ec4604_2880_1_942 P i) (ec4604_2880_1_1015 P i) (ec4604_2880_1_1030 P i)) (ec4604_2880_1_1004 P i genericMarker))) (ec4604_2880_1_1037 P i ec4604_2880_1_760 ec4604_2880_1_715 Bool.false Bool.true (ec4604_2880_1_1042 P i ec4604_2880_1_756 Bool.false (nat_lit 2361183241434817363967) (ec4604_2880_1_1043 P i (ec4604_2880_1_372 P) (ec4604_2880_1_297 P) ec4604_2880_1_570 ec4604_2880_1_609 (ec4604_2880_1_1026 P i ec4604_2880_1_338 (ec4604_2880_1_372 P) (ec4604_2880_1_999 P i) (ec4604_2880_1_1080 P i)) (ec4604_2880_1_1025 P i ec4604_2880_1_373 (ec4604_2880_1_297 P) (ec4604_2880_1_1011 P i) (ec4604_2880_1_1071 P i)) (ec4604_2880_1_897 P))) (ec4604_2880_1_1042 P i ec4604_2880_1_702 Bool.true (nat_lit 2361183241434817363967) (ec4604_2880_1_1045 P i ec4604_2880_1_103 (ec4604_2880_1_372 P) ec4604_2880_1_425 ec4604_2880_1_577 (ec4604_2880_1_1040 P i ec4604_2880_1_74 ec4604_2880_1_415 (nat_lit 18446744073709551616) (ec4604_2880_1_1117 P i)) (ec4604_2880_1_1025 P i ec4604_2880_1_338 (ec4604_2880_1_372 P) (ec4604_2880_1_999 P i) (ec4604_2880_1_1080 P i)) (ec4604_2880_1_931 P)))))

theorem ec4604_2880_1_1140 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1027 P i) (Nat.add ec4604_2880_1_770 ec4604_2880_1_841) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i) ↦ ec4604_2880_1_1037 P i ec4604_2880_1_770 ec4604_2880_1_841 Bool.true Bool.true (ec4604_2880_1_1037 P i ec4604_2880_1_698 ec4604_2880_1_442 Bool.false Bool.true (ec4604_2880_1_1042 P i ec4604_2880_1_693 Bool.false (nat_lit 4) (ec4604_2880_1_1039 P i (ec4604_2880_1_37 P) (ec4604_2880_1_313 P) ec4604_2880_1_498 ec4604_2880_1_511 (ec4604_2880_1_1040 P i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec4604_2880_1_473 (nat_lit 1048576) (ec4604_2880_1_1026 P i ec4604_2880_1_142 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec4604_2880_1_646 P) (ec4604_2880_1_1103 P i))) (ec4604_2880_1_1098 P i) (ec4604_2880_1_750 P))) (ec4604_2880_1_1042 P i ec4604_2880_1_423 Bool.true (nat_lit 43556142965880026611607527793020388769783) (ec4604_2880_1_1045 P i OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4604_2880_1_74 (nat_lit 0) ec4604_2880_1_411 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec4604_2880_1_1027 P i)) (ec4604_2880_1_1116 P i) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec4604_2880_1_1037 P i ec4604_2880_1_724 ec4604_2880_1_799 Bool.true Bool.true (ec4604_2880_1_1042 P i ec4604_2880_1_716 Bool.true (nat_lit 2251799813685247) (ec4604_2880_1_1045 P i (ec4604_2880_1_313 P) (ec4604_2880_1_953 i) ec4604_2880_1_512 ec4604_2880_1_544 (ec4604_2880_1_1026 P i ec4604_2880_1_236 (ec4604_2880_1_313 P) (ec4604_2880_1_728 P) (ec4604_2880_1_1095 P i)) (ec4604_2880_1_1025 P i ec4604_2880_1_286 (ec4604_2880_1_953 i) (ec4604_2880_1_974 P i) (ec4604_2880_1_1088 P i)) (ec4604_2880_1_1005 P i genericMarker))) (ec4604_2880_1_1042 P i ec4604_2880_1_793 Bool.true (nat_lit 7) (ec4604_2880_1_1045 P i (ec4604_2880_1_933 P i) (ec4604_2880_1_948 P i) ec4604_2880_1_603 ec4604_2880_1_692 (ec4604_2880_1_1026 P i ec4604_2880_1_364 (ec4604_2880_1_933 P i) (ec4604_2880_1_1008 P i) (ec4604_2880_1_1074 P i)) (ec4604_2880_1_1047 P i (ec4604_2880_1_944 P i) ec4604_2880_1_74 ec4604_2880_1_565 ec4604_2880_1_411 (ec4604_2880_1_1025 P i ec4604_2880_1_318 (ec4604_2880_1_944 P i) (ec4604_2880_1_995 P i) (ec4604_2880_1_1083 P i)) (ec4604_2880_1_1116 P i)) (ec4604_2880_1_938 P i))))

theorem ec4604_2880_1_1142 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1027 P i) ec4604_2880_1_858 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1027 P i) (Nat.add ec4604_2880_1_855 ec4604_2880_1_858) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i) ↦ ec4604_2880_1_1037 P i ec4604_2880_1_855 ec4604_2880_1_858 Bool.true Bool.false (ec4604_2880_1_1140 P i genericMarker)

theorem ec4604_2880_1_1147 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1027 P i) (Nat.add ec4604_2880_1_826 ec4604_2880_1_808) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1037 P i ec4604_2880_1_826 ec4604_2880_1_808 Bool.false Bool.false (ec4604_2880_1_1037 P i ec4604_2880_1_789 ec4604_2880_1_651 Bool.false Bool.false (ec4604_2880_1_1042 P i ec4604_2880_1_787 Bool.false (nat_lit 2361183241434817363967) (ec4604_2880_1_1043 P i (ec4604_2880_1_297 P) (ec4604_2880_1_268 P) ec4604_2880_1_612 ec4604_2880_1_661 (ec4604_2880_1_1026 P i ec4604_2880_1_373 (ec4604_2880_1_297 P) (ec4604_2880_1_1011 P i) (ec4604_2880_1_1071 P i)) (ec4604_2880_1_1047 P i (ec4604_2880_1_77 P) ec4604_2880_1_134 ec4604_2880_1_491 ec4604_2880_1_439 (ec4604_2880_1_1025 P i ec4604_2880_1_194 (ec4604_2880_1_77 P) (ec4604_2880_1_684 P) (ec4604_2880_1_1101 P i)) (ec4604_2880_1_1026 P i ec4604_2880_1_57 ec4604_2880_1_113 (ec4604_2880_1_424 P) (ec4604_2880_1_1108 P i))) (ec4604_2880_1_267 P))) (ec4604_2880_1_1042 P i ec4604_2880_1_645 Bool.false (nat_lit 524287) (ec4604_2880_1_1036 P i (ec4604_2880_1_295 P) (ec4604_2880_1_321 P) ec4604_2880_1_451 ec4604_2880_1_434 (ec4604_2880_1_1026 P i ec4604_2880_1_94 (ec4604_2880_1_295 P) (ec4604_2880_1_541 P) (ec4604_2880_1_1106 P i)) (ec4604_2880_1_1025 P i ec4604_2880_1_19 (ec4604_2880_1_321 P) ec4604_2880_1_190 (ec4604_2880_1_1112 P i)) (ec4604_2880_1_310 P)))) (ec4604_2880_1_1037 P i ec4604_2880_1_644 ec4604_2880_1_672 Bool.false Bool.false (ec4604_2880_1_1042 P i ec4604_2880_1_638 Bool.false (nat_lit 2361183241434817363967) (ec4604_2880_1_1036 P i ec4604_2880_1_74 ec4604_2880_1_113 ec4604_2880_1_415 ec4604_2880_1_437 (ec4604_2880_1_1117 P i) (ec4604_2880_1_1025 P i ec4604_2880_1_57 ec4604_2880_1_113 (ec4604_2880_1_424 P) (ec4604_2880_1_1108 P i)) ec4604_2880_1_334)) (ec4604_2880_1_1042 P i ec4604_2880_1_666 Bool.false (nat_lit 524287) (ec4604_2880_1_1036 P i (ec4604_2880_1_48 P) (ec4604_2880_1_295 P) ec4604_2880_1_500 ec4604_2880_1_455 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec4604_2880_1_1027 P i) (ec4604_2880_1_40 P) ec4604_2880_1_500 (ec4604_2880_1_1032 P i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec4604_2880_1_479 (nat_lit 10) (ec4604_2880_1_1025 P i ec4604_2880_1_142 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec4604_2880_1_646 P) (ec4604_2880_1_1103 P i)))) (ec4604_2880_1_1025 P i ec4604_2880_1_94 (ec4604_2880_1_295 P) (ec4604_2880_1_541 P) (ec4604_2880_1_1106 P i)) (ec4604_2880_1_554 P))))

theorem ec4604_2880_1_1150 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1027 P i) (Nat.add ec4604_2880_1_837 ec4604_2880_1_844) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i) ↦ ec4604_2880_1_1037 P i ec4604_2880_1_837 ec4604_2880_1_844 Bool.true Bool.true (ec4604_2880_1_1037 P i ec4604_2880_1_704 ec4604_2880_1_800 Bool.false Bool.true (ec4604_2880_1_1042 P i ec4604_2880_1_695 Bool.false (nat_lit 2251799813685242) (ec4604_2880_1_1039 P i (ec4604_2880_1_121 P) (ec4604_2880_1_313 P) ec4604_2880_1_509 ec4604_2880_1_511 (ec4604_2880_1_1040 P i (ec4604_2880_1_77 P) ec4604_2880_1_504 (nat_lit 1048576) (ec4604_2880_1_1026 P i ec4604_2880_1_194 (ec4604_2880_1_77 P) (ec4604_2880_1_684 P) (ec4604_2880_1_1101 P i))) (ec4604_2880_1_1098 P i) (ec4604_2880_1_765 P))) (ec4604_2880_1_1042 P i ec4604_2880_1_795 Bool.true (nat_lit 7) (ec4604_2880_1_1045 P i (ec4604_2880_1_964 P i) (ec4604_2880_1_957 P i) ec4604_2880_1_561 ec4604_2880_1_707 (ec4604_2880_1_1040 P i (ec4604_2880_1_956 P i) ec4604_2880_1_551 (nat_lit 65536) (ec4604_2880_1_1026 P i ec4604_2880_1_306 (ec4604_2880_1_956 P i) (ec4604_2880_1_986 P i) (ec4604_2880_1_1086 P i))) (ec4604_2880_1_1047 P i (ec4604_2880_1_941 P i) ec4604_2880_1_116 ec4604_2880_1_592 ec4604_2880_1_432 (ec4604_2880_1_1025 P i ec4604_2880_1_353 (ec4604_2880_1_941 P i) (ec4604_2880_1_1002 P i) (ec4604_2880_1_1077 P i)) (ec4604_2880_1_1122 P i)) (ec4604_2880_1_971 P i)))) (ec4604_2880_1_1134 P i genericMarker)

theorem ec4604_2880_1_1152 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1027 P i) ec4604_2880_1_873 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1027 P i) (Nat.add ec4604_2880_1_869 ec4604_2880_1_873) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i) ↦ ec4604_2880_1_1037 P i ec4604_2880_1_869 ec4604_2880_1_873 Bool.true Bool.true (ec4604_2880_1_1150 P i genericMarker)

theorem ec4604_2880_1_1159 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1027 P i) (Nat.add ec4604_2880_1_855 ec4604_2880_1_858) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i) ↦ ec4604_2880_1_1142 P i genericMarker (ec4604_2880_1_1147 P i)

theorem ec4604_2880_1_1160 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1027 P i) ec4604_2880_1_884 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1027 P i) (Nat.add ec4604_2880_1_880 ec4604_2880_1_884) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i) ↦ ec4604_2880_1_1037 P i ec4604_2880_1_880 ec4604_2880_1_884 Bool.true Bool.true (ec4604_2880_1_1159 P i genericMarker)

theorem ec4604_2880_1_1162 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1027 P i) (Nat.add ec4604_2880_1_869 ec4604_2880_1_873) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i) ↦ ec4604_2880_1_1152 P i genericMarker (ec4604_2880_1_1138 P i genericMarker)

theorem ec4604_2880_1_1166 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1027 P i) (Nat.add ec4604_2880_1_880 ec4604_2880_1_884) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i) ↦ ec4604_2880_1_1160 P i genericMarker (ec4604_2880_1_1162 P i genericMarker)

theorem ec4604_2880_1_1168 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4604_2880_1_944 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 174224571863520106484209205166961745461344) ec4604_2880_1_393 (ec4604_2880_1_1021 P i) (Nat.add ec4604_2880_1_880 ec4604_2880_1_884) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4604_2880_1_944 P i) (nat_lit 0) (ec4604_2880_1_404 ec4604_2880_1_318) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec4604_2880_1_1027 P i)) (ec4604_2880_1_1026 P i ec4604_2880_1_318 (ec4604_2880_1_944 P i) (ec4604_2880_1_995 P i) (ec4604_2880_1_1083 P i)) (nat_lit 7) (@Eq.refl.{1} Bool Bool.true) (ec4604_2880_1_1166 P i genericMarker)

theorem ec4604_2880_1_1169 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2880_1_282 P) (ec4604_2880_1_944 P i)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i) ↦ (ec4604_2880_1_963 P i).1 (ec4604_2880_1_905 P) (ec4604_2880_1_1168 P i genericMarker)

theorem ec4604_2880_1_1170 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4604_2880_1_380 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2880_1_952 P i) (ec4604_2880_1_380 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i) ↦ (ec4604_2880_1_966 P i).1 (ec4604_2880_1_1169 P i genericMarker)

theorem ec4604_2880_1_1171 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2880_1_952 P i) (ec4604_2880_1_380 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i) ↦ ec4604_2880_1_1170 P i genericMarker (ec4604_2880_1_383 P)

theorem ec4604_2880_1_1172 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2880_1_282 P) (ec4604_2880_1_944 P i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2880_1_282 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2880_1_944 P i))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i) ↦ (ec4604_2880_1_967 P i).2.2.2.2.2.2.1 (ec4604_2880_1_1169 P i genericMarker)

theorem ec4604_2880_1_1173 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2880_1_952 P i) (ec4604_2880_1_380 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2880_1_952 P i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2880_1_380 P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i) ↦ (ec4604_2880_1_970 P i).2.2.2.2.2.2.1 (ec4604_2880_1_1171 P i genericMarker)

theorem ec4604_2880_1_1174 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i → @LT.lt.{0} Real Real.instLT (ec4604_2880_1_933 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec4604_2880_1_944 P i)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 174224571863520106484209205166961745461408) ec4604_2880_1_396 (ec4604_2880_1_1020 P i) (Nat.add ec4604_2880_1_879 ec4604_2880_1_885) (ec4604_2880_1_933 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec4604_2880_1_944 P i)) ec4604_2880_1_598 (Nat.mul (nat_lit 2) ec4604_2880_1_566) (ec4604_2880_1_1078 P i) (ec4604_2880_1_1049 P i (ec4604_2880_1_944 P i) ec4604_2880_1_566 (nat_lit 2) (ec4604_2880_1_1029 P i ec4604_2880_1_326 (ec4604_2880_1_944 P i) (ec4604_2880_1_994 P i) (ec4604_2880_1_1082 P i))) (nat_lit 7) (@Eq.refl.{1} Bool Bool.true) (ec4604_2880_1_1167 P i genericMarker)

theorem ec4604_2880_1_1175 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec4604_2880_1_933 P i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) (ec4604_2880_1_944 P i)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt Bool.false Bool.false Bool.false (nat_lit 0) (nat_lit 1) (ec4604_2880_1_933 P i) (ec4604_2880_1_944 P i) (ec4604_2880_1_996 P i genericMarker) (ec4604_2880_1_1174 P i genericMarker)

theorem ec4604_2880_1_1176 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1054 P i) (Nat.add ec4604_2880_1_780 ec4604_2880_1_616) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i) ↦ ec4604_2880_1_1061 P i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4604_2880_1_294 P) (ec4604_2880_1_950 P i)) (ec4604_2880_1_961 P i) ec4604_2880_1_780 ec4604_2880_1_616 (ec4604_2880_1_1067 P i (ec4604_2880_1_294 P) (ec4604_2880_1_950 P i) ec4604_2880_1_626 ec4604_2880_1_629 (ec4604_2880_1_1055 P i ec4604_2880_1_384 (ec4604_2880_1_294 P) (ec4604_2880_1_1016 P i) (ec4604_2880_1_1079 P i)) (ec4604_2880_1_1055 P i ec4604_2880_1_395 (ec4604_2880_1_950 P i) (ec4604_2880_1_1019 P i) (ec4604_2880_1_1075 P i))) (ec4604_2880_1_1057 P i ec4604_2880_1_352 (ec4604_2880_1_961 P i) (ec4604_2880_1_1001 P i) (ec4604_2880_1_1092 P i)) (ec4604_2880_1_1172 P i genericMarker)

theorem ec4604_2880_1_1177 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1054 P i) (Nat.mul (Nat.succ (nat_lit 25599)) ec4604_2880_1_821) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i) ↦ ec4604_2880_1_1066 P i ec4604_2880_1_821 Bool.false (nat_lit 25599) (ec4604_2880_1_1176 P i genericMarker)

theorem ec4604_2880_1_1178 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1054 P i) ec4604_2880_1_818 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1054 P i) (Nat.add ec4604_2880_1_822 ec4604_2880_1_818) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i) ↦ ec4604_2880_1_1064 P i ec4604_2880_1_822 ec4604_2880_1_818 Bool.false Bool.false (ec4604_2880_1_1177 P i genericMarker)

theorem ec4604_2880_1_1179 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1054 P i) (Nat.add ec4604_2880_1_769 ec4604_2880_1_613) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i) ↦ ec4604_2880_1_1061 P i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4604_2880_1_961 P i) (ec4604_2880_1_391 P)) (ec4604_2880_1_968 P i) ec4604_2880_1_769 ec4604_2880_1_613 (ec4604_2880_1_1067 P i (ec4604_2880_1_961 P i) (ec4604_2880_1_391 P) ec4604_2880_1_617 ec4604_2880_1_622 (ec4604_2880_1_1055 P i ec4604_2880_1_352 (ec4604_2880_1_961 P i) (ec4604_2880_1_1001 P i) (ec4604_2880_1_1092 P i)) (ec4604_2880_1_1055 P i ec4604_2880_1_378 (ec4604_2880_1_391 P) (ec4604_2880_1_1012 P i) (ec4604_2880_1_1084 P i))) (ec4604_2880_1_1057 P i ec4604_2880_1_340 (ec4604_2880_1_968 P i) (ec4604_2880_1_992 P i) (ec4604_2880_1_1097 P i)) (ec4604_2880_1_1173 P i genericMarker)

theorem ec4604_2880_1_1180 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1054 P i) (Nat.mul (Nat.succ (nat_lit 25599)) ec4604_2880_1_816) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i) ↦ ec4604_2880_1_1066 P i ec4604_2880_1_816 Bool.false (nat_lit 25599) (ec4604_2880_1_1179 P i genericMarker)

theorem ec4604_2880_1_1181 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1054 P i) (Nat.add ec4604_2880_1_641 ec4604_2880_1_755) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i) ↦ ec4604_2880_1_1062 P i (ec4604_2880_1_942 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4604_2880_1_950 P i) ec4604_2880_1_315) ec4604_2880_1_641 ec4604_2880_1_755 (ec4604_2880_1_1055 P i ec4604_2880_1_429 (ec4604_2880_1_942 P i) (ec4604_2880_1_1051 P i) (ec4604_2880_1_1056 P i)) (ec4604_2880_1_1059 P i (ec4604_2880_1_950 P i) ec4604_2880_1_315 ec4604_2880_1_628 ec4604_2880_1_525 (ec4604_2880_1_1057 P i ec4604_2880_1_395 (ec4604_2880_1_950 P i) (ec4604_2880_1_1019 P i) (ec4604_2880_1_1075 P i)) (ec4604_2880_1_1130 P i)) (ec4604_2880_1_1175 P i genericMarker)

theorem ec4604_2880_1_1182 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1054 P i) (Nat.mul (Nat.succ (nat_lit 25599)) ec4604_2880_1_817) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i) ↦ ec4604_2880_1_1066 P i ec4604_2880_1_817 Bool.true (nat_lit 25599) (ec4604_2880_1_1181 P i genericMarker)

theorem ec4604_2880_1_1183 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1054 P i) ec4604_2880_1_861 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1054 P i) (Nat.add ec4604_2880_1_819 ec4604_2880_1_861) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i) ↦ ec4604_2880_1_1064 P i ec4604_2880_1_819 ec4604_2880_1_861 Bool.true Bool.false (ec4604_2880_1_1182 P i genericMarker)

theorem ec4604_2880_1_1184 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1054 P i) (Nat.add ec4604_2880_1_822 ec4604_2880_1_818) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i) ↦ ec4604_2880_1_1178 P i genericMarker (ec4604_2880_1_1180 P i genericMarker)

theorem ec4604_2880_1_1185 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1054 P i) (Nat.add ec4604_2880_1_819 ec4604_2880_1_861) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i) ↦ ec4604_2880_1_1183 P i genericMarker (ec4604_2880_1_1184 P i genericMarker)

theorem ec4604_2880_1_1186 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 164999600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 164999600) ec4604_2880_1_438 (ec4604_2880_1_1052 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 164999600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 164999600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 164999600) ec4604_2880_1_438 (ec4604_2880_1_1052 P i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2880_1_438 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1057 P i

theorem ec4604_2880_1_1187 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_1054 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_2880_1_1054 P i) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1054 P i) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1058 P i

theorem ec4604_2880_1_1189 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1054 P i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1054 P i) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1066 P i

theorem ec4604_2880_1_1190 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 164999600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 164999600) ec4604_2880_1_438 (ec4604_2880_1_1052 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 164999600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 164999600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 164999600) ec4604_2880_1_438 (ec4604_2880_1_1052 P i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2880_1_438 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1055 P i

theorem ec4604_2880_1_1191 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1054 P i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1054 P i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_2880_1_1054 P i) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) ↦ ec4604_2880_1_1064 P i

theorem ec4604_2880_1_1193 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i → Not (@LE.le.{0} Real Real.instLE (ec4604_2880_1_932 i) (ec4604_2880_1_965 P i)) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i) (h : Not (@LE.le.{0} Real Real.instLE (ec4604_2880_1_932 i) (ec4604_2880_1_965 P i))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 164999600) ec4604_2880_1_438 (ec4604_2880_1_1052 P i) (Nat.add ec4604_2880_1_883 ec4604_2880_1_887) (ec4604_2880_1_1165 P i (ec4604_2880_1_1157 P i genericMarker (ec4604_2880_1_1191 P i ec4604_2880_1_846 ec4604_2880_1_872 Bool.false Bool.true (ec4604_2880_1_1191 P i ec4604_2880_1_809 ec4604_2880_1_757 Bool.false Bool.false (ec4604_2880_1_1189 P i ec4604_2880_1_806 Bool.false (nat_lit 25599) (ec4604_2880_1_1187 P i (ec4604_2880_1_112 P) (ec4604_2880_1_505 P) ec4604_2880_1_555 ec4604_2880_1_731 (ec4604_2880_1_1190 P i ec4604_2880_1_257 (ec4604_2880_1_112 P) (ec4604_2880_1_958 P i) (ec4604_2880_1_1120 P i)) (ec4604_2880_1_1059 P i (ec4604_2880_1_322 P) ec4604_2880_1_315 ec4604_2880_1_601 ec4604_2880_1_525 (ec4604_2880_1_1186 P i ec4604_2880_1_325 (ec4604_2880_1_322 P) (ec4604_2880_1_989 P i) (ec4604_2880_1_1102 P i)) (ec4604_2880_1_1130 P i)) (ec4604_2880_1_914 P))) (ec4604_2880_1_1189 P i ec4604_2880_1_744 Bool.false (nat_lit 25599) (ec4604_2880_1_1187 P i (ec4604_2880_1_1188 P i) (ec4604_2880_1_935 i) ec4604_2880_1_605 ec4604_2880_1_564 (ec4604_2880_1_1190 P i ec4604_2880_1_340 (ec4604_2880_1_1188 P i) (ec4604_2880_1_992 P i) (ec4604_2880_1_1097 P i)) (ec4604_2880_1_1186 P i ec4604_2880_1_276 (ec4604_2880_1_935 i) (ec4604_2880_1_969 P i) (ec4604_2880_1_1115 P i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_le Bool.false (ec4604_2880_1_1192 P i) (ec4604_2880_1_932 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken (ec4604_2880_1_1192 P i) (ec4604_2880_1_932 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec4604_2880_1_932 i) (ec4604_2880_1_1192 P i) h)) ((ec4604_2880_1_970 P i).1 ((ec4604_2880_1_967 P i).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec4604_2880_1_260 P)).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec4604_2880_1_937 P i)).1) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4604_2880_1_380 P) (ec4604_2880_1_383 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4604_2880_1_935 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec4604_2880_1_100 (ec4604_2880_1_972 i) (Nat.add ec4604_2880_1_247 ec4604_2880_1_499) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4604_2880_1_935 i) (nat_lit 0) (ec4604_2880_1_105 ec4604_2880_1_54) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec4604_2880_1_979 i)) (ec4604_2880_1_978 i ec4604_2880_1_54 (ec4604_2880_1_935 i) (ec4604_2880_1_954 i) (ec4604_2880_1_977 i)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec4604_2880_1_981 i ec4604_2880_1_247 ec4604_2880_1_499 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec4604_2880_1_979 i) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4604_2880_1_934 i) (nat_lit 0) ec4604_2880_1_179 (ec4604_2880_1_980 i) (ec4604_2880_1_976 i ec4604_2880_1_30 (ec4604_2880_1_934 i) ec4604_2880_1_166 (ec4604_2880_1_1000 i)) (ec4604_2880_1_997 P i genericMarker)) (ec4604_2880_1_981 i ec4604_2880_1_201 ec4604_2880_1_399 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec4604_2880_1_979 i) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4604_2880_1_39 (nat_lit 0) ec4604_2880_1_150 (ec4604_2880_1_980 i) (ec4604_2880_1_976 i (nat_lit 1) ec4604_2880_1_39 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec4604_2880_1_1018 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4604_2880_1_39 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 3400) ec4604_2880_1_64 ec4604_2880_1_394 (Nat.add ec4604_2880_1_250 ec4604_2880_1_303) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4604_2880_1_39 (nat_lit 0) (ec4604_2880_1_75 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec4604_2880_1_444) (ec4604_2880_1_445 (nat_lit 1) ec4604_2880_1_39 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3400)) ec4604_2880_1_730) (nat_lit 255) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec4604_2880_1_444 ec4604_2880_1_250 ec4604_2880_1_303 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec4604_2880_1_444 ec4604_2880_1_178 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec4604_2880_1_444 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4604_2880_1_302 (nat_lit 0) ec4604_2880_1_138 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec4604_2880_1_444) (ec4604_2880_1_448 ec4604_2880_1_11 ec4604_2880_1_302 ec4604_2880_1_159 ec4604_2880_1_449) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 676) ec4604_2880_1_50 ec4604_2880_1_409 (Nat.add ec4604_2880_1_221 ec4604_2880_1_308) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4604_2880_1_302 (nat_lit 0) (ec4604_2880_1_70 ec4604_2880_1_4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec4604_2880_1_466) (ec4604_2880_1_459 ec4604_2880_1_4 ec4604_2880_1_302 ec4604_2880_1_189 ec4604_2880_1_458) (nat_lit 99) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec4604_2880_1_466 ec4604_2880_1_221 ec4604_2880_1_308 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec4604_2880_1_466 ec4604_2880_1_155 Bool.false (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec4604_2880_1_466 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4604_2880_1_74 (nat_lit 0) ec4604_2880_1_87 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec4604_2880_1_466) (ec4604_2880_1_463 (nat_lit 1) ec4604_2880_1_74 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec4604_2880_1_739) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4604_2880_1_74 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec4604_2880_1_466 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec4604_2880_1_74) ec4604_2880_1_316 ec4604_2880_1_164 ec4604_2880_1_206 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec4604_2880_1_466 ec4604_2880_1_74 ec4604_2880_1_80 (nat_lit 69) (ec4604_2880_1_459 (nat_lit 1) ec4604_2880_1_74 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec4604_2880_1_739)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec4604_2880_1_466 ec4604_2880_1_302 ec4604_2880_1_162 (nat_lit 100) (ec4604_2880_1_463 ec4604_2880_1_4 ec4604_2880_1_302 ec4604_2880_1_189 ec4604_2880_1_458)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec4604_2880_1_444 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec4604_2880_1_302) ec4604_2880_1_66 ec4604_2880_1_214 ec4604_2880_1_135 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec4604_2880_1_444 ec4604_2880_1_302 ec4604_2880_1_130 (nat_lit 594) (ec4604_2880_1_445 ec4604_2880_1_11 ec4604_2880_1_302 ec4604_2880_1_159 ec4604_2880_1_449)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec4604_2880_1_444 ec4604_2880_1_39 ec4604_2880_1_96 (nat_lit 256) (ec4604_2880_1_448 (nat_lit 1) ec4604_2880_1_39 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3400)) ec4604_2880_1_730)) ec4604_2880_1_219.1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec4604_2880_1_979 i) (ec4604_2880_1_939 i) (ec4604_2880_1_935 i) ec4604_2880_1_301 ec4604_2880_1_228 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec4604_2880_1_979 i) (ec4604_2880_1_934 i) ec4604_2880_1_39 ec4604_2880_1_193 ec4604_2880_1_156 (ec4604_2880_1_978 i ec4604_2880_1_30 (ec4604_2880_1_934 i) ec4604_2880_1_166 (ec4604_2880_1_1000 i)) (ec4604_2880_1_978 i (nat_lit 1) ec4604_2880_1_39 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec4604_2880_1_1018 i))) (ec4604_2880_1_976 i ec4604_2880_1_54 (ec4604_2880_1_935 i) (ec4604_2880_1_954 i) (ec4604_2880_1_977 i)) (ec4604_2880_1_1007 P i genericMarker)))))))))) (ec4604_2880_1_1185 P i genericMarker)))) (@Eq.refl.{1} Bool Bool.true)

theorem ec4604_2880_1_1194 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i → @LE.le.{0} Real Real.instLE (ec4604_2880_1_932 i) (ec4604_2880_1_965 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_2880_1_24 (ec4604_2880_1_823 P) i) ↦ @Classical.byContradiction (@LE.le.{0} Real Real.instLE (ec4604_2880_1_932 i) (ec4604_2880_1_965 P i)) (ec4604_2880_1_1193 P i genericMarker)

theorem ec4604_2880_1_1195 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Filter.Eventually.{0} Nat (fun (T : Nat) ↦ @LE.le.{0} Real Real.instLE (ec4604_2880_1_348 (ec4604_2880_1_26 T)) (ec4604_2880_1_92 (ec4604_2880_1_344 P (ec4604_2880_1_26 (ec4604_2880_1_169 (ec4604_2880_1_354 P (ec4604_2880_1_26 T))))) (ec4604_2880_1_380 P))) ec4604_2880_1_24 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.enter.{0} Nat ec4604_2880_1_24 (fun (T : Nat) ↦ @LE.le.{0} Real Real.instLE (ec4604_2880_1_348 (ec4604_2880_1_26 T)) (ec4604_2880_1_92 (ec4604_2880_1_344 P (ec4604_2880_1_26 (ec4604_2880_1_169 (ec4604_2880_1_354 P (ec4604_2880_1_26 T))))) (ec4604_2880_1_380 P))) (ec4604_2880_1_823 P) (ec4604_2880_1_1194 P)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma supply_factor :
    ∀ᶠ T : ℕ in atTop, 5 * T ≤ card (Helper P) * P.prec T * exp (-400 * P.X) := by
  exact (@Eq.mpr (@Filter.Eventually Nat (fun (T : Nat) ↦ @LE.le Real Real.instLE (ec4604_2880_1_348 (ec4604_2880_1_26 T)) (ec4604_2880_1_92 (ec4604_2880_1_92 (ec4604_2880_1_26 (ec4604_2880_1_467 P)) (ec4604_2880_1_26 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prec P T))) (ec4604_2880_1_380 P))) ec4604_2880_1_24) (@Filter.Eventually Nat (fun (T : Nat) ↦ @LE.le Real Real.instLE (ec4604_2880_1_348 (ec4604_2880_1_26 T)) (ec4604_2880_1_92 (ec4604_2880_1_344 P (ec4604_2880_1_26 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prec P T))) (ec4604_2880_1_380 P))) ec4604_2880_1_24) (@id (@Eq Prop (@Filter.Eventually Nat (fun (T : Nat) ↦ @LE.le Real Real.instLE (ec4604_2880_1_348 (ec4604_2880_1_26 T)) (ec4604_2880_1_92 (ec4604_2880_1_92 (ec4604_2880_1_26 (ec4604_2880_1_467 P)) (ec4604_2880_1_26 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prec P T))) (ec4604_2880_1_380 P))) ec4604_2880_1_24) (@Filter.Eventually Nat (fun (T : Nat) ↦ @LE.le Real Real.instLE (ec4604_2880_1_348 (ec4604_2880_1_26 T)) (ec4604_2880_1_92 (ec4604_2880_1_344 P (ec4604_2880_1_26 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prec P T))) (ec4604_2880_1_380 P))) ec4604_2880_1_24)) (@congrArg Nat Prop (ec4604_2880_1_467 P) (ec4604_2880_1_260 P) (fun (_a : Nat) ↦ @Filter.Eventually Nat (fun (T : Nat) ↦ @LE.le Real Real.instLE (ec4604_2880_1_348 (ec4604_2880_1_26 T)) (ec4604_2880_1_92 (ec4604_2880_1_92 (ec4604_2880_1_26 _a) (ec4604_2880_1_26 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prec P T))) (ec4604_2880_1_380 P))) ec4604_2880_1_24) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.count P))) (ec4604_2880_1_1195 P))

lemma supply :
    ∀ᶠ T : ℕ in atTop, 5 * (T * P.H) ≤ log |(↑(∏ i, modulus P T i) : ℝ)| := by
  filter_upwards [supply_factor P] with T hT
  have pos (i : Helper P) : 0 < (P.prime i : ℝ) := by
    exact_mod_cast (P.prime_prime _ i.2).pos
  rw [Int.cast_prod]
  simp only [modulus, Int.cast_pow, Int.cast_natCast]
  rw [abs_of_pos (Finset.prod_pos fun i _ => pow_pos (pos i) _),
    Real.log_prod (fun i _ => (pow_pos (pos i) _).ne'), ← mul_assoc]
  simp only [Real.log_pow]
  refine (mul_le_mul_of_nonneg_right hT (H_pos P).le).trans ?_
  rw [mul_assoc, mul_assoc, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (P.prime_lo _ i.2) (Nat.cast_nonneg _)

/-- Polynomial size of one stack. -/
lemma size_index {T u v : ℕ} (hT : P.σ.N ≤ T) (d : Stage P T)
    (hr : card d.Row ≤ T ^ u) (hc : card d.Col ≤ T ^ u) (hd : card d.D ≤ T ^ v) :
    card d.Index ≤ T ^ degree P u v := by
  have ha : card d.Minus ≤ T ^ v :=
    (Nat.le_of_dvd Fintype.card_pos d.even_minus.dvd).trans hd
  have hb : card d.Plus ≤ T ^ v :=
    (Nat.le_of_dvd Fintype.card_pos d.even_plus.dvd).trans hd
  simp only [Stage.Index, Cost.StackBound.Shape, Stage.MLeg, Stage.DN, Stage.MinusN, Stage.PlusN,
    Fintype.card_prod, Fintype.card_unit, one_mul, Fintype.card_fun, Fintype.card_fin]
  let W := (T ^ v) ^ P.σ.n
  calc
    _ ≤ W * (W * ((T * (W * T ^ u)) * W)) * T ^ u := by unfold W; gcongr
    _ = _ := by
      rw [degree, mul_comm 2 u, mul_comm 4]
      simp only [pow_add, pow_mul, pow_one]
      unfold W
      ring

@[reducible] noncomputable def ec4604_4909_1_47 :
    Nat :=
  ec4604_4909_1_33 (nat_lit 1)

@[reducible] noncomputable def ec4604_4909_1_75 :
    Nat :=
  ec4604_4909_1_33 ec4604_4909_1_10

@[reducible] noncomputable def ec4604_4909_1_100 :
    Nat :=
  Nat.mul (nat_lit 100) ec4604_4909_1_75

theorem ec4604_4909_1_473 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_4909_1_7 (ec4604_4909_1_367 P e) i → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_4909_1_9 P) (ec4604_4909_1_399 P i)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_4909_1_7 (ec4604_4909_1_367 P e) i) ↦ (ec4604_4909_1_418 P i).1 (ec4604_4909_1_11 P) (ec4604_4909_1_465 P e i genericMarker)

theorem ec4604_4909_1_481 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_4909_1_7 (ec4604_4909_1_367 P e) i → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_4909_1_9 P) (ec4604_4909_1_399 P i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_4909_1_9 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_4909_1_399 P i))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_4909_1_7 (ec4604_4909_1_367 P e) i) ↦ (ec4604_4909_1_420 P i).2.2.2.2.2.2.1 (ec4604_4909_1_473 P e i genericMarker)

theorem ec4604_4909_1_534 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8307548208595695849135857897766912000) ec4604_4909_1_160 (ec4604_4909_1_486 P e i)) (ec4604_4909_1_397 P e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_4909_1_160 ec4604_4909_1_123) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ ec4604_4909_1_488 P e i ec4604_4909_1_123 (ec4604_4909_1_397 P e) (ec4604_4909_1_458 P e i) (ec4604_4909_1_532 P e i)

theorem ec4604_4909_1_541 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_4909_1_7 (ec4604_4909_1_367 P e) i → @LT.lt.{0} Real Real.instLT ec4604_4909_1_71 (ec4604_4909_1_402 i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_4909_1_7 (ec4604_4909_1_367 P e) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec4604_4909_1_402 i) ec4604_4909_1_71 (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec4604_4909_1_402 i) ec4604_4909_1_71) (ec4604_4909_1_414 i) ec4604_4909_1_188 (ec4604_4909_1_21 (nat_lit 64) (ec4604_4909_1_402 i) ec4604_4909_1_36 (ec4604_4909_1_475 P e i genericMarker)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 671091280) ec4604_4909_1_74 (ec4604_4909_1_427 i) (Nat.add ec4604_4909_1_256 ec4604_4909_1_253) ec4604_4909_1_188 (ec4604_4909_1_414 i) (Nat.add ec4604_4909_1_121 ec4604_4909_1_134) (ec4604_4909_1_88 ec4604_4909_1_51) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec4604_4909_1_432 i) ec4604_4909_1_64 ec4604_4909_1_153 ec4604_4909_1_121 ec4604_4909_1_134 (ec4604_4909_1_429 i ec4604_4909_1_15 ec4604_4909_1_64 ec4604_4909_1_108 (ec4604_4909_1_469 i)) (ec4604_4909_1_437 i ec4604_4909_1_146 ec4604_4909_1_128 (nat_lit 64) (ec4604_4909_1_429 i ec4604_4909_1_24 ec4604_4909_1_146 ec4604_4909_1_158 (ec4604_4909_1_459 i)))) (ec4604_4909_1_433 i ec4604_4909_1_51 (ec4604_4909_1_414 i) ec4604_4909_1_255 (ec4604_4909_1_430 i)) (nat_lit 9) (@Eq.refl.{1} Bool Bool.true) (ec4604_4909_1_435 i ec4604_4909_1_256 ec4604_4909_1_253 Bool.true Bool.true (ec4604_4909_1_435 i ec4604_4909_1_139 ec4604_4909_1_198 Bool.false Bool.true (ec4604_4909_1_434 i ec4604_4909_1_125 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec4604_4909_1_432 i) ec4604_4909_1_64 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4604_4909_1_120 (nat_lit 0) (ec4604_4909_1_433 i ec4604_4909_1_15 ec4604_4909_1_64 ec4604_4909_1_108 (ec4604_4909_1_469 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec4604_4909_1_432 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec4604_4909_1_64 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)))) (ec4604_4909_1_434 i ec4604_4909_1_178 Bool.true (nat_lit 63) (ec4604_4909_1_439 i ec4604_4909_1_152 ec4604_4909_1_60 ec4604_4909_1_138 ec4604_4909_1_116 (ec4604_4909_1_438 i ec4604_4909_1_146 ec4604_4909_1_129 (nat_lit 10) (ec4604_4909_1_433 i ec4604_4909_1_24 ec4604_4909_1_146 ec4604_4909_1_158 (ec4604_4909_1_459 i))) (ec4604_4909_1_437 i ec4604_4909_1_36 ec4604_4909_1_99 (nat_lit 7) (ec4604_4909_1_502 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec4604_4909_1_29 ec4604_4909_1_211 (Nat.add ec4604_4909_1_100 ec4604_4909_1_84) ec4604_4909_1_152 ec4604_4909_1_60 (Nat.mul (nat_lit 10) ec4604_4909_1_87) (Nat.mul (nat_lit 7) ec4604_4909_1_47) (ec4604_4909_1_238 ec4604_4909_1_146 ec4604_4909_1_87 (nat_lit 10) (ec4604_4909_1_231 ec4604_4909_1_10 ec4604_4909_1_146 ec4604_4909_1_93 ec4604_4909_1_232)) (ec4604_4909_1_235 ec4604_4909_1_36 ec4604_4909_1_47 (nat_lit 7) (ec4604_4909_1_233 (nat_lit 1) ec4604_4909_1_36 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec4604_4909_1_337)) (nat_lit 9) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec4604_4909_1_230 ec4604_4909_1_150 ec4604_4909_1_62 ec4604_4909_1_100 ec4604_4909_1_84 (ec4604_4909_1_235 ec4604_4909_1_146 ec4604_4909_1_75 (nat_lit 100) (ec4604_4909_1_233 ec4604_4909_1_10 ec4604_4909_1_146 ec4604_4909_1_93 ec4604_4909_1_232)) (ec4604_4909_1_238 ec4604_4909_1_36 ec4604_4909_1_55 (nat_lit 70) (ec4604_4909_1_231 (nat_lit 1) ec4604_4909_1_36 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec4604_4909_1_337)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2))))) (ec4604_4909_1_435 i ec4604_4909_1_199 ec4604_4909_1_132 Bool.true Bool.true (ec4604_4909_1_434 i ec4604_4909_1_184 Bool.true (nat_lit 9) (ec4604_4909_1_439 i ec4604_4909_1_66 (ec4604_4909_1_414 i) ec4604_4909_1_115 ec4604_4909_1_137 (ec4604_4909_1_438 i ec4604_4909_1_36 ec4604_4909_1_107 (nat_lit 16777216) (ec4604_4909_1_433 i (nat_lit 1) ec4604_4909_1_36 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 671091280)) (ec4604_4909_1_480 i))) (ec4604_4909_1_429 i ec4604_4909_1_51 (ec4604_4909_1_414 i) ec4604_4909_1_255 (ec4604_4909_1_430 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS ec4604_4909_1_66 (ec4604_4909_1_397 P e) (ec4604_4909_1_414 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 71303172) ec4604_4909_1_45 (ec4604_4909_1_312 P e) (Nat.add ec4604_4909_1_162 ec4604_4909_1_170) ec4604_4909_1_66 (ec4604_4909_1_397 P e) (Nat.mul (nat_lit 16777216) ec4604_4909_1_76) (ec4604_4909_1_65 ec4604_4909_1_23) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec4604_4909_1_386 P e) ec4604_4909_1_36 ec4604_4909_1_76 (nat_lit 16777216) (ec4604_4909_1_391 P e (nat_lit 1) ec4604_4909_1_36 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 71303172)) (ec4604_4909_1_381 P e))) (ec4604_4909_1_395 P e ec4604_4909_1_23 (ec4604_4909_1_397 P e) ec4604_4909_1_200 (ec4604_4909_1_394 P e)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec4604_4909_1_386 P e) ec4604_4909_1_162 ec4604_4909_1_170 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec4604_4909_1_386 P e) ec4604_4909_1_155 Bool.false (nat_lit 1048575) (ec4604_4909_1_392 P e ec4604_4909_1_69 ec4604_4909_1_144 ec4604_4909_1_98 ec4604_4909_1_104 (ec4604_4909_1_387 P e ec4604_4909_1_36 ec4604_4909_1_72 (nat_lit 16) (ec4604_4909_1_395 P e (nat_lit 1) ec4604_4909_1_36 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 71303172)) (ec4604_4909_1_381 P e))) (ec4604_4909_1_391 P e ec4604_4909_1_0 ec4604_4909_1_144 ec4604_4909_1_102 (ec4604_4909_1_384 P e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec4604_4909_1_144 ec4604_4909_1_69 ec4604_4909_1_186))) (ec4604_4909_1_392 P e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec4604_4909_1_144) (ec4604_4909_1_397 P e) ec4604_4909_1_122 ec4604_4909_1_118 (ec4604_4909_1_387 P e ec4604_4909_1_144 ec4604_4909_1_97 (nat_lit 1048576) (ec4604_4909_1_395 P e ec4604_4909_1_0 ec4604_4909_1_144 ec4604_4909_1_102 (ec4604_4909_1_384 P e))) (ec4604_4909_1_391 P e ec4604_4909_1_23 (ec4604_4909_1_397 P e) ec4604_4909_1_200 (ec4604_4909_1_394 P e)) (ec4604_4909_1_393 P e ec4604_4909_1_144 (ec4604_4909_1_261 P e ec4604_4909_1_149 (ec4604_4909_1_126 P e) (ec4604_4909_1_351 P e))).1))) (ec4604_4909_1_474 P e i genericMarker)))) (ec4604_4909_1_434 i ec4604_4909_1_117 Bool.true (nat_lit 167771711) (ec4604_4909_1_439 i OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4604_4909_1_36 (nat_lit 0) ec4604_4909_1_99 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec4604_4909_1_432 i)) (ec4604_4909_1_502 i) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))))

theorem ec4604_4909_1_553 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5070592729506360689228317722056) ec4604_4909_1_173 (ec4604_4909_1_506 P e i)) (ec4604_4909_1_406 e i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_4909_1_173 ec4604_4909_1_30) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ ec4604_4909_1_510 P e i ec4604_4909_1_30 (ec4604_4909_1_406 e i) (ec4604_4909_1_423 P i) (ec4604_4909_1_551 P e i)

theorem ec4604_4909_1_564 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_4909_1_7 (ec4604_4909_1_367 P e) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_4909_1_487 P e i) (Nat.add ec4604_4909_1_353 ec4604_4909_1_364) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_4909_1_7 (ec4604_4909_1_367 P e) i) ↦ ec4604_4909_1_496 P e i ec4604_4909_1_353 ec4604_4909_1_364 Bool.true Bool.true (ec4604_4909_1_496 P e i ec4604_4909_1_301 ec4604_4909_1_320 Bool.false Bool.true (ec4604_4909_1_498 P e i ec4604_4909_1_298 Bool.false (nat_lit 1638399) (ec4604_4909_1_500 P e i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec4604_4909_1_41 e)) (ec4604_4909_1_397 P e) ec4604_4909_1_219 ec4604_4909_1_220 (ec4604_4909_1_493 P e i (ec4604_4909_1_41 e) ec4604_4909_1_213 (nat_lit 1048576) (ec4604_4909_1_490 P e i ec4604_4909_1_105 (ec4604_4909_1_41 e) (ec4604_4909_1_456 P e i) (ec4604_4909_1_535 P e i))) (ec4604_4909_1_534 P e i) (ec4604_4909_1_393 P e (ec4604_4909_1_41 e) (ec4604_4909_1_262 P e (ec4604_4909_1_35 P) (ec4604_4909_1_67 e) (ec4604_4909_1_363 P e))).1)) (ec4604_4909_1_496 P e i ec4604_4909_1_197 ec4604_4909_1_278 Bool.true Bool.true (ec4604_4909_1_498 P e i ec4604_4909_1_180 Bool.true (nat_lit 2076887052148923960369910924501319679) (ec4604_4909_1_492 P e i OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4604_4909_1_36 (nat_lit 0) ec4604_4909_1_172 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec4604_4909_1_487 P e i)) (ec4604_4909_1_545 P e i) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec4604_4909_1_498 P e i ec4604_4909_1_274 Bool.true (nat_lit 68719476735) (ec4604_4909_1_492 P e i ec4604_4909_1_150 ec4604_4909_1_62 ec4604_4909_1_204 ec4604_4909_1_183 (ec4604_4909_1_493 P e i ec4604_4909_1_146 ec4604_4909_1_196 (nat_lit 100) (ec4604_4909_1_490 P e i ec4604_4909_1_43 ec4604_4909_1_146 (ec4604_4909_1_447 P i) (ec4604_4909_1_539 P e i))) (ec4604_4909_1_504 P e i (nat_lit 70) (ec4604_4909_1_545 P e i)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)))) (ec4604_4909_1_496 P e i ec4604_4909_1_306 ec4604_4909_1_352 Bool.true Bool.false (ec4604_4909_1_498 P e i ec4604_4909_1_304 Bool.true (nat_lit 4915199) (ec4604_4909_1_492 P e i (ec4604_4909_1_397 P e) (ec4604_4909_1_414 i) ec4604_4909_1_218 ec4604_4909_1_240 (ec4604_4909_1_490 P e i ec4604_4909_1_123 (ec4604_4909_1_397 P e) (ec4604_4909_1_458 P e i) (ec4604_4909_1_532 P e i)) (ec4604_4909_1_488 P e i ec4604_4909_1_142 (ec4604_4909_1_414 i) (ec4604_4909_1_471 P e i) (ec4604_4909_1_526 P e i)) (ec4604_4909_1_474 P e i genericMarker))) (ec4604_4909_1_496 P e i ec4604_4909_1_311 ec4604_4909_1_289 Bool.false Bool.false (ec4604_4909_1_498 P e i ec4604_4909_1_307 Bool.false (nat_lit 1638399) (ec4604_4909_1_500 P e i (ec4604_4909_1_57 P) (ec4604_4909_1_397 P e) ec4604_4909_1_252 ec4604_4909_1_220 (ec4604_4909_1_493 P e i (ec4604_4909_1_42 P) ec4604_4909_1_247 (nat_lit 1048576) (ec4604_4909_1_501 P e i (ec4604_4909_1_25 P) ec4604_4909_1_247 (ec4604_4909_1_488 P e i ec4604_4909_1_156 (ec4604_4909_1_25 P) (ec4604_4909_1_484 P e i) (ec4604_4909_1_491 P e i)))) (ec4604_4909_1_534 P e i) (ec4604_4909_1_385 P e))) (ec4604_4909_1_498 P e i ec4604_4909_1_282 Bool.false (nat_lit 1638399) (ec4604_4909_1_500 P e i (ec4604_4909_1_50 P) (ec4604_4909_1_397 P e) ec4604_4909_1_189 ec4604_4909_1_220 (ec4604_4909_1_493 P e i (ec4604_4909_1_32 P) ec4604_4909_1_179 (nat_lit 1048576) (ec4604_4909_1_501 P e i (ec4604_4909_1_18 P) ec4604_4909_1_179 (ec4604_4909_1_488 P e i ec4604_4909_1_26 (ec4604_4909_1_18 P) (ec4604_4909_1_436 P i) (ec4604_4909_1_540 P e i)))) (ec4604_4909_1_534 P e i) (ec4604_4909_1_389 P e)))))

theorem ec4604_4909_1_565 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_4909_1_7 (ec4604_4909_1_367 P e) i → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_4909_1_487 P e i) ec4604_4909_1_378 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_4909_1_487 P e i) (Nat.add ec4604_4909_1_374 ec4604_4909_1_378) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_4909_1_7 (ec4604_4909_1_367 P e) i) ↦ ec4604_4909_1_496 P e i ec4604_4909_1_374 ec4604_4909_1_378 Bool.true Bool.true (ec4604_4909_1_564 P e i genericMarker)

theorem ec4604_4909_1_576 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_4909_1_487 P e i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_4909_1_487 P e i) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ ec4604_4909_1_498 P e i

theorem ec4604_4909_1_577 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_4909_1_487 P e i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_4909_1_487 P e i) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_4909_1_487 P e i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ ec4604_4909_1_497 P e i

theorem ec4604_4909_1_578 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8307548208595695849135857897766912000) ec4604_4909_1_160 (ec4604_4909_1_486 P e i) ec4604_4909_1_105 (ec4604_4909_1_456 P e i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ ec4604_4909_1_537 P e i

theorem ec4604_4909_1_579 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5070592729506360689228317722056) ec4604_4909_1_173 (ec4604_4909_1_506 P e i)) (ec4604_4909_1_406 e i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_4909_1_173 ec4604_4909_1_30) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ ec4604_4909_1_553 P e i

theorem ec4604_4909_1_580 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_4909_1_511 P e i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_4909_1_511 P e i) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ ec4604_4909_1_522 P e i

theorem ec4604_4909_1_582 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070592729506360689228317722056) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5070592729506360689228317722056) ec4604_4909_1_173 (ec4604_4909_1_506 P e i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070592729506360689228317722056) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5070592729506360689228317722056) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5070592729506360689228317722056) ec4604_4909_1_173 (ec4604_4909_1_506 P e i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_4909_1_173 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ ec4604_4909_1_510 P e i

theorem ec4604_4909_1_583 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8307548208595695849135857897766912000) ec4604_4909_1_160 (ec4604_4909_1_486 P e i) ec4604_4909_1_156 (ec4604_4909_1_484 P e i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ ec4604_4909_1_524 P e i

theorem ec4604_4909_1_584 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_4909_1_511 P e i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_4909_1_511 P e i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_4909_1_511 P e i) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ ec4604_4909_1_516 P e i

theorem ec4604_4909_1_585 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_4909_1_511 P e i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_4909_1_511 P e i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ ec4604_4909_1_512 P e i

theorem ec4604_4909_1_586 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307548208595695849135857897766912000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8307548208595695849135857897766912000) ec4604_4909_1_160 (ec4604_4909_1_486 P e i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307548208595695849135857897766912000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8307548208595695849135857897766912000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8307548208595695849135857897766912000) ec4604_4909_1_160 (ec4604_4909_1_486 P e i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_4909_1_160 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ ec4604_4909_1_488 P e i

theorem ec4604_4909_1_587 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5070592729506360689228317722056) ec4604_4909_1_173 (ec4604_4909_1_506 P e i) ec4604_4909_1_30 (ec4604_4909_1_423 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ ec4604_4909_1_554 P e i

theorem ec4604_4909_1_588 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5070592729506360689228317722056) ec4604_4909_1_173 (ec4604_4909_1_506 P e i) ec4604_4909_1_124 (ec4604_4909_1_467 P e i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ ec4604_4909_1_542 P e i

theorem ec4604_4909_1_589 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5070592729506360689228317722056) ec4604_4909_1_173 (ec4604_4909_1_506 P e i) ec4604_4909_1_173 (ec4604_4909_1_506 P e i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ ec4604_4909_1_507 P e i

theorem ec4604_4909_1_590 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8307548208595695849135857897766912000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8307548208595695849135857897766912000) ec4604_4909_1_160 (ec4604_4909_1_486 P e i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8307548208595695849135857897766912000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8307548208595695849135857897766912000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8307548208595695849135857897766912000) ec4604_4909_1_160 (ec4604_4909_1_486 P e i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_4909_1_160 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ ec4604_4909_1_490 P e i

theorem ec4604_4909_1_591 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_4909_1_487 P e i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_4909_1_487 P e i) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_4909_1_487 P e i) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ ec4604_4909_1_500 P e i

theorem ec4604_4909_1_592 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070592729506360689228317722056) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5070592729506360689228317722056) ec4604_4909_1_173 (ec4604_4909_1_506 P e i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070592729506360689228317722056) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5070592729506360689228317722056) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5070592729506360689228317722056) ec4604_4909_1_173 (ec4604_4909_1_506 P e i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_4909_1_173 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ ec4604_4909_1_508 P e i

theorem ec4604_4909_1_593 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_4909_1_511 P e i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4604_4909_1_511 P e i) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_4909_1_511 P e i) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ ec4604_4909_1_521 P e i

theorem ec4604_4909_1_594 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8307548208595695849135857897766912000) ec4604_4909_1_160 (ec4604_4909_1_486 P e i)) (ec4604_4909_1_402 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_4909_1_160 ec4604_4909_1_136) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ ec4604_4909_1_531 P e i

theorem ec4604_4909_1_596 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_4909_1_487 P e i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_4909_1_487 P e i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4604_4909_1_487 P e i) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) ↦ ec4604_4909_1_496 P e i

theorem ec4604_4909_1_598 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_4909_1_7 (ec4604_4909_1_367 P e) i → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_4909_1_9 P) (ec4604_4909_1_399 P i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_4909_1_9 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_4909_1_399 P i))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_4909_1_7 (ec4604_4909_1_367 P e) i) ↦ ec4604_4909_1_481 P e i genericMarker

theorem ec4604_4909_1_599 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_4909_1_7 (ec4604_4909_1_367 P e) i → @LT.lt.{0} Real Real.instLT ec4604_4909_1_71 (ec4604_4909_1_402 i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_4909_1_7 (ec4604_4909_1_367 P e) i) ↦ ec4604_4909_1_541 P e i genericMarker

theorem ec4604_4909_1_600 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_4909_1_7 (ec4604_4909_1_367 P e) i → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_4909_1_9 P) (ec4604_4909_1_399 P i)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_4909_1_7 (ec4604_4909_1_367 P e) i) ↦ ec4604_4909_1_473 P e i genericMarker

theorem ec4604_4909_1_602 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_4909_1_7 (ec4604_4909_1_367 P e) i → Not (@LE.le.{0} Real Real.instLE (ec4604_4909_1_406 e i) (ec4604_4909_1_410 P i)) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_4909_1_7 (ec4604_4909_1_367 P e) i) (h : Not (@LE.le.{0} Real Real.instLE (ec4604_4909_1_406 e i) (ec4604_4909_1_410 P i))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 8307548208595695849135857897766912000) ec4604_4909_1_160 (ec4604_4909_1_486 P e i) (Nat.add ec4604_4909_1_374 ec4604_4909_1_378) (ec4604_4909_1_565 P e i genericMarker (ec4604_4909_1_560 P e i genericMarker (ec4604_4909_1_596 P e i ec4604_4909_1_356 ec4604_4909_1_361 Bool.true Bool.false (ec4604_4909_1_596 P e i ec4604_4909_1_341 ec4604_4909_1_297 Bool.false Bool.true (ec4604_4909_1_576 P e i ec4604_4909_1_339 Bool.false (nat_lit 1717986918399) (ec4604_4909_1_495 P e i (ec4604_4909_1_574 P i) (ec4604_4909_1_568 P i) ec4604_4909_1_295 ec4604_4909_1_245 (ec4604_4909_1_494 P e i (ec4604_4909_1_25 P) (ec4604_4909_1_571 P i) ec4604_4909_1_250 ec4604_4909_1_167 (ec4604_4909_1_590 P e i ec4604_4909_1_156 (ec4604_4909_1_25 P) (ec4604_4909_1_484 P e i) (ec4604_4909_1_491 P e i)) (ec4604_4909_1_590 P e i (nat_lit 1) (ec4604_4909_1_571 P i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8307548208595695849135857897766912000)) (ec4604_4909_1_546 P e i))) (ec4604_4909_1_586 P e i ec4604_4909_1_148 (ec4604_4909_1_568 P i) (ec4604_4909_1_595 P e i) (ec4604_4909_1_583 P e i)) (ec4604_4909_1_598 P e i genericMarker))) (ec4604_4909_1_576 P e i ec4604_4909_1_287 Bool.true (nat_lit 112588272697343924) (ec4604_4909_1_492 P e i ec4604_4909_1_71 (ec4604_4909_1_402 i) ec4604_4909_1_177 ec4604_4909_1_228 (ec4604_4909_1_493 P e i ec4604_4909_1_36 ec4604_4909_1_174 (nat_lit 18446744073709551616) (ec4604_4909_1_590 P e i ec4604_4909_1_6 ec4604_4909_1_36 (ec4604_4909_1_428 P i) (ec4604_4909_1_543 P e i))) (ec4604_4909_1_594 P e i) (ec4604_4909_1_599 P e i genericMarker)))) (ec4604_4909_1_596 P e i ec4604_4909_1_334 ec4604_4909_1_335 Bool.false Bool.false (ec4604_4909_1_576 P e i ec4604_4909_1_328 Bool.false (nat_lit 1717986918399) (ec4604_4909_1_591 P e i (ec4604_4909_1_569 e i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4604_4909_1_41 e) (ec4604_4909_1_402 i)) ec4604_4909_1_201 ec4604_4909_1_300 (ec4604_4909_1_590 P e i ec4604_4909_1_79 (ec4604_4909_1_569 e i) (ec4604_4909_1_573 P i) (ec4604_4909_1_578 P e i)) (ec4604_4909_1_577 P e i (ec4604_4909_1_41 e) (ec4604_4909_1_402 i) ec4604_4909_1_209 ec4604_4909_1_228 (ec4604_4909_1_586 P e i ec4604_4909_1_105 (ec4604_4909_1_41 e) (ec4604_4909_1_456 P e i) (ec4604_4909_1_535 P e i)) (ec4604_4909_1_594 P e i)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_mul_rules Bool.false (ec4604_4909_1_19 e) (ec4604_4909_1_396 i)).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 4835703278458516694630404) ec4604_4909_1_31 (ec4604_4909_1_413 i) (Nat.add ec4604_4909_1_140 ec4604_4909_1_111) ec4604_4909_1_36 (ec4604_4909_1_398 i) ec4604_4909_1_49 (ec4604_4909_1_37 ec4604_4909_1_2) (ec4604_4909_1_461 i) (ec4604_4909_1_422 i ec4604_4909_1_2 (ec4604_4909_1_398 i) ec4604_4909_1_106 (ec4604_4909_1_424 i)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec4604_4909_1_425 i) ec4604_4909_1_140 ec4604_4909_1_111 Bool.true Bool.true (ec4604_4909_1_426 i ec4604_4909_1_63 (ec4604_4909_1_398 i) ec4604_4909_1_80 ec4604_4909_1_81 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec4604_4909_1_425 i) ec4604_4909_1_36 ec4604_4909_1_48 (nat_lit 1208925819614629173657600) (ec4604_4909_1_422 i (nat_lit 1) ec4604_4909_1_36 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4835703278458516694630404)) (ec4604_4909_1_453 i))) (ec4604_4909_1_421 i ec4604_4909_1_2 (ec4604_4909_1_398 i) ec4604_4909_1_106 (ec4604_4909_1_424 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4835703278458516699086852) ec4604_4909_1_54 (ec4604_4909_1_440 i) (Nat.add ec4604_4909_1_171 ec4604_4909_1_215) ec4604_4909_1_63 (ec4604_4909_1_398 i) (Nat.mul (nat_lit 1208925819614629173657600) ec4604_4909_1_82) (ec4604_4909_1_61 ec4604_4909_1_3) (ec4604_4909_1_450 i (nat_lit 1208925819614629173657600) (ec4604_4909_1_505 i)) (ec4604_4909_1_444 i ec4604_4909_1_3 (ec4604_4909_1_398 i) ec4604_4909_1_101 (ec4604_4909_1_468 i)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec4604_4909_1_445 i) ec4604_4909_1_171 ec4604_4909_1_215 Bool.true Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec4604_4909_1_445 i) ec4604_4909_1_161 Bool.true (nat_lit 65535) (ec4604_4909_1_446 i ec4604_4909_1_71 (ec4604_4909_1_402 i) ec4604_4909_1_95 ec4604_4909_1_113 (ec4604_4909_1_448 i ec4604_4909_1_36 ec4604_4909_1_83 (nat_lit 18446744073709551616) (ec4604_4909_1_444 i (nat_lit 1) ec4604_4909_1_36 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4835703278458516699086852)) (ec4604_4909_1_482 i))) (ec4604_4909_1_443 i ec4604_4909_1_28 (ec4604_4909_1_402 i) (ec4604_4909_1_415 i) (ec4604_4909_1_441 i)) (ec4604_4909_1_599 P e i genericMarker))) (ec4604_4909_1_446 i (ec4604_4909_1_411 i) (ec4604_4909_1_403 i) ec4604_4909_1_127 ec4604_4909_1_154 (ec4604_4909_1_448 i (ec4604_4909_1_402 i) ec4604_4909_1_119 (nat_lit 65536) (ec4604_4909_1_444 i ec4604_4909_1_28 (ec4604_4909_1_402 i) (ec4604_4909_1_415 i) (ec4604_4909_1_441 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec4604_4909_1_445 i) (ec4604_4909_1_398 i) ec4604_4909_1_68 ec4604_4909_1_94 ec4604_4909_1_103 (ec4604_4909_1_443 i ec4604_4909_1_3 (ec4604_4909_1_398 i) ec4604_4909_1_101 (ec4604_4909_1_468 i)) (ec4604_4909_1_450 i (nat_lit 1048576) (ec4604_4909_1_505 i))) (ec4604_4909_1_476 P e i genericMarker))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec4604_4909_1_425 i) ec4604_4909_1_73 Bool.true (nat_lit 1208925819614629173657598) (ec4604_4909_1_426 i OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4604_4909_1_36 (nat_lit 0) ec4604_4909_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec4604_4909_1_425 i)) (ec4604_4909_1_461 i) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))))) (ec4604_4909_1_576 P e i ec4604_4909_1_332 Bool.false (nat_lit 1717986918399) (ec4604_4909_1_591 P e i (ec4604_4909_1_568 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4604_4909_1_569 e i) ec4604_4909_1_157) ec4604_4909_1_242 ec4604_4909_1_280 (ec4604_4909_1_590 P e i ec4604_4909_1_148 (ec4604_4909_1_568 P i) (ec4604_4909_1_595 P e i) (ec4604_4909_1_583 P e i)) (ec4604_4909_1_577 P e i (ec4604_4909_1_569 e i) ec4604_4909_1_157 ec4604_4909_1_205 ec4604_4909_1_202 (ec4604_4909_1_586 P e i ec4604_4909_1_79 (ec4604_4909_1_569 e i) (ec4604_4909_1_573 P i) (ec4604_4909_1_578 P e i)) (ec4604_4909_1_499 P e i ec4604_4909_1_146 ec4604_4909_1_193 (nat_lit 4) (ec4604_4909_1_586 P e i ec4604_4909_1_43 ec4604_4909_1_146 (ec4604_4909_1_447 P i) (ec4604_4909_1_539 P e i)))) (ec4604_4909_1_21 (nat_lit 4) (ec4604_4909_1_566 P i) (ec4604_4909_1_567 e i) (ec4604_4909_1_600 P e i genericMarker) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 5070592729506360689228317722056) ec4604_4909_1_173 (ec4604_4909_1_506 P e i) (Nat.add ec4604_4909_1_377 ec4604_4909_1_379) (ec4604_4909_1_566 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec4604_4909_1_567 e i)) (ec4604_4909_1_176 ec4604_4909_1_1) (Nat.mul (nat_lit 16) ec4604_4909_1_260) (ec4604_4909_1_582 P e i ec4604_4909_1_1 (ec4604_4909_1_566 P i) ec4604_4909_1_109 (ec4604_4909_1_587 P e i)) (ec4604_4909_1_585 P e i (ec4604_4909_1_567 e i) ec4604_4909_1_260 (nat_lit 16) (ec4604_4909_1_592 P e i ec4604_4909_1_159 (ec4604_4909_1_567 e i) (ec4604_4909_1_485 P e i) (ec4604_4909_1_525 P e i))) (nat_lit 15) (@Eq.refl.{1} Bool Bool.true) Bool.true (ec4604_4909_1_584 P e i ec4604_4909_1_377 ec4604_4909_1_379 Bool.true Bool.true (ec4604_4909_1_584 P e i ec4604_4909_1_354 ec4604_4909_1_372 Bool.true Bool.false (ec4604_4909_1_584 P e i ec4604_4909_1_281 ec4604_4909_1_330 Bool.true Bool.true (ec4604_4909_1_580 P e i ec4604_4909_1_277 Bool.true (nat_lit 15) (ec4604_4909_1_593 P e i (ec4604_4909_1_566 P i) (ec4604_4909_1_570 e i) ec4604_4909_1_190 ec4604_4909_1_207 (ec4604_4909_1_592 P e i ec4604_4909_1_1 (ec4604_4909_1_566 P i) ec4604_4909_1_109 (ec4604_4909_1_587 P e i)) (ec4604_4909_1_579 P e i) (ec4604_4909_1_601 P e i h))) (ec4604_4909_1_584 P e i ec4604_4909_1_208 ec4604_4909_1_299 Bool.true Bool.true (ec4604_4909_1_580 P e i ec4604_4909_1_192 Bool.true (nat_lit 1267648182376590171138827484671) (ec4604_4909_1_593 P e i OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4604_4909_1_36 (nat_lit 0) ec4604_4909_1_181 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec4604_4909_1_511 P e i)) (ec4604_4909_1_556 P e i) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec4604_4909_1_580 P e i ec4604_4909_1_292 Bool.true (nat_lit 1) (ec4604_4909_1_593 P e i (ec4604_4909_1_572 P e) (ec4604_4909_1_398 i) ec4604_4909_1_212 ec4604_4909_1_216 (ec4604_4909_1_592 P e i ec4604_4909_1_52 (ec4604_4909_1_572 P e) (ec4604_4909_1_449 P e i) (ec4604_4909_1_549 P e i)) (ec4604_4909_1_550 P e i) (ec4604_4909_1_462 P e i genericMarker))))) (ec4604_4909_1_562 P e i)) (ec4604_4909_1_563 P e i genericMarker (ec4604_4909_1_584 P e i ec4604_4909_1_362 ec4604_4909_1_357 Bool.true Bool.true (ec4604_4909_1_584 P e i ec4604_4909_1_347 ec4604_4909_1_317 Bool.false Bool.true (ec4604_4909_1_580 P e i ec4604_4909_1_345 Bool.false (nat_lit 1048575) (ec4604_4909_1_517 P e i (ec4604_4909_1_574 P i) (ec4604_4909_1_568 P i) ec4604_4909_1_309 ec4604_4909_1_225 (ec4604_4909_1_518 P e i (ec4604_4909_1_25 P) (ec4604_4909_1_571 P i) ec4604_4909_1_237 ec4604_4909_1_244 (ec4604_4909_1_592 P e i ec4604_4909_1_124 (ec4604_4909_1_25 P) (ec4604_4909_1_467 P e i) (ec4604_4909_1_538 P e i)) (ec4604_4909_1_592 P e i ec4604_4909_1_135 (ec4604_4909_1_571 P i) (ec4604_4909_1_470 P e i) (ec4604_4909_1_536 P e i))) (ec4604_4909_1_582 P e i ec4604_4909_1_114 (ec4604_4909_1_568 P i) (ec4604_4909_1_597 P e i) (ec4604_4909_1_588 P e i)) (ec4604_4909_1_598 P e i genericMarker))) (ec4604_4909_1_580 P e i ec4604_4909_1_314 Bool.true (nat_lit 1048575) (ec4604_4909_1_593 P e i (ec4604_4909_1_568 P i) (ec4604_4909_1_575 e i) ec4604_4909_1_227 ec4604_4909_1_272 (ec4604_4909_1_592 P e i ec4604_4909_1_114 (ec4604_4909_1_568 P i) (ec4604_4909_1_597 P e i) (ec4604_4909_1_588 P e i)) (ec4604_4909_1_582 P e i ec4604_4909_1_169 (ec4604_4909_1_575 e i) (ec4604_4909_1_581 P e i) (ec4604_4909_1_589 P e i)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec4604_4909_1_566 P i) (ec4604_4909_1_570 e i) (ec4604_4909_1_601 P e i h) (ec4604_4909_1_600 P e i genericMarker))))) (ec4604_4909_1_584 P e i ec4604_4909_1_343 ec4604_4909_1_296 Bool.true Bool.true (ec4604_4909_1_580 P e i ec4604_4909_1_342 Bool.true (nat_lit 15) (ec4604_4909_1_593 P e i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec4604_4909_1_575 e i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4604_4909_1_570 e i) ec4604_4909_1_68) ec4604_4909_1_273 ec4604_4909_1_276 (ec4604_4909_1_585 P e i (ec4604_4909_1_575 e i) ec4604_4909_1_270 (nat_lit 65536) (ec4604_4909_1_592 P e i ec4604_4909_1_169 (ec4604_4909_1_575 e i) (ec4604_4909_1_581 P e i) (ec4604_4909_1_589 P e i))) (ec4604_4909_1_520 P e i (ec4604_4909_1_570 e i) ec4604_4909_1_68 ec4604_4909_1_207 ec4604_4909_1_194 (ec4604_4909_1_579 P e i) (ec4604_4909_1_557 P e i)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec4604_4909_1_570 e i)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4604_4909_1_570 e i) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4604_4909_1_566 P i) (ec4604_4909_1_570 e i) ((ec4604_4909_1_420 P i).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4604_4909_1_9 P) (ec4604_4909_1_11 P)) ((ec4604_4909_1_412 P i).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules i).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.H_pos P)))) (ec4604_4909_1_601 P e i h)))))) (ec4604_4909_1_580 P e i ec4604_4909_1_286 Bool.true (nat_lit 68719345663) (ec4604_4909_1_593 P e i ec4604_4909_1_71 (ec4604_4909_1_402 i) ec4604_4909_1_195 ec4604_4909_1_224 (ec4604_4909_1_585 P e i ec4604_4909_1_36 ec4604_4909_1_182 (nat_lit 18446744073709551616) (ec4604_4909_1_592 P e i (nat_lit 1) ec4604_4909_1_36 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5070592729506360689228317722056)) (ec4604_4909_1_555 P e i))) (ec4604_4909_1_582 P e i ec4604_4909_1_92 (ec4604_4909_1_402 i) (ec4604_4909_1_455 P e i) (ec4604_4909_1_544 P e i)) (ec4604_4909_1_599 P e i genericMarker))))))))))))))) (@Eq.refl.{1} Bool Bool.true)

theorem ec4604_4909_1_603 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_4909_1_7 (ec4604_4909_1_367 P e) i → @LE.le.{0} Real Real.instLE (ec4604_4909_1_406 e i) (ec4604_4909_1_410 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (e i : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At.{0} Nat ec4604_4909_1_7 (ec4604_4909_1_367 P e) i) ↦ @Classical.byContradiction (@LE.le.{0} Real Real.instLE (ec4604_4909_1_406 e i) (ec4604_4909_1_410 P i)) (ec4604_4909_1_602 P e i genericMarker)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma log_budget (e : ℕ) :
    ∀ᶠ T : ℕ in atTop, 16 + 8 * (e * log T) ≤ P.σ.zeta * (T * P.H) := by
  exact (@OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.enter Nat ec4604_4909_1_7 (fun (T : Nat) ↦ @LE.le Real Real.instLE (ec4604_4909_1_166 (ec4604_4909_1_165 (ec4604_4909_1_96 e (Real.log (ec4604_4909_1_8 T))))) (ec4604_4909_1_89 P (ec4604_4909_1_44 (ec4604_4909_1_8 T) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))) (ec4604_4909_1_367 P e) (ec4604_4909_1_603 P e))

/-- All late-stage estimates hold at once, uniformly in the data of a stage
subject to polynomial dimension bounds. -/
theorem eventually_sizeEstimates (u v : ℕ) :
    ∀ᶠ T : ℕ in atTop, ∀ d : Stage P T,
      card d.Row ≤ T ^ u → card d.Col ≤ T ^ u → card d.D ≤ T ^ v → d.SizeEstimates := by
  filter_upwards [baseline P, supply P, eventually_ge_atTop P.σ.N,
    eventually_ge_atTop P.σ.mstar, log_budget P (1 + degree P u v * P.σ.mstar)] with
    T base supplyT hT hT' budget d hr hc hd
  refine ⟨base.1, base.2, supplyT, ?_⟩
  intro m hm hm'
  let : NeZero m := ⟨(show 0 < m from hm).ne'⟩
  rw [← Real.log_pow] at budget
  refine le_trans (add_le_add_right (mul_le_mul_of_nonneg_left
      (Real.log_le_log (Nat.cast_pos.mpr Nat.card_pos) ?_) (by norm_num)) _) budget
  rw [← Nat.cast_pow, Nat.cast_le]
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card,
    pow_add, pow_one, pow_mul]
  exact Nat.mul_le_mul (hm'.trans hT') (le_trans
    (pow_le_pow_right₀ Fintype.card_pos hm')
    (Nat.pow_le_pow_left (size_index P hT d hr hc hd) _))

end OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_IntegralStackSizes
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Integral sizes of the stacks

At each label we bound the transport coefficients and the probe or probe
difference. The archimedean saving relative to the finite gain modulus
persists for the first target probe stack `C`.
-/

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.Stage

open Real (exp log)

variable {P : ProbeParameters} {T : ℕ} (d : Stage P T)

local notation "h" => ((T : ℝ) * P.H)

lemma coeff_size (i) {e : ℝ}
    (hR : ∀ j y x, |(d.R i j y x : ℝ)| ≤ exp (e / P.σ.n))
    (y x) :
    |(d.coeff i y x : ℝ)| ≤ exp e := by
  rw [coeff, Int.cast_prod, Finset.abs_prod]
  refine (Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun j _ => hR j _ _)).trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr P.σ.n_pos.ne')]

lemma diff_size (i) {e : ℝ}
    (hp : ∀ a r c, |(d.probe i a r c : ℝ)| ≤ exp e)
    (r c) :
    |(d.diff i r c : ℝ)| ≤ exp (1 + e) := by
  rw [diff, Matrix.sub_apply, Int.cast_sub, Real.exp_add]
  refine (abs_sub ..).trans ((add_le_add (hp false _ _) (hp true _ _)).trans ?_)
  rw [← two_mul, ← one_add_one_eq_two]
  exact mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (Real.exp_pos _).le

lemma spike_size {z : Matrix d.Row d.Col ℤ} {e b : ℝ}
    (hz : ∀ r c, |(z r c : ℝ)| ≤ exp e)
    (hb : P.σ.zeta * h / 4 + e ≤ b) :
    ∀ x, |(d.stack (d.spike z) x : ℝ)| ≤ exp b := by
  rintro ⟨⟨a, x, ⟨i, u, y, c⟩, w⟩, r⟩
  rw [stack_apply]
  split
  · rw [spike]
    split
    · subst i
      exact mul_size (d.coeff_size _ d.small_R y x) (hz r c) hb
    · simpa using (Real.exp_pos b).le
  · simpa using (Real.exp_pos b).le

variable {d}

lemma spike_budget (ht : d.SizeEstimates) :
    P.σ.zeta * h / 4 + (1 + 3 * T * P.H) ≤ 4 * h := by
  have hh : 0 ≤ h := le_trans (by norm_num) ht.height
  linarith only [ht.height, mul_le_mul_of_nonneg_right P.σ.zeta_le_one hh]

section

lemma U_size (ht : d.SizeEstimates) :
    ∀ x, |(d.U x : ℝ)| ≤ exp (3 * helperHeight P T) := by
  rintro ⟨⟨a, x, ⟨i, u, y, c⟩, w⟩, r⟩
  rw [U, stack_apply]
  split
  · rw [helpers]
    split
    · simpa using (Real.exp_pos (3 * helperHeight P T)).le
    · next hi =>
        have hp : ∀ l r c, |(d.probe i l r c : ℝ)| ≤ exp (helperHeight P T) := by
          simpa only [helperHeight, mul_assoc] using d.tiny i hi
        exact mul_size (d.coeff_size i (d.tiny_R i hi) y x (e := helperHeight P T))
          (d.diff_size i hp r c) (by linarith only [ht.floor])
  · simpa using (Real.exp_pos (3 * helperHeight P T)).le

lemma B_size (ht : d.SizeEstimates) :
    ∀ x, |(d.B x : ℝ)| ≤ exp (4 * h) :=
  d.spike_size (d.diff_size _ d.small) (spike_budget ht)

lemma C_size (ht : d.SizeEstimates) :
    ∀ x, |(d.C x : ℝ)| ≤ exp (4 * h) :=
  d.spike_size (d.small false) (by linarith only [spike_budget ht])

/-- First probe saves against a modulus, and agrees with the difference
modulo it. Both facts survive in the stacks. -/
lemma C_gain (d : Stage P T) :
    ∃ m : ℤ, (∀ x, |(d.C x : ℝ)| ≤ exp (log |(m : ℝ)| - 3 * P.σ.zeta * h / 4)) ∧
      ∀ x, m ∣ d.C x - d.B x := by
  obtain ⟨e, m, -, he, hm, hb⟩ := d.gain
  refine ⟨m, d.spike_size he (by linarith only [hb]), ?_⟩
  rintro ⟨⟨a, x, ⟨i, u, y, c⟩, w⟩, r⟩
  rw [C, B, stack_apply, stack_apply]
  split
  · rw [← mul_sub, spike, spike]
    split
    · rw [diff, Matrix.sub_apply, sub_sub_cancel]
      exact dvd_mul_of_dvd_right (hm _ _) _
    · simp
  · simp

end

end OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.Stage
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_CongruenceCostBound
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.instCompactSpacePoints _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instT2Space _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.Place.map_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_map _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Upper bound for the price of a marked tensor

We bound the price of `m - 1` copies of the helper stack `U` with the target
stack `C` inserted in a marked position, for every `m` up to `mstar`.

First, a local pullback puts one helper block at the target index. Transfer
along the simulation congruences replaces this block by the target difference
`B`. A second transfer, using the gain modulus, replaces `B` by `C`.
Together the transfers add at most `markingCost` to the price of `m` copies
of `U`.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.Stage

open OAI.NumberTheory.ABC Cost OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor

variable {P : ProbeParameters} {T : ℕ} (d : Stage P T)
variable {K : Type} [Field K]

local notation "up" => Int.castRingHom K

/-- Substitute helper label `i` at target tag; read target label
(a zero block of the helper stack) everywhere else. Controlled by `bit`:
the identity instead if it is false. -/
def shift (i : Helper P) (bit : Bool) : d.Index → d.Index :=
  fun ((a, x, (j, u, y, c), b), r) =>
    ((a, x, ((if bit then (if j = P.star then i.val else P.star) else j), u, y, c), b), r)

lemma cheap (H : ColdPrice K) (m : ℕ) (i : Helper P) :
    H.val (wave d.layout P.σ.scene.M m)
        (markedTensor m (up ∘ d.U) (up ∘ (d.U ∘ d.shift i true))) ≤
      m • H.val d.layout (up ∘ d.U) := by
  refine markedTensor_pull H m _ _ (fun (bit, z) => d.shift i bit z)
    ?_ (fun _ => rfl) (fun _ => rfl)
  -- only the M-leg changes, according to the bit at M
  rintro s ⟨b, ⟨a, x, m₁, t⟩, r⟩ ⟨b', ⟨a', x', m₂, t'⟩, r'⟩
    ⟨hb, ⟨ha, hx, hm, ht⟩, hr⟩
  refine ⟨⟨ha, hx, fun e => ?_, ht⟩, hr⟩
  obtain rfl : b = b' := hb e
  obtain rfl : m₁ = m₂ := hm e
  rfl

/-- Retagged helper block reproduces the target difference modulo
the simulation modulus. -/
lemma congruent (i : Helper P) :
    ∀ z, modulus P T i ∣ d.B z - d.U (d.shift i true z) := by
  rintro ⟨⟨a, x, ⟨j, u, y, c⟩, b⟩, r⟩
  simp only [shift, ↓reduceIte, B, U, stack_apply]
  split
  · rw [spike, helpers]
    split
    · subst j
      rw [ite_eq_right i.2, modulus, ← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
        Int.cast_sub, sub_eq_zero, Int.cast_mul, Int.cast_mul]
      congr 1
      · rw [coeff, coeff, Int.cast_prod, Int.cast_prod]
        exact Finset.prod_congr rfl fun j _ =>
          Matrix.ext_iff.mpr (d.sim_R _ i.2 j).symm (y j) (x j)
      · symm
        rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]
        exact d.sim _ i.2 r c
    · simp
  · simp

variable {d} [NumberField K]

/-- Price bound with a marked target position. -/
theorem markedTensor_bound (ht : d.SizeEstimates) {H : ColdPrice K} (menu : HeightPrice.Menu H)
    (m : ℕ) (hm : 1 ≤ m) (hm' : m ≤ P.σ.mstar) :
    H.val (wave d.layout P.σ.scene.M m) (markedTensor m (up ∘ d.U) (up ∘ d.C)) ≤
      m • H.val d.layout (up ∘ d.U) + ↑(markingCost P.σ) := by
  let fee := (Flat.width P.σ.scene.sites + 1) * 300 / (2 * P.σ.zeta)
  have hh : 0 ≤ T * P.H := le_trans (by norm_num) ht.height
  have he : 0 ≤ 3 * helperHeight P T := by linarith only [ht.floor]
  have step {I : Type} [Fintype I] [Nonempty I] (ds : I → ℤ) :=
    transfer_markedTensor menu d.layout_supp P.σ.scene.M_mem
      P.σ.zeta_pos (zeta_small P) hh (ht.size m hm hm')
      d.U he (U_size ht) (helperHeight_small P T hm') ds

  -- Helper blocks → B, using the simulation primes.
  have first : H.val (wave d.layout P.σ.scene.M m) (markedTensor m (up ∘ d.U) (up ∘ d.B)) ≤
      m • H.val d.layout (up ∘ d.U) + ↑fee := by
    have := helper_nonempty P
    refine step (modulus P T) (pairwise_modulus P T) d.B
      (fun i => d.U ∘ d.shift i true) (B_size ht) ?_ d.congruent (d.cheap H m)
    intro x
    refine (B_size ht x).trans (Real.exp_le_exp.mpr ?_)
    linarith only [ht.supply, mul_le_mul_of_nonneg_right P.σ.zeta_le_one hh, hh]

  -- B → C, using the gain modulus.
  obtain ⟨g, hgain, hcongr⟩ := d.C_gain
  refine (step (fun _ : Unit => g)
    (fun _ _ h => (h (Subsingleton.elim ..)).elim)
    d.C (fun _ => d.B) (C_size ht)
    (by rw [Fintype.prod_unique]; exact hgain)
    (fun _ => hcongr) (fun _ => first)).trans ?_
  -- Budget fits both fees.
  rw [add_assoc, ← WithBot.coe_add]
  refine add_le_add_right (WithBot.coe_le_coe.mpr ?_) _
  unfold markingCost fee
  rw [mul_comm 2 P.σ.zeta, ← div_div, add_halves]
  exact le_add_of_nonneg_left zero_le_one

/-- In particular, if C has price bounded below then U does not vanish. -/
theorem U_val_ne_bot (ht : d.SizeEstimates) {H : ColdPrice K} (menu : HeightPrice.Menu H)
    {c : ℝ} (hc : ↑c ≤ H.val d.layout (up ∘ d.C)) :
    H.val d.layout (up ∘ d.U) ≠ ⊥ := by
  intro hu
  have low := markedTensor_bound ht menu 1 le_rfl P.σ.mstar_pos
  rw [one_smul, hu, WithBot.bot_add, le_bot_iff, H.val_eq_bot] at low
  have : up ∘ d.C = 0 := by
    funext x
    simpa [markedTensor] using congrFun low (0, fun _ => x)
  rw [H.val_eq_bot.mpr this, le_bot_iff] at hc
  exact WithBot.coe_ne_bot hc

end OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.Stage
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_DecoderTest
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.instCompactSpacePoints _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Decoder as a test

Postcompose the stage decoder by the target probe; at the target
this restores the probe. This gives us the robust identities to
express the test errors by the tail (`Restore.test_error`). Then
the same restriction and price calculation as before gives the test
with cheap errors.
-/

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.Stage.Residue

open OAI.NumberTheory.ABC Cost Restore OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ABC.Transport (red)

variable {P : ProbeParameters} {T : ℕ} {d : Stage P T}
  {p : ℕ} [Fact p.Prime] (r : d.Residue p)

local notation "down" => Int.castRingHom (ZMod p)

open scoped Kronecker in
lemma restore (e : d.PlusN) :
    ∃ D : Matrix ((Fin P.σ.n → r.B) × d.Row) ((Fin P.σ.n → r.V) × d.Row) (ZMod p),
      (∀ i, Robust P.σ.beta D r.π (fun t => r.Fplus i t (e t)) (red p (d.diff i)) 0) ∧
      Robust P.σ.beta D r.π (fun t => r.Fplus P.star t (e t))
        (red p (d.probe P.star false)) (red p (d.probe P.star false)) := by
  obtain ⟨dec, hd⟩ := r.decode e
  refine ⟨(1 ⊗ₖ red p (d.probe P.star false)) * dec, ?_, ?_⟩
  · intro i g J hJ hg
    have : red p (d.diff i) = red p (d.probe i false) - red p (d.probe i true) :=
      Matrix.map_sub down (down).map_sub _ _
    rw [this, Matrix.mul_assoc, (hd i g J hJ hg).1, Matrix.mul_zero, Matrix.kronecker_zero]
  · intro g J hJ hg
    rw [Matrix.mul_assoc, (hd P.star g J hJ hg).2 rfl, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one]

lemma isStack (p : ℕ) [Fact p.Prime] (z : d.Blocks) :
    IsStack d.minus d.plus (fun i t => red p (d.R i t))
      (fun i _ => red p (z i)) (Int.castRingHom (ZMod p) ∘ d.stack z) := by
  intro a x i j y k e h
  rw [cast_stack_apply]
  split_ifs <;> rfl

/-- A two-site test with cheap errors. -/
theorem test (R : UpperPrice (ZMod p))
    {w : ℝ} {n : ℕ} (mid : R.HasMid w n) (hw : 2 ≤ w)
    (hn : Nat.card (TailIdx P.σ.n (Fin P.σ.N) d.D r.B r.V) ≤ n) :
    HasTest R P.σ.scene.A P.σ.scene.T (Fin P.σ.n → r.B) (Fin P.σ.n → r.V) d.layout
      (down ∘ d.U) (down ∘ d.C)
      (d.referencePrice + dist P.σ.scene.A P.σ.scene.T * Real.log (Nat.card (Fin P.σ.n → r.B)) -
        P.σ.n * P.σ.S ^ 180) := by
  choose D hD using restore r
  refine ⟨feed r.Fminus, readKernel D, ?_, ?_, ?_, ?_⟩
  -- Locality of the test kernels
  · intro x y hxy
    funext p v
    unfold feed
    rw [hxy.1.1 rfl]
  · intro x y hxy
    funext q v u
    unfold readKernel
    rw [hxy.1.2.2.2 rfl, hxy.2 rfl]
  -- On the helper stack the ideal result is zero
  · have z : tmul (0 : d.Index → ZMod p) (wire (Fin P.σ.n → r.B) (ZMod p)) = 0 := by
      funext x
      simp
    rw [← sub_zero (act _ _ _), ← z]
    refine cheap_error r R mid hw hn (isStack p d.helpers)
      (IsStack.zero _ _ _) D ?_
    intro e i j
    unfold helpers
    split
    · rw [red, Matrix.map_zero (h := (down).map_zero)]
      exact Robust.zero _ _
    · exact (hD e).1 i
  -- On the singleton stack the ideal result is that same stack with a packet wire
  · have hc := isStack p (d.spike (d.probe P.star false))
    refine cheap_error r R mid hw hn hc hc D ?_
    intro e i j
    unfold spike
    split
    · next h => rw [h]; exact (hD e).2
    · rw [red, Matrix.map_zero (h := (down).map_zero)]
      exact Robust.zero _ _

end OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.Stage.Residue
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_StackBounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.instCompactSpacePoints _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instT2Space _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

-- reuse numerical loss, balanced_pi, etc.



/-!
# Stack bounds

The helper stack needs only the upper bound; some or even all of its blocks
might a priori vanish. For the target stack we obtain the lower bound as in
the many-target obstruction. The decoded identity for a single residue gives
full column rank of the first probe.
-/

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.Stage

open OAI.NumberTheory.ABC Cost StackBound OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.MatrixApprox

variable {P : ProbeParameters} {T : ℕ} (d : Stage P T)
variable {K : Type} [Field K]

local notation "up" => Int.castRingHom K

lemma copied_stack (z : d.Blocks) :
    Copied (up ∘ d.stack z) (fun x : d.DN => d.minus ∘ x) := by
  rintro a x ⟨i, u, y, c⟩ b r
  rw [cast_stack_apply]
  split
  · rename_i h; exact fun _ => h.1
  · exact fun h => (h rfl).elim

/-- Cost just the benchmark for the helper stack. -/
theorem U_upper (H : ColdPrice K) :
    H.val d.layout (up ∘ d.U) ≤ ↑d.referencePrice :=
  (stackBound H.toPrice P.σ.scene.A P.σ.scene.L P.σ.scene.M P.σ.scene.T _ _
    (d.copied_stack d.helpers)).1

variable [CharZero K]

lemma target_block (hd : d.Decodable) :
    Block (up ∘ d.C)
      (fun x : d.DN => d.minus ∘ x) (fun y : d.DN => d.plus ∘ y)
      (piKronecker (fun j => (d.R P.star j).map up))
      ((d.probe P.star false).map up)
      (fun y c => (P.star, (), y, c)) where
  entry _ _ _ _ _ _ := by
    rw [C, cast_stack_apply, spike, ite_eq_left rfl]
    split <;> rfl
  bal_in := balanced_pi d.even_minus
  bal_out := balanced_pi d.even_plus
  card_eq := rfl
  full_transport := by
    refine drop_dec (IsUnit.exists_left_inv (isUnit_piKronecker fun j => ?_))
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    change ((up).mapMatrix _).det ≠ 0
    rw [← RingHom.map_det, Int.coe_castRingHom]
    exact Int.cast_ne_zero.mpr (d.det_ne j)
  full_probe := d.probe_inv hd

/-- The singleton stack costs nearly the benchmark. -/
theorem C_lower (H : ColdPrice K) (hd : d.Decodable) :
    ↑(d.referencePrice - 3 * P.σ.n * P.σ.S ^ 120 : ℝ) ≤ H.val d.layout (up ∘ d.C) := by
  refine le_trans ?_ ((stackBound H.toPrice
    P.σ.scene.A P.σ.scene.L P.σ.scene.M P.σ.scene.T _ _
    (d.copied_stack (d.spike (d.probe P.star false)))).2
      (mirror P.σ.scene) (d.target_block hd))
  refine WithBot.coe_le_coe.mpr (sub_le_sub_left ?_ _)
  apply loss P.σ.hS P.σ.S_gt_one.le P.σ.scene rfl
  · positivity
  · exact log_card d.size_minus
  · exact log_card d.size_plus
  · simp only [Nat.card_eq_fintype_card]
    exact sub_le_iff_le_add.mpr d.aspect

end OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.Stage
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_CostContradiction
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Incompatibility of decoding and height saving

Choose a prime that admits both residue data for the stage and price recovery
on the focus tensor. Activation of the decoder test gives an inequality that
contradicts the bounds on the prices of the stacks and the marked tensor.
-/

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost

open OAI.NumberTheory.ABC Cost OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor NumberField Filter

namespace Stage

variable {P : ProbeParameters} {T : ℕ} {d : Stage P T}

/-- Choose a residue suitable for activation at a prescribed focus tensor. -/
theorem select_residue (hd : d.Decodable)
    {H : ColdPrice ℚ} (hH : Recovery H) (w : ℝ)
    {X : Type} [Finite X] (L : Layout Plane X) (F : X → 𝓞 ℚ) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (r : d.Residue p)
      (red : 𝓞 ℚ →+* ZMod p) (R : UpperPrice (ZMod p)) (b : ℕ),
      R.Recovers w b H red L F ∧
      Nat.card X * Nat.card (Fin P.σ.n → r.B) ^ 2 ≤ b ∧
      Nat.card (TailIdx P.σ.n (Fin P.σ.N) d.D r.B r.V) ≤ b := by
  obtain ⟨e, he⟩ := hd
  let c := P.σ.N * (Nat.card d.D ^ P.σ.n)^2
  obtain ⟨p, ⟨hp, r, hr⟩, recov, hx, hc⟩ :=
    (he.and_eventually ((hH L F w (1 + e * P.σ.n * 2)).and
      ((eventually_ge_atTop (Nat.card X)).and (eventually_ge_atTop c)))).exists
  let red : 𝓞 ℚ →+* ZMod p := (Int.castRingHom _).comp Rat.ringOfIntegersEquiv.toRingHom
  obtain ⟨R, hR⟩ := recov red
  have hv : Nat.card r.V ≤ p ^ e := by rwa [Nat.card_eq_fintype_card]
  have hb : Nat.card r.B ≤ p ^ e := by
    rw [Nat.card_eq_fintype_card]
    refine le_trans ?_ hr
    obtain ⟨a⟩ := (inferInstance : Nonempty d.Minus)
    rw [← Matrix.rank_one (R := ZMod p), ← r.proj_minus a]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)
  refine ⟨p, hp, r, red, R, _, hR, ?_, ?_⟩
  · simpa only [Nat.card_fun, Nat.card_fin, pow_add, pow_one, pow_mul] using
      Nat.mul_le_mul hx (Nat.pow_le_pow_left (Nat.pow_le_pow_left hb P.σ.n) 2)
  · calc
      _ = c * (Nat.card r.B ^ P.σ.n * Nat.card r.V ^ P.σ.n) := by
        simp only [TailIdx, Nat.card_prod, Nat.card_fun, Nat.card_fin, c, pow_two]
        ac_rfl
      _ ≤ p * ((p ^ e)^P.σ.n * (p ^ e)^P.σ.n) :=
        Nat.mul_le_mul hc (Nat.mul_le_mul (Nat.pow_le_pow_left hb _) (Nat.pow_le_pow_left hv _))
      _ = _ := by simp only [pow_add, pow_one, pow_mul, pow_two]

end Stage

end OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ObstructionOfNetworks
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0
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

def y (i : Fin P.σ.N) (j : Fin P.σ.n) : ℤ := ∑ x, A j x * w.z i x

@[reducible] noncomputable def ec91635_4282_1_6 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P)

@[reducible] noncomputable def ec91635_4282_1_8 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)

@[reducible] noncomputable def ec91635_4282_1_11 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec91635_4282_1_8 P)

@[reducible] noncomputable def ec91635_4282_1_13 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P)

@[reducible] noncomputable def ec91635_4282_1_14 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

@[reducible] noncomputable def ec91635_4282_1_16 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec91635_4282_1_11 P)

@[reducible] noncomputable def ec91635_4282_1_18 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @Inv.inv.{0} Real Real.instInv (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P)

@[reducible] noncomputable def ec91635_4282_1_19 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_4282_1_6 P)

@[reducible] noncomputable def ec91635_4282_1_24 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec91635_4282_1_16 P)

@[reducible] noncomputable def ec91635_4282_1_25 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_4282_1_11 P)

@[reducible] noncomputable def ec91635_4282_1_29 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P))

@[reducible] noncomputable def ec91635_4282_1_33 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec91635_4282_1_29 P)

@[reducible] noncomputable def ec91635_4282_1_34 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_4282_1_18 P)

@[reducible] noncomputable def ec91635_4282_1_37 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_4282_1_16 P)

@[reducible] noncomputable def ec91635_4282_1_40 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_4282_1_24 P)

@[reducible] noncomputable def ec91635_4282_1_41 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec91635_4282_1_33 P)

@[reducible] noncomputable def ec91635_4282_1_46 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_4282_1_33 P)

@[reducible] noncomputable def ec91635_4282_1_47 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_4282_1_41 P)

@[reducible] noncomputable def ec91635_4282_1_50 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_32 (ec91635_4282_1_18 P)

@[reducible] noncomputable def ec91635_4282_1_52 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_50 P (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

@[reducible] noncomputable def ec91635_4282_1_55 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_4282_1_52 P)

@[reducible] noncomputable def ec91635_4282_1_56 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec91635_4282_1_52 P)

@[reducible] noncomputable def ec91635_4282_1_57 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec91635_4282_1_52 P)

@[reducible] noncomputable def ec91635_4282_1_59 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_50 P ec91635_4282_1_23

@[reducible] noncomputable def ec91635_4282_1_66 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3169126500783440103298247262604093554704) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_9) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_9 (ec91635_4282_1_25 P) ec91635_4282_1_48

@[reducible] noncomputable def ec91635_4282_1_67 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_65

@[reducible] noncomputable def ec91635_4282_1_68 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_67

@[reducible] noncomputable def ec91635_4282_1_69 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_68

@[reducible] noncomputable def ec91635_4282_1_70 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_32 ec91635_4282_1_63 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

@[reducible] noncomputable def ec91635_4282_1_71 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_32 ec91635_4282_1_64 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

@[reducible] noncomputable def ec91635_4282_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_69

@[reducible] noncomputable def ec91635_4282_1_75 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_72

@[reducible] noncomputable def ec91635_4282_1_76 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_75

@[reducible] noncomputable def ec91635_4282_1_77 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_32 (ec91635_4282_1_70 P)

@[reducible] noncomputable def ec91635_4282_1_78 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_76

@[reducible] noncomputable def ec91635_4282_1_79 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_32 (ec91635_4282_1_71 P)

@[reducible] noncomputable def ec91635_4282_1_81 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_78

@[reducible] noncomputable def ec91635_4282_1_82 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_44 (ec91635_4282_1_70 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P)

@[reducible] noncomputable def ec91635_4282_1_83 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_44 (ec91635_4282_1_71 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P)

@[reducible] noncomputable def ec91635_4282_1_84 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_81

@[reducible] noncomputable def ec91635_4282_1_85 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_77 P (ec91635_4282_1_18 P)

@[reducible] noncomputable def ec91635_4282_1_86 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_79 P (ec91635_4282_1_18 P)

@[reducible] noncomputable def ec91635_4282_1_87 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_77 P ec91635_4282_1_23

@[reducible] noncomputable def ec91635_4282_1_88 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_84

@[reducible] noncomputable def ec91635_4282_1_89 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_79 P ec91635_4282_1_23

@[reducible] noncomputable def ec91635_4282_1_90 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3169126500783440103298247262604093554704) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_21) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_21 (ec91635_4282_1_52 P) (ec91635_4282_1_66 P)

@[reducible] noncomputable def ec91635_4282_1_91 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_88

@[reducible] noncomputable def ec91635_4282_1_92 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_91

@[reducible] noncomputable def ec91635_4282_1_93 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_92

@[reducible] noncomputable def ec91635_4282_1_94 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_93

@[reducible] noncomputable def ec91635_4282_1_99 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec91635_4282_1_29 P) (ec91635_4282_1_82 P)

@[reducible] noncomputable def ec91635_4282_1_105 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_50 P (ec91635_4282_1_87 P)

@[reducible] noncomputable def ec91635_4282_1_106 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_79 P (ec91635_4282_1_59 P)

@[reducible] noncomputable def ec91635_4282_1_149 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3169126500783440103298247262604093554704) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_36) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_36 ec91635_4282_1_80 (ec91635_4282_1_90 P)

@[reducible] noncomputable def ec91635_4282_1_167 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3169126500783440103298247262604093554704) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_45) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_45 (ec91635_4282_1_55 P) (ec91635_4282_1_149 P)

@[reducible] noncomputable def ec91635_4282_1_177 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3169126500783440103298247262604093554704) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_49) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_49 (ec91635_4282_1_8 P) (ec91635_4282_1_167 P)

@[reducible] noncomputable def ec91635_4282_1_187 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3169126500783440103298247262604093554704) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_51) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_51 (ec91635_4282_1_24 P) (ec91635_4282_1_177 P)

@[reducible] noncomputable def ec91635_4282_1_195 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3169126500783440103298247262604093554704) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_54) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_54 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) (ec91635_4282_1_187 P)

@[reducible] noncomputable def ec91635_4282_1_205 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3169126500783440103298247262604093554704) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_58) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_58 (ec91635_4282_1_6 P) (ec91635_4282_1_195 P)

@[reducible] noncomputable def ec91635_4282_1_213 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3169126500783440103298247262604093554704) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_62) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_62 (ec91635_4282_1_29 P) (ec91635_4282_1_205 P)

@[reducible] noncomputable def ec91635_4282_1_221 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3169126500783440103298247262604093554704) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_65) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_65 (ec91635_4282_1_86 P) (ec91635_4282_1_213 P)

@[reducible] noncomputable def ec91635_4282_1_226 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3169126500783440103298247262604093554704) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_67) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_67 (ec91635_4282_1_99 P) (ec91635_4282_1_221 P)

@[reducible] noncomputable def ec91635_4282_1_227 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3169126500783440103298247262604093554704) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_68) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_68 (ec91635_4282_1_40 P) (ec91635_4282_1_226 P)

@[reducible] noncomputable def ec91635_4282_1_233 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3169126500783440103298247262604093554704) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_69) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_69 (ec91635_4282_1_16 P) (ec91635_4282_1_227 P)

@[reducible] noncomputable def ec91635_4282_1_237 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3169126500783440103298247262604093554704) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_72) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_72 (ec91635_4282_1_19 P) (ec91635_4282_1_233 P)

@[reducible] noncomputable def ec91635_4282_1_239 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3169126500783440103298247262604093554704) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_75) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_75 (ec91635_4282_1_47 P) (ec91635_4282_1_237 P)

@[reducible] noncomputable def ec91635_4282_1_240 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3169126500783440103298247262604093554704) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_76) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_76 (ec91635_4282_1_33 P) (ec91635_4282_1_239 P)

@[reducible] noncomputable def ec91635_4282_1_242 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3169126500783440103298247262604093554704) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_78) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_78 (ec91635_4282_1_34 P) (ec91635_4282_1_240 P)

@[reducible] noncomputable def ec91635_4282_1_244 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3169126500783440103298247262604093554704) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_81) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_81 (ec91635_4282_1_85 P) (ec91635_4282_1_242 P)

@[reducible] noncomputable def ec91635_4282_1_245 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3169126500783440103298247262604093554704) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_84) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_84 (ec91635_4282_1_37 P) (ec91635_4282_1_244 P)

@[reducible] noncomputable def ec91635_4282_1_246 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3169126500783440103298247262604093554704) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_88) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_88 (ec91635_4282_1_11 P) (ec91635_4282_1_245 P)

@[reducible] noncomputable def ec91635_4282_1_248 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3169126500783440103298247262604093554704) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_91) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_91 (ec91635_4282_1_46 P) (ec91635_4282_1_246 P)

@[reducible] noncomputable def ec91635_4282_1_250 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3169126500783440103298247262604093554704) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_92) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_92 (ec91635_4282_1_13 P) (ec91635_4282_1_248 P)

@[reducible] noncomputable def ec91635_4282_1_251 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3169126500783440103298247262604093554704) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_93) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_93 (ec91635_4282_1_14 P) (ec91635_4282_1_250 P)

@[reducible] noncomputable def ec91635_4282_1_253 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_94 (ec91635_4282_1_251 P)

@[reducible] noncomputable def ec91635_4426_1_4 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)

@[reducible] noncomputable def ec91635_4426_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000002640) (nat_lit 1)

@[reducible] noncomputable def ec91635_4426_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) (nat_lit 1)

@[reducible] noncomputable def ec91635_4426_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4897824) (nat_lit 1)

@[reducible] noncomputable def ec91635_4426_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)

@[reducible] noncomputable def ec91635_4426_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525818691184606042048) (nat_lit 1)

@[reducible] noncomputable def ec91635_4426_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 278755061452046277553586470688294823917795200) (nat_lit 1)

@[reducible] noncomputable def ec91635_4426_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

@[reducible] noncomputable def ec91635_4426_1_29 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P)

@[reducible] noncomputable def ec91635_4426_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75407026172770413035079308209041454827065068762164) (nat_lit 1)

@[reducible] noncomputable def ec91635_4426_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8167000173667900) (nat_lit 1)

@[reducible] noncomputable def ec91635_4426_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) (nat_lit 1)

@[reducible] noncomputable def ec91635_4426_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)

@[reducible] noncomputable def ec91635_4426_1_37 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)

@[reducible] noncomputable def ec91635_4426_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5949480) (nat_lit 1)

@[reducible] noncomputable def ec91635_4426_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) (nat_lit 1)

@[reducible] noncomputable def ec91635_4426_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 408038988) (nat_lit 1)

@[reducible] noncomputable def ec91635_4426_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec91635_4426_1_54 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

@[reducible] noncomputable def ec91635_4426_1_56 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec91635_4426_1_37 P)

@[reducible] noncomputable def ec91635_4426_1_66 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000002640) ec91635_4426_1_11

@[reducible] noncomputable def ec91635_4426_1_67 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 408038988) ec91635_4426_1_45

@[reducible] noncomputable def ec91635_4426_1_68 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_30

@[reducible] noncomputable def ec91635_4426_1_69 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_23

@[reducible] noncomputable def ec91635_4426_1_70 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec91635_4426_1_32

@[reducible] noncomputable def ec91635_4426_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8167000173667900) ec91635_4426_1_31

@[reducible] noncomputable def ec91635_4426_1_73 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_4426_1_37 P)

@[reducible] noncomputable def ec91635_4426_1_74 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec91635_4426_1_36

@[reducible] noncomputable def ec91635_4426_1_77 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec91635_4426_1_12 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec91635_4426_1_12) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) ec91635_4426_1_12

@[reducible] noncomputable def ec91635_4426_1_78 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4897824) ec91635_4426_1_16

@[reducible] noncomputable def ec91635_4426_1_80 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec91635_4426_1_37 P)

@[reducible] noncomputable def ec91635_4426_1_82 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec91635_4426_1_42

@[reducible] noncomputable def ec91635_4426_1_83 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec91635_4426_1_47

@[reducible] noncomputable def ec91635_4426_1_84 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_27

@[reducible] noncomputable def ec91635_4426_1_85 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec91635_4426_1_22

@[reducible] noncomputable def ec91635_4426_1_86 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5949480) ec91635_4426_1_39

@[reducible] noncomputable def ec91635_4426_1_87 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec91635_4426_1_12

@[reducible] noncomputable def ec91635_4426_1_88 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec91635_4426_1_28

@[reducible] noncomputable def ec91635_4426_1_89 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_4426_1_29 P)

@[reducible] noncomputable def ec91635_4426_1_90 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec91635_4426_1_56 P)

@[reducible] noncomputable def ec91635_4426_1_98 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec91635_4426_1_90 P)

@[reducible] noncomputable def ec91635_4426_1_103 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_4426_1_56 P)

@[reducible] noncomputable def ec91635_4426_1_105 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @Nat.cast.{0} Real Real.instNatCast (ec91635_4426_1_4 P)

@[reducible] noncomputable def ec91635_4426_1_114 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5949480) ec91635_4426_1_86

@[reducible] noncomputable def ec91635_4426_1_115 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec91635_4426_1_85

@[reducible] noncomputable def ec91635_4426_1_116 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_4426_1_90 P)

@[reducible] noncomputable def ec91635_4426_1_117 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4897824) ec91635_4426_1_78

@[reducible] noncomputable def ec91635_4426_1_118 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec91635_4426_1_73 P)

@[reducible] noncomputable def ec91635_4426_1_119 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec91635_4426_1_105 P)

@[reducible] noncomputable def ec91635_4426_1_121 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4426_1_105 P)

@[reducible] noncomputable def ec91635_4426_1_122 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec91635_4426_1_74

@[reducible] noncomputable def ec91635_4426_1_123 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_69

@[reducible] noncomputable def ec91635_4426_1_124 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) (ec91635_4426_1_73 P)

@[reducible] noncomputable def ec91635_4426_1_125 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91635_4426_1_73 P)

@[reducible] noncomputable def ec91635_4426_1_130 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 408038988) ec91635_4426_1_67

@[reducible] noncomputable def ec91635_4426_1_132 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000002640) ec91635_4426_1_66

@[reducible] noncomputable def ec91635_4426_1_133 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec91635_4426_1_82

@[reducible] noncomputable def ec91635_4426_1_134 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8167000173667900) ec91635_4426_1_72

@[reducible] noncomputable def ec91635_4426_1_135 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec91635_4426_1_70

@[reducible] noncomputable def ec91635_4426_1_136 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec91635_4426_1_87 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec91635_4426_1_87) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) ec91635_4426_1_87

@[reducible] noncomputable def ec91635_4426_1_137 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_84

@[reducible] noncomputable def ec91635_4426_1_138 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec91635_4426_1_87

@[reducible] noncomputable def ec91635_4426_1_139 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91635_4426_1_89 P)

@[reducible] noncomputable def ec91635_4426_1_140 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_68

@[reducible] noncomputable def ec91635_4426_1_151 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_4426_1_105 P)

@[reducible] noncomputable def ec91635_4426_1_153 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_4426_1_98 P)

@[reducible] noncomputable def ec91635_4426_1_163 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec91635_4426_1_119 P)

@[reducible] noncomputable def ec91635_4426_1_170 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_4426_1_119 P)

@[reducible] noncomputable def ec91635_4426_1_171 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec91635_4426_1_138 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec91635_4426_1_138

@[reducible] noncomputable def ec91635_4426_1_172 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_120 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

@[reducible] noncomputable def ec91635_4426_1_177 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) (nat_lit 1) ec91635_4426_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920))

@[reducible] noncomputable def ec91635_4426_1_180 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_140

@[reducible] noncomputable def ec91635_4426_1_182 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec91635_4426_1_135

@[reducible] noncomputable def ec91635_4426_1_183 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8167000173667900) ec91635_4426_1_134

@[reducible] noncomputable def ec91635_4426_1_184 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000002640) ec91635_4426_1_132

@[reducible] noncomputable def ec91635_4426_1_189 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91635_4426_1_116 P)

@[reducible] noncomputable def ec91635_4426_1_191 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 408038988) ec91635_4426_1_130

@[reducible] noncomputable def ec91635_4426_1_194 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 408038988) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 408038988) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 408038988) (nat_lit 1) ec91635_4426_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 408038988))

@[reducible] noncomputable def ec91635_4426_1_196 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5949480) ec91635_4426_1_114

@[reducible] noncomputable def ec91635_4426_1_197 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_123

@[reducible] noncomputable def ec91635_4426_1_204 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) (nat_lit 1) ec91635_4426_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000))

@[reducible] noncomputable def ec91635_4426_1_206 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_137

@[reducible] noncomputable def ec91635_4426_1_210 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91635_4426_1_153 P)

@[reducible] noncomputable def ec91635_4426_1_211 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_4426_1_163 P)

@[reducible] noncomputable def ec91635_4426_1_215 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec91635_4426_1_97 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

@[reducible] noncomputable def ec91635_4426_1_218 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8167000173667900) ec91635_4426_1_183

@[reducible] noncomputable def ec91635_4426_1_219 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec91635_4426_1_97 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec91635_4426_1_225 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) (nat_lit 1) ec91635_4426_1_97 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076))

@[reducible] noncomputable def ec91635_4426_1_227 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1038459371706965525818691184606042048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525818691184606042048) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1038459371706965525818691184606042048) (nat_lit 1) ec91635_4426_1_97 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1038459371706965525818691184606042048))

@[reducible] noncomputable def ec91635_4426_1_230 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) (nat_lit 1) ec91635_4426_1_97 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944))

@[reducible] noncomputable def ec91635_4426_1_233 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 408038988) ec91635_4426_1_191

@[reducible] noncomputable def ec91635_4426_1_234 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_180

@[reducible] noncomputable def ec91635_4426_1_235 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_206

@[reducible] noncomputable def ec91635_4426_1_243 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8167000173667900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8167000173667900) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8167000173667900) (nat_lit 1) ec91635_4426_1_97 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8167000173667900))

@[reducible] noncomputable def ec91635_4426_1_244 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400000002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000002640) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400000002640) (nat_lit 1) ec91635_4426_1_97 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 400000002640))

@[reducible] noncomputable def ec91635_4426_1_246 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 278755061452046277553586470688294823917795200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 278755061452046277553586470688294823917795200) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 278755061452046277553586470688294823917795200) (nat_lit 1) ec91635_4426_1_97 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 278755061452046277553586470688294823917795200))

@[reducible] noncomputable def ec91635_4426_1_247 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_197

@[reducible] noncomputable def ec91635_4426_1_249 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5949480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5949480) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5949480) (nat_lit 1) ec91635_4426_1_97 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5949480))

@[reducible] noncomputable def ec91635_4426_1_251 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4897824) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4897824) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4897824) (nat_lit 1) ec91635_4426_1_97 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4897824))

@[reducible] noncomputable def ec91635_4426_1_253 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) (nat_lit 1) ec91635_4426_1_97 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508))

@[reducible] noncomputable def ec91635_4426_1_254 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4426_1_37 P) ec91635_4426_1_148

@[reducible] noncomputable def ec91635_4426_1_257 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4426_1_29 P) ec91635_4426_1_148

@[reducible] noncomputable def ec91635_4426_1_266 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 408038988) ec91635_4426_1_233

@[reducible] noncomputable def ec91635_4426_1_267 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8167000173667900) ec91635_4426_1_218

@[reducible] noncomputable def ec91635_4426_1_274 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_234

@[reducible] noncomputable def ec91635_4426_1_286 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_235

@[reducible] noncomputable def ec91635_4426_1_289 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_247

@[reducible] noncomputable def ec91635_4426_1_295 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4426_1_90 P) ec91635_4426_1_148

@[reducible] noncomputable def ec91635_4426_1_300 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_286

@[reducible] noncomputable def ec91635_4426_1_305 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_274

@[reducible] noncomputable def ec91635_4426_1_306 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_289

@[reducible] noncomputable def ec91635_4426_1_311 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8167000173667900) ec91635_4426_1_267

@[reducible] noncomputable def ec91635_4426_1_314 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4426_1_98 P) ec91635_4426_1_148

@[reducible] noncomputable def ec91635_4426_1_318 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 408038988) ec91635_4426_1_266

@[reducible] noncomputable def ec91635_4426_1_321 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_172 P ec91635_4426_1_97

@[reducible] noncomputable def ec91635_4426_1_326 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_300

@[reducible] noncomputable def ec91635_4426_1_331 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_306

@[reducible] noncomputable def ec91635_4426_1_334 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_305

@[reducible] noncomputable def ec91635_4426_1_339 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 408038988) ec91635_4426_1_318

@[reducible] noncomputable def ec91635_4426_1_345 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_326

@[reducible] noncomputable def ec91635_4426_1_353 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 408038988) ec91635_4426_1_339

@[reducible] noncomputable def ec91635_4426_1_356 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_334

@[reducible] noncomputable def ec91635_4426_1_358 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_331

@[reducible] noncomputable def ec91635_4426_1_359 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec91635_4426_1_22) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec91635_4426_1_22 ec91635_4426_1_59 ec91635_4426_1_230

@[reducible] noncomputable def ec91635_4426_1_360 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec91635_4426_1_32) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) ec91635_4426_1_32 ec91635_4426_1_97 ec91635_4426_1_204

@[reducible] noncomputable def ec91635_4426_1_361 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 408038988) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 408038988) ec91635_4426_1_45) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 408038988) ec91635_4426_1_45 ec91635_4426_1_97 ec91635_4426_1_194

@[reducible] noncomputable def ec91635_4426_1_364 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_256 (ec91635_4426_1_37 P) ec91635_4426_1_76

@[reducible] noncomputable def ec91635_4426_1_365 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec91635_4426_1_42) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) ec91635_4426_1_42 ec91635_4426_1_97 ec91635_4426_1_177

@[reducible] noncomputable def ec91635_4426_1_369 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_345

@[reducible] noncomputable def ec91635_4426_1_370 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec91635_4426_1_12) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_77 (ec91635_4426_1_73 P) ec91635_4426_1_253

@[reducible] noncomputable def ec91635_4426_1_374 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_356

@[reducible] noncomputable def ec91635_4426_1_376 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_358

@[reducible] noncomputable def ec91635_4426_1_381 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec91635_4426_1_364 P)

@[reducible] noncomputable def ec91635_4426_1_382 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_4426_1_364 P)

@[reducible] noncomputable def ec91635_4426_1_387 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_376

@[reducible] noncomputable def ec91635_4426_1_390 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_369

@[reducible] noncomputable def ec91635_4426_1_395 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_374

@[reducible] noncomputable def ec91635_4426_1_398 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400000002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000002640) ec91635_4426_1_11) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400000002640) ec91635_4426_1_11 ec91635_4426_1_152 ec91635_4426_1_244

@[reducible] noncomputable def ec91635_4426_1_399 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5949480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5949480) ec91635_4426_1_39) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5949480) ec91635_4426_1_39 ec91635_4426_1_152 ec91635_4426_1_249

@[reducible] noncomputable def ec91635_4426_1_400 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) (ec91635_4426_1_382 P)

@[reducible] noncomputable def ec91635_4426_1_407 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_395

@[reducible] noncomputable def ec91635_4426_1_409 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_390

@[reducible] noncomputable def ec91635_4426_1_412 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_387

@[reducible] noncomputable def ec91635_4426_1_415 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_407

@[reducible] noncomputable def ec91635_4426_1_416 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_412

@[reducible] noncomputable def ec91635_4426_1_426 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_409

@[reducible] noncomputable def ec91635_4426_1_434 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_415

@[reducible] noncomputable def ec91635_4426_1_440 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_426

@[reducible] noncomputable def ec91635_4426_1_441 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_416

@[reducible] noncomputable def ec91635_4426_1_446 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4426_1_73 P) ec91635_4426_1_393

@[reducible] noncomputable def ec91635_4426_1_452 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_434

@[reducible] noncomputable def ec91635_4426_1_453 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec91635_4426_1_70) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) ec91635_4426_1_70 ec91635_4426_1_58 ec91635_4426_1_360

@[reducible] noncomputable def ec91635_4426_1_455 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec91635_4426_1_82) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) ec91635_4426_1_82 ec91635_4426_1_59 ec91635_4426_1_365

@[reducible] noncomputable def ec91635_4426_1_458 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_440

@[reducible] noncomputable def ec91635_4426_1_460 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4426_1_151 P) (ec91635_4426_1_382 P)

@[reducible] noncomputable def ec91635_4426_1_462 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_441

@[reducible] noncomputable def ec91635_4426_1_468 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_452

@[reducible] noncomputable def ec91635_4426_1_469 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_458

@[reducible] noncomputable def ec91635_4426_1_470 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_462

@[reducible] noncomputable def ec91635_4426_1_471 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_120 (ec91635_4426_1_105 P) (ec91635_4426_1_364 P)

@[reducible] noncomputable def ec91635_4426_1_478 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_4426_1_471 P)

@[reducible] noncomputable def ec91635_4426_1_479 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_468

@[reducible] noncomputable def ec91635_4426_1_481 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 388) (ec91635_4426_1_471 P)

@[reducible] noncomputable def ec91635_4426_1_482 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_469

@[reducible] noncomputable def ec91635_4426_1_483 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_470

@[reducible] noncomputable def ec91635_4426_1_486 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_4426_1_481 P)

@[reducible] noncomputable def ec91635_4426_1_489 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 390) (ec91635_4426_1_471 P))

@[reducible] noncomputable def ec91635_4426_1_491 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec91635_4426_1_36) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec91635_4426_1_36 ec91635_4426_1_371 ec91635_4426_1_225

@[reducible] noncomputable def ec91635_4426_1_493 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_479

@[reducible] noncomputable def ec91635_4426_1_494 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_482

@[reducible] noncomputable def ec91635_4426_1_495 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 278755061452046277553586470688294823917795200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_27) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_27 ec91635_4426_1_371 ec91635_4426_1_246

@[reducible] noncomputable def ec91635_4426_1_496 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_483

@[reducible] noncomputable def ec91635_4426_1_497 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8167000173667900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8167000173667900) ec91635_4426_1_31) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8167000173667900) ec91635_4426_1_31 ec91635_4426_1_371 ec91635_4426_1_243

@[reducible] noncomputable def ec91635_4426_1_498 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec91635_4426_1_47) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec91635_4426_1_47 ec91635_4426_1_371 ec91635_4426_1_219

@[reducible] noncomputable def ec91635_4426_1_500 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4897824) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4897824) ec91635_4426_1_16) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4897824) ec91635_4426_1_16 (ec91635_4426_1_382 P) ec91635_4426_1_251

@[reducible] noncomputable def ec91635_4426_1_502 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 75407026172770413035079308209041454827065068762164) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75407026172770413035079308209041454827065068762164) (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 75407026172770413035079308209041454827065068762164) (nat_lit 1) (ec91635_4426_1_471 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 75407026172770413035079308209041454827065068762164))

@[reducible] noncomputable def ec91635_4426_1_504 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_496

@[reducible] noncomputable def ec91635_4426_1_506 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_494

@[reducible] noncomputable def ec91635_4426_1_511 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec91635_4426_1_133 ec91635_4426_1_455

@[reducible] noncomputable def ec91635_4426_1_516 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_506

@[reducible] noncomputable def ec91635_4426_1_520 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_504

@[reducible] noncomputable def ec91635_4426_1_521 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_516

@[reducible] noncomputable def ec91635_4426_1_522 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_520

@[reducible] noncomputable def ec91635_4426_1_527 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec91635_4426_1_135) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) ec91635_4426_1_135 ec91635_4426_1_62 ec91635_4426_1_453

@[reducible] noncomputable def ec91635_4426_1_528 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec91635_4426_1_83 ec91635_4426_1_498

@[reducible] noncomputable def ec91635_4426_1_532 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_522

@[reducible] noncomputable def ec91635_4426_1_533 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_521

@[reducible] noncomputable def ec91635_4426_1_537 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4426_1_382 P) ec91635_4426_1_393

@[reducible] noncomputable def ec91635_4426_1_539 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 278755061452046277553586470688294823917795200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_84) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_84 (ec91635_4426_1_37 P) ec91635_4426_1_495

@[reducible] noncomputable def ec91635_4426_1_542 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_533

@[reducible] noncomputable def ec91635_4426_1_545 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec91635_4426_1_85) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec91635_4426_1_85 ec91635_4426_1_371 ec91635_4426_1_359

@[reducible] noncomputable def ec91635_4426_1_546 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec91635_4426_1_74) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec91635_4426_1_74 ec91635_4426_1_62 ec91635_4426_1_491

@[reducible] noncomputable def ec91635_4426_1_548 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 408038988) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 408038988) ec91635_4426_1_67) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 408038988) ec91635_4426_1_67 ec91635_4426_1_371 ec91635_4426_1_361

@[reducible] noncomputable def ec91635_4426_1_549 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_542

@[reducible] noncomputable def ec91635_4426_1_553 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1038459371706965525818691184606042048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_23) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_23 (ec91635_4426_1_471 P) ec91635_4426_1_227

@[reducible] noncomputable def ec91635_4426_1_554 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 75407026172770413035079308209041454827065068762164) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_30) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_30 ec91635_4426_1_97 (ec91635_4426_1_502 P)

@[reducible] noncomputable def ec91635_4426_1_559 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4897824) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4897824) ec91635_4426_1_78) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4897824) ec91635_4426_1_78 (ec91635_4426_1_73 P) (ec91635_4426_1_500 P)

@[reducible] noncomputable def ec91635_4426_1_561 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_549

@[reducible] noncomputable def ec91635_4426_1_571 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec91635_4426_1_28) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec91635_4426_1_28 ec91635_4426_1_487 ec91635_4426_1_215

@[reducible] noncomputable def ec91635_4426_1_572 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5949480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5949480) ec91635_4426_1_86) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5949480) ec91635_4426_1_86 ec91635_4426_1_371 ec91635_4426_1_399

@[reducible] noncomputable def ec91635_4426_1_573 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400000002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000002640) ec91635_4426_1_66) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400000002640) ec91635_4426_1_66 ec91635_4426_1_371 ec91635_4426_1_398

@[reducible] noncomputable def ec91635_4426_1_592 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec91635_4426_1_12) :=
  ec91635_4426_1_77 ec91635_4426_1_499 ec91635_4426_1_253

@[reducible] noncomputable def ec91635_4426_1_593 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec91635_4426_1_182 ec91635_4426_1_527

@[reducible] noncomputable def ec91635_4426_1_630 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec91635_4426_1_115 ec91635_4426_1_545

@[reducible] noncomputable def ec91635_4426_1_634 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec91635_4426_1_122 ec91635_4426_1_546

@[reducible] noncomputable def ec91635_4426_1_648 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec91635_4426_1_88 ec91635_4426_1_571

@[reducible] noncomputable def ec91635_4426_1_652 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4897824) ec91635_4426_1_117 (ec91635_4426_1_559 P)

@[reducible] noncomputable def ec91635_4426_1_676 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 408038988) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 408038988) ec91635_4426_1_130) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 408038988) ec91635_4426_1_130 ec91635_4426_1_59 ec91635_4426_1_548

@[reducible] noncomputable def ec91635_4426_1_684 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 278755061452046277553586470688294823917795200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_137) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_137 (ec91635_4426_1_98 P) (ec91635_4426_1_539 P)

@[reducible] noncomputable def ec91635_4426_1_685 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_120 ec91635_4426_1_380 (ec91635_4426_1_471 P)

@[reducible] noncomputable def ec91635_4426_1_686 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_120 ec91635_4426_1_383 (ec91635_4426_1_471 P)

@[reducible] noncomputable def ec91635_4426_1_690 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec91635_4426_1_686 P)

@[reducible] noncomputable def ec91635_4426_1_693 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec91635_4426_1_685 P)

@[reducible] noncomputable def ec91635_4426_1_695 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_4426_1_685 P)

@[reducible] noncomputable def ec91635_4426_1_703 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_4426_1_685 P)

@[reducible] noncomputable def ec91635_4426_1_705 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_4426_1_690 P)

@[reducible] noncomputable def ec91635_4426_1_707 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_4426_1_693 P)

@[reducible] noncomputable def ec91635_4426_1_713 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec91635_4426_1_693 P)

@[reducible] noncomputable def ec91635_4426_1_715 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec91635_4426_1_695 P)

@[reducible] noncomputable def ec91635_4426_1_716 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec91635_4426_1_87) :=
  ec91635_4426_1_136 ec91635_4426_1_58 ec91635_4426_1_592

@[reducible] noncomputable def ec91635_4426_1_718 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec91635_4426_1_87) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_136 ec91635_4426_1_499 (ec91635_4426_1_370 P)

@[reducible] noncomputable def ec91635_4426_1_725 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400000002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000002640) ec91635_4426_1_132) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400000002640) ec91635_4426_1_132 (ec91635_4426_1_103 P) ec91635_4426_1_573

@[reducible] noncomputable def ec91635_4426_1_738 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_120 (ec91635_4426_1_693 P)

@[reducible] noncomputable def ec91635_4426_1_739 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_120 (ec91635_4426_1_690 P)

@[reducible] noncomputable def ec91635_4426_1_748 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_739 P (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

@[reducible] noncomputable def ec91635_4426_1_750 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_738 P (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

@[reducible] noncomputable def ec91635_4426_1_761 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_4426_1_748 P)

@[reducible] noncomputable def ec91635_4426_1_762 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec91635_4426_1_171 ec91635_4426_1_716

@[reducible] noncomputable def ec91635_4426_1_763 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec91635_4426_1_750 P)

@[reducible] noncomputable def ec91635_4426_1_764 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_171 (ec91635_4426_1_718 P)

@[reducible] noncomputable def ec91635_4426_1_776 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 278755061452046277553586470688294823917795200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_206) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_206 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) (ec91635_4426_1_684 P)

@[reducible] noncomputable def ec91635_4426_1_784 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_739 P ec91635_4426_1_97

@[reducible] noncomputable def ec91635_4426_1_785 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_738 P ec91635_4426_1_97

@[reducible] noncomputable def ec91635_4426_1_798 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 400000002640) ec91635_4426_1_184 (ec91635_4426_1_725 P)

@[reducible] noncomputable def ec91635_4426_1_814 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8167000173667900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8167000173667900) ec91635_4426_1_72) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8167000173667900) ec91635_4426_1_72 ec91635_4426_1_487 ec91635_4426_1_497

@[reducible] noncomputable def ec91635_4426_1_826 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5949480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5949480) ec91635_4426_1_114) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5949480) ec91635_4426_1_114 (ec91635_4426_1_382 P) ec91635_4426_1_572

@[reducible] noncomputable def ec91635_4426_1_833 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_172 P (ec91635_4426_1_785 P)

@[reducible] noncomputable def ec91635_4426_1_836 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec91635_4426_1_105 P) (ec91635_4426_1_750 P)

@[reducible] noncomputable def ec91635_4426_1_838 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_172 P (ec91635_4426_1_784 P)

@[reducible] noncomputable def ec91635_4426_1_842 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_4426_1_836 P)

@[reducible] noncomputable def ec91635_4426_1_849 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4426_1_703 P) ec91635_4426_1_393

@[reducible] noncomputable def ec91635_4426_1_850 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4426_1_707 P) ec91635_4426_1_393

@[reducible] noncomputable def ec91635_4426_1_865 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 278755061452046277553586470688294823917795200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_235) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_235 (ec91635_4426_1_29 P) (ec91635_4426_1_776 P)

@[reducible] noncomputable def ec91635_4426_1_878 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5949480) ec91635_4426_1_196 (ec91635_4426_1_826 P)

@[reducible] noncomputable def ec91635_4426_1_881 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 408038988) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 408038988) ec91635_4426_1_191) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 408038988) ec91635_4426_1_191 (ec91635_4426_1_382 P) ec91635_4426_1_676

@[reducible] noncomputable def ec91635_4426_1_919 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8167000173667900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8167000173667900) ec91635_4426_1_134) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8167000173667900) ec91635_4426_1_134 (ec91635_4426_1_382 P) ec91635_4426_1_814

@[reducible] noncomputable def ec91635_4426_1_920 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 408038988) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 408038988) ec91635_4426_1_233) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 408038988) ec91635_4426_1_233 (ec91635_4426_1_73 P) (ec91635_4426_1_881 P)

@[reducible] noncomputable def ec91635_4426_1_922 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 278755061452046277553586470688294823917795200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_286) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_286 (ec91635_4426_1_105 P) (ec91635_4426_1_865 P)

@[reducible] noncomputable def ec91635_4426_1_931 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 75407026172770413035079308209041454827065068762164) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_68) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_68 (ec91635_4426_1_685 P) (ec91635_4426_1_554 P)

@[reducible] noncomputable def ec91635_4426_1_932 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1038459371706965525818691184606042048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_69) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_69 (ec91635_4426_1_685 P) (ec91635_4426_1_553 P)

@[reducible] noncomputable def ec91635_4426_1_945 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8167000173667900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8167000173667900) ec91635_4426_1_183) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8167000173667900) ec91635_4426_1_183 (ec91635_4426_1_37 P) (ec91635_4426_1_919 P)

@[reducible] noncomputable def ec91635_4426_1_963 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 278755061452046277553586470688294823917795200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_300) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_300 (ec91635_4426_1_153 P) (ec91635_4426_1_922 P)

@[reducible] noncomputable def ec91635_4426_1_980 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8167000173667900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8167000173667900) ec91635_4426_1_218) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8167000173667900) ec91635_4426_1_218 (ec91635_4426_1_73 P) (ec91635_4426_1_945 P)

@[reducible] noncomputable def ec91635_4426_1_990 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 75407026172770413035079308209041454827065068762164) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_140) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_140 (ec91635_4426_1_364 P) (ec91635_4426_1_931 P)

@[reducible] noncomputable def ec91635_4426_1_1021 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 278755061452046277553586470688294823917795200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_326) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_326 (ec91635_4426_1_90 P) (ec91635_4426_1_963 P)

@[reducible] noncomputable def ec91635_4426_1_1024 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1038459371706965525818691184606042048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_123) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_123 (ec91635_4426_1_478 P) (ec91635_4426_1_932 P)

@[reducible] noncomputable def ec91635_4426_1_1027 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 75407026172770413035079308209041454827065068762164) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_180) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_180 (ec91635_4426_1_98 P) (ec91635_4426_1_990 P)

@[reducible] noncomputable def ec91635_4426_1_1030 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8167000173667900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8167000173667900) ec91635_4426_1_267) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8167000173667900) ec91635_4426_1_267 (ec91635_4426_1_103 P) (ec91635_4426_1_980 P)

@[reducible] noncomputable def ec91635_4426_1_1034 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 408038988) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 408038988) ec91635_4426_1_266) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 408038988) ec91635_4426_1_266 ec91635_4426_1_499 (ec91635_4426_1_920 P)

@[reducible] noncomputable def ec91635_4426_1_1054 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 75407026172770413035079308209041454827065068762164) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_234) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_234 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) (ec91635_4426_1_1027 P)

@[reducible] noncomputable def ec91635_4426_1_1058 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8167000173667900) ec91635_4426_1_311 (ec91635_4426_1_1030 P)

@[reducible] noncomputable def ec91635_4426_1_1078 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 408038988) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 408038988) ec91635_4426_1_318) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 408038988) ec91635_4426_1_318 ec91635_4426_1_58 (ec91635_4426_1_1034 P)

@[reducible] noncomputable def ec91635_4426_1_1079 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 278755061452046277553586470688294823917795200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_345) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_345 (ec91635_4426_1_89 P) (ec91635_4426_1_1021 P)

@[reducible] noncomputable def ec91635_4426_1_1086 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1038459371706965525818691184606042048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_197) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_197 ec91635_4426_1_371 (ec91635_4426_1_1024 P)

@[reducible] noncomputable def ec91635_4426_1_1091 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 75407026172770413035079308209041454827065068762164) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_274) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_274 (ec91635_4426_1_29 P) (ec91635_4426_1_1054 P)

@[reducible] noncomputable def ec91635_4426_1_1103 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 408038988) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 408038988) ec91635_4426_1_339) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 408038988) ec91635_4426_1_339 ec91635_4426_1_62 (ec91635_4426_1_1078 P)

@[reducible] noncomputable def ec91635_4426_1_1110 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1038459371706965525818691184606042048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_247) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_247 (ec91635_4426_1_151 P) (ec91635_4426_1_1086 P)

@[reducible] noncomputable def ec91635_4426_1_1112 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 278755061452046277553586470688294823917795200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_369) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_369 (ec91635_4426_1_116 P) (ec91635_4426_1_1079 P)

@[reducible] noncomputable def ec91635_4426_1_1124 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 408038988) ec91635_4426_1_353 (ec91635_4426_1_1103 P)

@[reducible] noncomputable def ec91635_4426_1_1139 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 278755061452046277553586470688294823917795200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_390) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_390 (ec91635_4426_1_56 P) (ec91635_4426_1_1112 P)

@[reducible] noncomputable def ec91635_4426_1_1141 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1038459371706965525818691184606042048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_289) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_289 (ec91635_4426_1_382 P) (ec91635_4426_1_1110 P)

@[reducible] noncomputable def ec91635_4426_1_1152 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1038459371706965525818691184606042048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_306) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_306 (ec91635_4426_1_73 P) (ec91635_4426_1_1141 P)

@[reducible] noncomputable def ec91635_4426_1_1155 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 278755061452046277553586470688294823917795200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_409) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_409 (ec91635_4426_1_170 P) (ec91635_4426_1_1139 P)

@[reducible] noncomputable def ec91635_4426_1_1160 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1038459371706965525818691184606042048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_331) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_331 (ec91635_4426_1_98 P) (ec91635_4426_1_1152 P)

@[reducible] noncomputable def ec91635_4426_1_1161 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 75407026172770413035079308209041454827065068762164) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_305) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_305 (ec91635_4426_1_842 P) (ec91635_4426_1_1091 P)

@[reducible] noncomputable def ec91635_4426_1_1175 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 75407026172770413035079308209041454827065068762164) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_334) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_334 (ec91635_4426_1_105 P) (ec91635_4426_1_1161 P)

@[reducible] noncomputable def ec91635_4426_1_1176 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 278755061452046277553586470688294823917795200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_426) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_426 (ec91635_4426_1_364 P) (ec91635_4426_1_1155 P)

@[reducible] noncomputable def ec91635_4426_1_1181 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1038459371706965525818691184606042048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_358) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_358 ec91635_4426_1_499 (ec91635_4426_1_1160 P)

@[reducible] noncomputable def ec91635_4426_1_1186 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1038459371706965525818691184606042048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_376) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_376 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) (ec91635_4426_1_1181 P)

@[reducible] noncomputable def ec91635_4426_1_1187 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 278755061452046277553586470688294823917795200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_440) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_440 (ec91635_4426_1_478 P) (ec91635_4426_1_1176 P)

@[reducible] noncomputable def ec91635_4426_1_1193 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1038459371706965525818691184606042048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_387) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_387 ec91635_4426_1_58 (ec91635_4426_1_1186 P)

@[reducible] noncomputable def ec91635_4426_1_1197 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 75407026172770413035079308209041454827065068762164) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_356) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_356 (ec91635_4426_1_748 P) (ec91635_4426_1_1175 P)

@[reducible] noncomputable def ec91635_4426_1_1199 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 278755061452046277553586470688294823917795200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_458) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_458 (ec91635_4426_1_151 P) (ec91635_4426_1_1187 P)

@[reducible] noncomputable def ec91635_4426_1_1202 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1038459371706965525818691184606042048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_412) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_412 (ec91635_4426_1_153 P) (ec91635_4426_1_1193 P)

@[reducible] noncomputable def ec91635_4426_1_1210 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1038459371706965525818691184606042048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_416) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_416 ec91635_4426_1_62 (ec91635_4426_1_1202 P)

@[reducible] noncomputable def ec91635_4426_1_1213 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 278755061452046277553586470688294823917795200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_469) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_469 (ec91635_4426_1_382 P) (ec91635_4426_1_1199 P)

@[reducible] noncomputable def ec91635_4426_1_1217 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1038459371706965525818691184606042048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_441) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_441 (ec91635_4426_1_90 P) (ec91635_4426_1_1210 P)

@[reducible] noncomputable def ec91635_4426_1_1219 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 75407026172770413035079308209041454827065068762164) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_374) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_374 (ec91635_4426_1_836 P) (ec91635_4426_1_1197 P)

@[reducible] noncomputable def ec91635_4426_1_1222 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 278755061452046277553586470688294823917795200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_482) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_482 (ec91635_4426_1_73 P) (ec91635_4426_1_1213 P)

@[reducible] noncomputable def ec91635_4426_1_1223 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1038459371706965525818691184606042048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_462) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_462 ec91635_4426_1_53 (ec91635_4426_1_1217 P)

@[reducible] noncomputable def ec91635_4426_1_1224 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 75407026172770413035079308209041454827065068762164) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_395) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_395 (ec91635_4426_1_153 P) (ec91635_4426_1_1219 P)

@[reducible] noncomputable def ec91635_4426_1_1229 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 75407026172770413035079308209041454827065068762164) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_407) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_407 (ec91635_4426_1_90 P) (ec91635_4426_1_1224 P)

@[reducible] noncomputable def ec91635_4426_1_1230 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1038459371706965525818691184606042048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_470) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_470 (ec91635_4426_1_89 P) (ec91635_4426_1_1223 P)

@[reducible] noncomputable def ec91635_4426_1_1233 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 75407026172770413035079308209041454827065068762164) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_415) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_415 (ec91635_4426_1_89 P) (ec91635_4426_1_1229 P)

@[reducible] noncomputable def ec91635_4426_1_1235 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1038459371706965525818691184606042048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_483) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_483 ec91635_4426_1_59 (ec91635_4426_1_1230 P)

@[reducible] noncomputable def ec91635_4426_1_1236 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 278755061452046277553586470688294823917795200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_494) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_494 (ec91635_4426_1_703 P) (ec91635_4426_1_1222 P)

@[reducible] noncomputable def ec91635_4426_1_1238 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 75407026172770413035079308209041454827065068762164) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_434) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_434 (ec91635_4426_1_211 P) (ec91635_4426_1_1233 P)

@[reducible] noncomputable def ec91635_4426_1_1242 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 278755061452046277553586470688294823917795200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_506) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_506 ec91635_4426_1_51 (ec91635_4426_1_1236 P)

@[reducible] noncomputable def ec91635_4426_1_1243 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 75407026172770413035079308209041454827065068762164) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_452) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_452 (ec91635_4426_1_119 P) (ec91635_4426_1_1238 P)

@[reducible] noncomputable def ec91635_4426_1_1245 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 278755061452046277553586470688294823917795200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_516) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_516 ec91635_4426_1_62 (ec91635_4426_1_1242 P)

@[reducible] noncomputable def ec91635_4426_1_1246 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1038459371706965525818691184606042048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_496) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_496 (ec91635_4426_1_705 P) (ec91635_4426_1_1235 P)

@[reducible] noncomputable def ec91635_4426_1_1248 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 278755061452046277553586470688294823917795200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_521) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_521 ec91635_4426_1_55 (ec91635_4426_1_1245 P)

@[reducible] noncomputable def ec91635_4426_1_1249 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1038459371706965525818691184606042048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_504) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_504 (ec91635_4426_1_116 P) (ec91635_4426_1_1246 P)

@[reducible] noncomputable def ec91635_4426_1_1251 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 75407026172770413035079308209041454827065068762164) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_468) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_468 (ec91635_4426_1_761 P) (ec91635_4426_1_1243 P)

@[reducible] noncomputable def ec91635_4426_1_1252 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 278755061452046277553586470688294823917795200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_533) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_533 ec91635_4426_1_59 (ec91635_4426_1_1248 P)

@[reducible] noncomputable def ec91635_4426_1_1253 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1038459371706965525818691184606042048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_520) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_520 (ec91635_4426_1_56 P) (ec91635_4426_1_1249 P)

@[reducible] noncomputable def ec91635_4426_1_1255 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 278755061452046277553586470688294823917795200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_542) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_542 ec91635_4426_1_57 (ec91635_4426_1_1252 P)

@[reducible] noncomputable def ec91635_4426_1_1256 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 75407026172770413035079308209041454827065068762164) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_479) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_479 (ec91635_4426_1_705 P) (ec91635_4426_1_1251 P)

@[reducible] noncomputable def ec91635_4426_1_1258 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 278755061452046277553586470688294823917795200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_549) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_549 ec91635_4426_1_61 (ec91635_4426_1_1255 P)

@[reducible] noncomputable def ec91635_4426_1_1259 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1038459371706965525818691184606042048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_522) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_522 (ec91635_4426_1_686 P) (ec91635_4426_1_1253 P)

end OAI.NumberTheory.EffectiveVojta.Obstruction
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Jacobian_PowerSplitting
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.N_cell _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.N_mul_N _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.cell_coords_N _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_hi _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_lo _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction

open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split OAI.NumberTheory.Transcendence.PolyAction MvPolynomial

variable {σ α ι K : Type} {p s : ℕ} [Fact p.Prime] [Field K]

theorem pairing {Alt τ : Type} {J : ℕ} {d cut radius : ℝ}
    [Finite σ] [DecidableEq σ] [Fintype τ]
    {L : τ → ℕ} {z : ι → σ → W p s K} {D bound : ℝ}
    {probe : ι → Alt → Matrix (Σ t, Mon σ (L t)) (Mon σ J) K}
    {first : Alt} {target : ι}
    (x : ι → σ → K)
    (R : ι → Alt → τ → Mixed σ s K)
    (B : τ → Mixed σ s K)
    {Φ : WP σ s K}
    (hprobe : ∀ i ℓ t I m, C (probe i ℓ ⟨t, I⟩ m) =
      coeff m.val (R i ℓ t * ordShift (x i) (monomial I.val 1)))
    (hW : ∀ t, WittDeg p D (B t))
    (hL : ∀ t, (B t).totalDegree + J ≤ L t)
    (hΩ : ∀ i ℓ, Rect (z i) d J (∑ t, R i ℓ t * ordShift (x i) (B t)) (C Φ))
    (hlow : ¬ Low (wt p) cut (shift (z target) Φ))
    (hw : radius + cut ≤ d) (hd : D + radius ≤ bound) :
    OAI.NumberTheory.ABC.HasCert z probe first target bound radius := by
  let V (m : Mon σ J) : Mixed σ s K :=
    ordinary (translate (-x target) (monomial m.val 1))
  have hl (m : Mon σ J) : (V m).totalDegree ≤ J :=
    (totalDegree_ordinary _).trans ((totalDegree_translate_le ..).trans
      ((totalDegree_monomial_le ..).trans m.le))
  let G : Matrix (Mon σ J) (Σ t, Mon σ (L t)) (WP σ s K) :=
    .of fun m r => coeff r.2.val (B r.1 * V m)
  have product (i : ι) (ℓ : Alt) (m k : Mon σ J) :
      Jet (z i) d
        ((G * (probe i ℓ).map (C (σ := σ × Fin s))) m k)
        (coeff k.val (C Φ * ordShift (x i) (V m))) := by
    have hb (t : τ) : (B t * V m).totalDegree ≤ L t :=
      (totalDegree_mul ..).trans ((Nat.add_le_add_left (hl m) _).trans (hL t))
    have he := pairing_coeff (C ∘ x i) (R i ℓ) (fun t => B t * V m) hb k.val
      (fun r => C (probe i ℓ r k)) (fun t I => hprobe i ℓ t I k)
    simp only [map_mul, ← mul_assoc, ← Finset.sum_mul] at he
    exact (Jet.of_eq he).trans ((hΩ i ℓ).mul_right _ k.val k.le)
  refine normalize (G := G) hlow ?_ ?_ ?_ hw hd
  · exact fun m r => (((hW r.1).mul (.ordinary _)) r.2.val).mono (add_zero D).le
  · exact fun i ℓ m k => (product i first m k).trans (product i ℓ m k).symm
  · intro m k
    refine (product target first m k).trans ?_
    unfold V
    rw [← ordinary_translate, translate_translate, add_neg_cancel, translate_zero,
      AlgHom.id_apply, ordinary_monomial, map_one, C_mul_monomial, mul_one,
      coeff_monomial_apply]
    apply Jet.of_eq
    simp only [Mon.val_injective.eq_iff]

variable [NeZero s]

variable [Fintype σ] {T : ℕ} {u E : ℝ}

theorem Plan.certificate [Fintype α] [DecidableEq α] [DecidableEq σ]
    (g : Plan σ α) {z : ι → σ → ℤ} {first : α} {target : ι}
    {degree radius : ℝ}
    (hu : 0 ≤ u) (hu' : u ≤ 1/100) (hf : Fintype.card σ ≤ T)
    (hd : (E + 3) * (T * (p : ℝ) ^ (s - 1)) ≤ degree)
    (hr : radius ≤ u * (T * (p : ℝ) ^ (s - 1))) :
    let D := T * p ^ (s - 1)
    let zw (i : ι) (t : σ) : W p s (ZMod p) := z i t
    ∀ Ψ : WP σ s (ZMod p),
    ¬ Low (wt p) (u * D) (shift (zw target) Ψ) →
    (∀ a, ∃ R : WP σ s (ZMod p),
      Deg (wt p) (g.K a * D) R ∧ Deg (energy p) (E * D) R ∧
      ∀ i, Jet (zw i) (2 * u * D)
        (aeval (fun i => X (i, 0)) (g.q a) ^ D * R) Ψ) →
    OAI.NumberTheory.ABC.HasCert zw (fun i a => (g.S T (J u T) (z i) a).map Int.cast)
      first target degree radius := by
  intro D zw Ψ hlow reps
  have e : (D : ℝ) = T * P p s := by rw [P, ← Nat.cast_pow, ← Nat.cast_mul]
  have hp : 0 < P p s := P_pos
  let j := J u T
  have hdj : 2 * u * D < P p s * (j + 1) := by
    rw [e, ← mul_assoc, mul_comm (P p s)]
    exact mul_lt_mul_of_pos_right (Nat.lt_floor_add_one _) hp
  have hj : 2*j ≤ T :=
    (Nat.mul_le_mul_right _ (by decide : 2 ≤ 3)).trans (three_J_le_nat hu hu' T)
  let x (i : ι) := center (zw i)
  let H (a : α) : Mixed σ s (ZMod p) :=
    ordinary (map (algebraMap ℤ (ZMod p)) (g.q a ^ (T - 2*j)))
  have factors (a : α) : ∃ B : Mixed σ s (ZMod p),
      WittDeg p ((E + 2) * D) B ∧
      B.totalDegree + j ≤ g.L T j a ∧
      ∀ i, Rect (zw i) (2 * u * D) j (ordShift (x i) (H a * B)) (C Ψ) := by
    obtain ⟨R, hM, hE, hz⟩ := reps a
    rw [e] at hM hE
    obtain ⟨B, hW, ht, hrect⟩ := encoded (g.q a) hM hE hf hj
    rw [← e] at hW
    refine ⟨B, hW, Nat.add_le_add ht le_rfl, fun i => ?_⟩
    refine (hrect.rect hdj (zw i)).trans ?_
    rw [ordShift_C]
    exact Rect.C (hz i)
  have hr' : radius ≤ u * D := by rw [e]; exact hr
  choose B hw ht hrect using factors
  refine pairing (d := 2 * u * D) x
    (fun i a t => if t = a then ordShift (x i) (H a) else 0)
    B ?_ hw ht ?_ hlow ?_ ?_
  · intro i a t I m
    rw [Matrix.map_apply, S, Matrix.of_apply]
    by_cases h : t = a
    · rw [ite_eq_left h, ite_eq_left h]
      exact pair_cast (z i) (g.q a ^ (T - 2*j)) I.val m.val
    · rw [ite_eq_right h, ite_eq_right h, zero_mul, coeff_zero_apply, Int.cast_zero, map_zero]
  · intro i a
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← map_mul]
    exact hrect a i
  · linear_combination hr'
  · have := hu'.trans (by norm_num : (1 : ℝ)/100 ≤ 1)
    refine le_trans ?_ hd
    change _ ≤ (E + 3) * (T * P p s)
    rw [← e]
    linear_combination hr' + (D : ℝ) * this

end OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction
end
end


