-- Prove2me | Definitions.hex_30.hex_1b.Def_OAIQ844VE181
-- name    : OAIQ844VE181
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T18:17:59.098659+00:00
-- url     : https://prove2.me/theorems/301be3d4-8232-5651-96dd-bbc092574af8
-- title:
--   Definitions bundle OAIQ844VE181 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 729 declarations of OpenAI's Lean: 386 definitions and 343 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_4046_1_100`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_4046_1_101`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_4046_1_102`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_4046_1_103`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_4046_1_105`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_4046_1_106`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_4046_1_108`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_4046_1_112`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_4046_1_113`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_4046_1_127`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_4046_1_128`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_4046_1_129`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_4046_1_15`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_4046_1_18`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_4046_1_20`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_4046_1_21`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_4046_1_22`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_4046_1_23`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_4046_1_24`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_4046_1_30`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_4046_1_37`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_4046_1_42`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_4046_1_43`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_4046_1_44`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_4046_1_45`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_4046_1_46`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_4046_1_47`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_4046_1_48`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_4046_1_49`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_4046_1_50`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_4046_1_51`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_4046_1_52`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_4046_1_53`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_4046_1_54`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_4046_1_56`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_4046_1_57`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_4046_1_58`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_4046_1_59`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_4046_1_60`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_4046_1_61` and 346 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_ObstructionOfNetworks`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ObstructionOfNetworks.lean), [`EffectiveVojta_Obstruction_ProbeScales`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeScales.lean), [`EffectiveVojta_Obstruction_TaylorProbes`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TaylorProbes.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE153`, `OAIQ844VE158`, `OAIQ844VE159`, `OAIQ844VE160`, `OAIQ844VE161` and `OAIQ844VE162` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE197`, `OAIQ844VE199` and `OAIQ844VE200`.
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
import Definitions.hex_61.hex_3c.Def_OAIQ844VE153
import Definitions.hex_52.hex_52.Def_OAIQ844VE158
import Definitions.hex_f7.hex_c9.Def_OAIQ844VE159
import Definitions.hex_a5.hex_c3.Def_OAIQ844VE160
import Definitions.hex_02.hex_43.Def_OAIQ844VE161
import Definitions.hex_e0.hex_97.Def_OAIQ844VE162

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ObstructionOfNetworks
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

theorem ec91635_4426_1_50 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec91635_4426_1_13 P).1

theorem ec91635_4426_1_141 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec91635_4426_1_105 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec91635_4426_1_126 P).1

theorem ec91635_4426_1_297 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_4426_1_29 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4426_1_29 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec91635_4426_1_29 P)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91635_4426_1_29 P) (ec91635_4426_1_50 P))

theorem ec91635_4426_1_366 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_4426_1_90 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4426_1_90 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec91635_4426_1_90 P)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91635_4426_1_90 P) (ec91635_4426_1_79 P).1)

theorem ec91635_4426_1_397 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_4426_1_98 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4426_1_98 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec91635_4426_1_98 P)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91635_4426_1_98 P) (ec91635_4426_1_107 P).1)

@[reducible] noncomputable def ec91635_4426_1_544 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_541

@[reducible] noncomputable def ec91635_4426_1_547 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_541

@[reducible] noncomputable def ec91635_4426_1_550 :
    Nat :=
  ec91635_4426_1_544 (nat_lit 1)

@[reducible] noncomputable def ec91635_4426_1_552 :
    Nat :=
  ec91635_4426_1_547 (nat_lit 1)

@[reducible] noncomputable def ec91635_4426_1_562 :
    Nat :=
  Nat.mul (nat_lit 69) ec91635_4426_1_552

@[reducible] noncomputable def ec91635_4426_1_564 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec91635_4426_1_552

@[reducible] noncomputable def ec91635_4426_1_565 :
    Nat :=
  Nat.add (nat_lit 0) ec91635_4426_1_550

@[reducible] noncomputable def ec91635_4426_1_567 :
    Nat :=
  ec91635_4426_1_547 ec91635_4426_1_23

@[reducible] noncomputable def ec91635_4426_1_568 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec91635_4426_1_550

@[reducible] noncomputable def ec91635_4426_1_569 :
    Nat :=
  ec91635_4426_1_544 ec91635_4426_1_23

@[reducible] noncomputable def ec91635_4426_1_574 :
    Nat :=
  ec91635_4426_1_547 ec91635_4426_1_69

@[reducible] noncomputable def ec91635_4426_1_576 :
    Nat :=
  ec91635_4426_1_544 ec91635_4426_1_69

@[reducible] noncomputable def ec91635_4426_1_584 :
    Nat :=
  Nat.mul (nat_lit 390) ec91635_4426_1_567

@[reducible] noncomputable def ec91635_4426_1_585 :
    Nat :=
  Nat.mul (nat_lit 388) ec91635_4426_1_569

@[reducible] noncomputable def ec91635_4426_1_588 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 259614842926741381201341414080614261)) ec91635_4426_1_565

@[reducible] noncomputable def ec91635_4426_1_605 :
    Nat :=
  ec91635_4426_1_544 ec91635_4426_1_123

@[reducible] noncomputable def ec91635_4426_1_607 :
    Nat :=
  ec91635_4426_1_547 ec91635_4426_1_123

@[reducible] noncomputable def ec91635_4426_1_623 :
    Nat :=
  Nat.mul (nat_lit 65536) ec91635_4426_1_607

@[reducible] noncomputable def ec91635_4426_1_629 :
    Nat :=
  ec91635_4426_1_547 ec91635_4426_1_197

@[reducible] noncomputable def ec91635_4426_1_632 :
    Nat :=
  ec91635_4426_1_544 ec91635_4426_1_197

@[reducible] noncomputable def ec91635_4426_1_646 :
    Nat :=
  Nat.mul (nat_lit 594) ec91635_4426_1_629

@[reducible] noncomputable def ec91635_4426_1_649 :
    Nat :=
  ec91635_4426_1_544 ec91635_4426_1_247

@[reducible] noncomputable def ec91635_4426_1_650 :
    Nat :=
  ec91635_4426_1_547 ec91635_4426_1_247

@[reducible] noncomputable def ec91635_4426_1_654 :
    Nat :=
  Nat.mul (nat_lit 100) ec91635_4426_1_632

@[reducible] noncomputable def ec91635_4426_1_660 :
    Nat :=
  Nat.mul (nat_lit 8) ec91635_4426_1_632

@[reducible] noncomputable def ec91635_4426_1_677 :
    Nat :=
  ec91635_4426_1_544 ec91635_4426_1_289

@[reducible] noncomputable def ec91635_4426_1_683 :
    Nat :=
  ec91635_4426_1_547 ec91635_4426_1_289

@[reducible] noncomputable def ec91635_4426_1_689 :
    Nat :=
  ec91635_4426_1_547 ec91635_4426_1_306

@[reducible] noncomputable def ec91635_4426_1_697 :
    Nat :=
  ec91635_4426_1_544 ec91635_4426_1_306

@[reducible] noncomputable def ec91635_4426_1_709 :
    Nat :=
  ec91635_4426_1_547 ec91635_4426_1_331

@[reducible] noncomputable def ec91635_4426_1_710 :
    Nat :=
  Nat.mul (nat_lit 200) ec91635_4426_1_689

@[reducible] noncomputable def ec91635_4426_1_711 :
    Nat :=
  ec91635_4426_1_544 ec91635_4426_1_331

@[reducible] noncomputable def ec91635_4426_1_723 :
    Nat :=
  ec91635_4426_1_544 ec91635_4426_1_358

@[reducible] noncomputable def ec91635_4426_1_726 :
    Nat :=
  ec91635_4426_1_547 ec91635_4426_1_358

@[reducible] noncomputable def ec91635_4426_1_733 :
    Nat :=
  ec91635_4426_1_544 ec91635_4426_1_376

@[reducible] noncomputable def ec91635_4426_1_735 :
    Nat :=
  ec91635_4426_1_547 ec91635_4426_1_376

@[reducible] noncomputable def ec91635_4426_1_743 :
    Nat :=
  ec91635_4426_1_544 ec91635_4426_1_387

@[reducible] noncomputable def ec91635_4426_1_746 :
    Nat :=
  ec91635_4426_1_547 ec91635_4426_1_387

@[reducible] noncomputable def ec91635_4426_1_753 :
    Nat :=
  ec91635_4426_1_547 ec91635_4426_1_412

@[reducible] noncomputable def ec91635_4426_1_755 :
    Nat :=
  ec91635_4426_1_544 ec91635_4426_1_412

@[reducible] noncomputable def ec91635_4426_1_768 :
    Nat :=
  ec91635_4426_1_544 ec91635_4426_1_416

@[reducible] noncomputable def ec91635_4426_1_780 :
    Nat :=
  Nat.mul (nat_lit 65536) ec91635_4426_1_753

@[reducible] noncomputable def ec91635_4426_1_783 :
    Nat :=
  ec91635_4426_1_547 ec91635_4426_1_416

@[reducible] noncomputable def ec91635_4426_1_788 :
    Nat :=
  ec91635_4426_1_544 ec91635_4426_1_441

@[reducible] noncomputable def ec91635_4426_1_793 :
    Nat :=
  Nat.mul (nat_lit 10) ec91635_4426_1_783

@[reducible] noncomputable def ec91635_4426_1_794 :
    Nat :=
  ec91635_4426_1_547 ec91635_4426_1_441

@[reducible] noncomputable def ec91635_4426_1_802 :
    Nat :=
  ec91635_4426_1_544 ec91635_4426_1_462

@[reducible] noncomputable def ec91635_4426_1_810 :
    Nat :=
  ec91635_4426_1_547 ec91635_4426_1_462

@[reducible] noncomputable def ec91635_4426_1_816 :
    Nat :=
  ec91635_4426_1_547 ec91635_4426_1_470

@[reducible] noncomputable def ec91635_4426_1_817 :
    Nat :=
  ec91635_4426_1_544 ec91635_4426_1_470

@[reducible] noncomputable def ec91635_4426_1_824 :
    Nat :=
  ec91635_4426_1_544 ec91635_4426_1_483

@[reducible] noncomputable def ec91635_4426_1_825 :
    Nat :=
  ec91635_4426_1_547 ec91635_4426_1_483

@[reducible] noncomputable def ec91635_4426_1_831 :
    Nat :=
  Nat.mul (nat_lit 10) ec91635_4426_1_825

@[reducible] noncomputable def ec91635_4426_1_835 :
    Nat :=
  Nat.mul (nat_lit 256) ec91635_4426_1_824

@[reducible] noncomputable def ec91635_4426_1_837 :
    Nat :=
  ec91635_4426_1_544 ec91635_4426_1_496

@[reducible] noncomputable def ec91635_4426_1_843 :
    Nat :=
  ec91635_4426_1_547 ec91635_4426_1_504

@[reducible] noncomputable def ec91635_4426_1_845 :
    Nat :=
  ec91635_4426_1_544 ec91635_4426_1_504

@[reducible] noncomputable def ec91635_4426_1_854 :
    Nat :=
  ec91635_4426_1_547 ec91635_4426_1_520

@[reducible] noncomputable def ec91635_4426_1_857 :
    Nat :=
  ec91635_4426_1_544 ec91635_4426_1_520

@[reducible] noncomputable def ec91635_4426_1_858 :
    Nat :=
  Nat.mul (nat_lit 65536) ec91635_4426_1_843

@[reducible] noncomputable def ec91635_4426_1_866 :
    Nat :=
  ec91635_4426_1_544 ec91635_4426_1_522

@[reducible] noncomputable def ec91635_4426_1_868 :
    Nat :=
  ec91635_4426_1_547 ec91635_4426_1_522

@[reducible] noncomputable def ec91635_4426_1_870 :
    Nat :=
  ec91635_4426_1_544 ec91635_4426_1_532

@[reducible] noncomputable def ec91635_4426_1_871 :
    Nat :=
  ec91635_4426_1_547 ec91635_4426_1_532

@[reducible] noncomputable def ec91635_4426_1_905 :
    Nat :=
  Nat.add ec91635_4426_1_569 ec91635_4426_1_568

@[reducible] noncomputable def ec91635_4426_1_914 :
    Nat :=
  Nat.add ec91635_4426_1_574 ec91635_4426_1_584

@[reducible] noncomputable def ec91635_4426_1_917 :
    Nat :=
  ec91635_4426_1_38 ec91635_4426_1_914

@[reducible] noncomputable def ec91635_4426_1_918 :
    Nat :=
  Nat.add ec91635_4426_1_562 ec91635_4426_1_654

@[reducible] noncomputable def ec91635_4426_1_924 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 217599997)) ec91635_4426_1_918

@[reducible] noncomputable def ec91635_4426_1_929 :
    Nat :=
  Nat.add ec91635_4426_1_711 ec91635_4426_1_568

@[reducible] noncomputable def ec91635_4426_1_936 :
    Nat :=
  Nat.add ec91635_4426_1_650 ec91635_4426_1_683

@[reducible] noncomputable def ec91635_4426_1_947 :
    Nat :=
  Nat.add ec91635_4426_1_710 ec91635_4426_1_677

@[reducible] noncomputable def ec91635_4426_1_949 :
    Nat :=
  Nat.add ec91635_4426_1_788 ec91635_4426_1_568

@[reducible] noncomputable def ec91635_4426_1_951 :
    Nat :=
  ec91635_4426_1_9 ec91635_4426_1_947

@[reducible] noncomputable def ec91635_4426_1_954 :
    Nat :=
  Nat.add ec91635_4426_1_726 ec91635_4426_1_697

@[reducible] noncomputable def ec91635_4426_1_955 :
    Nat :=
  Nat.add ec91635_4426_1_629 ec91635_4426_1_768

@[reducible] noncomputable def ec91635_4426_1_958 :
    Nat :=
  ec91635_4426_1_43 ec91635_4426_1_954

@[reducible] noncomputable def ec91635_4426_1_959 :
    Nat :=
  Nat.add ec91635_4426_1_709 ec91635_4426_1_733

@[reducible] noncomputable def ec91635_4426_1_962 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 6553599999)) ec91635_4426_1_955

@[reducible] noncomputable def ec91635_4426_1_966 :
    Nat :=
  ec91635_4426_1_9 ec91635_4426_1_959

@[reducible] noncomputable def ec91635_4426_1_968 :
    Nat :=
  Nat.add ec91635_4426_1_746 ec91635_4426_1_723

@[reducible] noncomputable def ec91635_4426_1_974 :
    Nat :=
  Nat.add ec91635_4426_1_816 ec91635_4426_1_649

@[reducible] noncomputable def ec91635_4426_1_975 :
    Nat :=
  Nat.add ec91635_4426_1_564 ec91635_4426_1_857

@[reducible] noncomputable def ec91635_4426_1_976 :
    Nat :=
  ec91635_4426_1_43 ec91635_4426_1_968

@[reducible] noncomputable def ec91635_4426_1_982 :
    Nat :=
  ec91635_4426_1_9 ec91635_4426_1_974

@[reducible] noncomputable def ec91635_4426_1_985 :
    Nat :=
  ec91635_4426_1_17 ec91635_4426_1_975

@[reducible] noncomputable def ec91635_4426_1_986 :
    Nat :=
  Nat.add ec91635_4426_1_646 ec91635_4426_1_835

@[reducible] noncomputable def ec91635_4426_1_987 :
    Nat :=
  Nat.add ec91635_4426_1_585 ec91635_4426_1_866

@[reducible] noncomputable def ec91635_4426_1_991 :
    Nat :=
  Nat.add ec91635_4426_1_871 ec91635_4426_1_576

@[reducible] noncomputable def ec91635_4426_1_992 :
    Nat :=
  ec91635_4426_1_38 ec91635_4426_1_987

@[reducible] noncomputable def ec91635_4426_1_993 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 25599999)) ec91635_4426_1_986

@[reducible] noncomputable def ec91635_4426_1_996 :
    Nat :=
  ec91635_4426_1_38 ec91635_4426_1_991

@[reducible] noncomputable def ec91635_4426_1_999 :
    Nat :=
  Nat.add ec91635_4426_1_794 ec91635_4426_1_755

@[reducible] noncomputable def ec91635_4426_1_1000 :
    Nat :=
  Nat.add ec91635_4426_1_735 ec91635_4426_1_817

@[reducible] noncomputable def ec91635_4426_1_1008 :
    Nat :=
  ec91635_4426_1_5 ec91635_4426_1_999

@[reducible] noncomputable def ec91635_4426_1_1010 :
    Nat :=
  ec91635_4426_1_9 ec91635_4426_1_1000

@[reducible] noncomputable def ec91635_4426_1_1015 :
    Nat :=
  Nat.add ec91635_4426_1_793 ec91635_4426_1_810

@[reducible] noncomputable def ec91635_4426_1_1022 :
    Nat :=
  Nat.add ec91635_4426_1_623 ec91635_4426_1_905

@[reducible] noncomputable def ec91635_4426_1_1028 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 49)) ec91635_4426_1_1022

@[reducible] noncomputable def ec91635_4426_1_1035 :
    Nat :=
  Nat.add ec91635_4426_1_831 ec91635_4426_1_802

@[reducible] noncomputable def ec91635_4426_1_1043 :
    Nat :=
  ec91635_4426_1_43 ec91635_4426_1_1035

@[reducible] noncomputable def ec91635_4426_1_1049 :
    Nat :=
  Nat.add ec91635_4426_1_854 ec91635_4426_1_845

@[reducible] noncomputable def ec91635_4426_1_1050 :
    Nat :=
  Nat.add ec91635_4426_1_868 ec91635_4426_1_837

@[reducible] noncomputable def ec91635_4426_1_1051 :
    Nat :=
  Nat.add ec91635_4426_1_936 ec91635_4426_1_605

@[reducible] noncomputable def ec91635_4426_1_1055 :
    Nat :=
  ec91635_4426_1_9 ec91635_4426_1_1051

@[reducible] noncomputable def ec91635_4426_1_1056 :
    Nat :=
  ec91635_4426_1_38 ec91635_4426_1_1050

@[reducible] noncomputable def ec91635_4426_1_1057 :
    Nat :=
  ec91635_4426_1_17 ec91635_4426_1_1049

@[reducible] noncomputable def ec91635_4426_1_1084 :
    Nat :=
  Nat.add ec91635_4426_1_780 ec91635_4426_1_929

@[reducible] noncomputable def ec91635_4426_1_1090 :
    Nat :=
  ec91635_4426_1_9 ec91635_4426_1_1084

@[reducible] noncomputable def ec91635_4426_1_1097 :
    Nat :=
  Nat.add ec91635_4426_1_993 ec91635_4426_1_588

@[reducible] noncomputable def ec91635_4426_1_1113 :
    Nat :=
  Nat.add ec91635_4426_1_858 ec91635_4426_1_949

@[reducible] noncomputable def ec91635_4426_1_1115 :
    Nat :=
  ec91635_4426_1_5 ec91635_4426_1_1113

@[reducible] noncomputable def ec91635_4426_1_1119 :
    Nat :=
  Nat.add ec91635_4426_1_1015 ec91635_4426_1_743

@[reducible] noncomputable def ec91635_4426_1_1132 :
    Nat :=
  ec91635_4426_1_43 ec91635_4426_1_1119

@[reducible] noncomputable def ec91635_4426_1_1147 :
    Nat :=
  Nat.add ec91635_4426_1_996 ec91635_4426_1_917

@[reducible] noncomputable def ec91635_4426_1_1158 :
    Nat :=
  Nat.add ec91635_4426_1_966 ec91635_4426_1_1008

@[reducible] noncomputable def ec91635_4426_1_1162 :
    Nat :=
  Nat.add ec91635_4426_1_1043 ec91635_4426_1_958

@[reducible] noncomputable def ec91635_4426_1_1174 :
    Nat :=
  Nat.add ec91635_4426_1_1055 ec91635_4426_1_985

@[reducible] noncomputable def ec91635_4426_1_1182 :
    Nat :=
  Nat.add ec91635_4426_1_1057 ec91635_4426_1_1056

@[reducible] noncomputable def ec91635_4426_1_1185 :
    Nat :=
  Nat.add ec91635_4426_1_976 ec91635_4426_1_1132

@[reducible] noncomputable def ec91635_4426_1_1190 :
    Nat :=
  Nat.add ec91635_4426_1_924 ec91635_4426_1_1158

@[reducible] noncomputable def ec91635_4426_1_1192 :
    Nat :=
  Nat.add ec91635_4426_1_992 ec91635_4426_1_1147

@[reducible] noncomputable def ec91635_4426_1_1196 :
    Nat :=
  Nat.add ec91635_4426_1_1090 ec91635_4426_1_1115

@[reducible] noncomputable def ec91635_4426_1_1201 :
    Nat :=
  Nat.add ec91635_4426_1_962 ec91635_4426_1_1162

@[reducible] noncomputable def ec91635_4426_1_1212 :
    Nat :=
  Nat.add ec91635_4426_1_1028 ec91635_4426_1_1174

@[reducible] noncomputable def ec91635_4426_1_1214 :
    Nat :=
  Nat.add ec91635_4426_1_951 ec91635_4426_1_1185

@[reducible] noncomputable def ec91635_4426_1_1216 :
    Nat :=
  Nat.add ec91635_4426_1_1010 ec91635_4426_1_1182

@[reducible] noncomputable def ec91635_4426_1_1225 :
    Nat :=
  Nat.add ec91635_4426_1_982 ec91635_4426_1_1196

@[reducible] noncomputable def ec91635_4426_1_1232 :
    Nat :=
  Nat.add ec91635_4426_1_1097 ec91635_4426_1_1190

@[reducible] noncomputable def ec91635_4426_1_1257 :
    Nat :=
  Nat.add ec91635_4426_1_1216 ec91635_4426_1_1192

@[reducible] noncomputable def ec91635_4426_1_1261 :
    Nat :=
  Nat.add ec91635_4426_1_1214 ec91635_4426_1_1201

@[reducible] noncomputable def ec91635_4426_1_1279 :
    Nat :=
  Nat.add ec91635_4426_1_1225 ec91635_4426_1_1212

theorem ec91635_4426_1_1282 :
    @LT.lt.{0} Real Real.instLT ec91635_4426_1_391 ec91635_4426_1_157 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec91635_4426_1_83 ec91635_4426_1_498 (Nat.add ec91635_4426_1_223 ec91635_4426_1_179) ec91635_4426_1_391 ec91635_4426_1_157 (Nat.mul (nat_lit 10) ec91635_4426_1_201) (Nat.mul (nat_lit 7) ec91635_4426_1_131) (ec91635_4426_1_534 ec91635_4426_1_371 ec91635_4426_1_201 (nat_lit 10) (ec91635_4426_1_525 ec91635_4426_1_47 ec91635_4426_1_371 ec91635_4426_1_219 ec91635_4426_1_524)) (ec91635_4426_1_536 ec91635_4426_1_97 ec91635_4426_1_131 (nat_lit 7) (ec91635_4426_1_529 (nat_lit 1) ec91635_4426_1_97 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec91635_4426_1_941)) (nat_lit 9) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec91635_4426_1_528 ec91635_4426_1_392 ec91635_4426_1_146 ec91635_4426_1_223 ec91635_4426_1_179 (ec91635_4426_1_536 ec91635_4426_1_371 ec91635_4426_1_187 (nat_lit 100) (ec91635_4426_1_529 ec91635_4426_1_47 ec91635_4426_1_371 ec91635_4426_1_219 ec91635_4426_1_524)) (ec91635_4426_1_534 ec91635_4426_1_97 ec91635_4426_1_129 (nat_lit 70) (ec91635_4426_1_525 (nat_lit 1) ec91635_4426_1_97 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec91635_4426_1_941)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)

theorem ec91635_4426_1_1284 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1038459371706965525818691184606042048) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (ec91635_4426_1_1264 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525818691184606042048) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1038459371706965525818691184606042048) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (ec91635_4426_1_1264 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (ec91635_4426_1_1264 P)

theorem ec91635_4426_1_1286 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (ec91635_4426_1_1264 P) ec91635_4426_1_541 (ec91635_4426_1_1264 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (ec91635_4426_1_1264 P)

theorem ec91635_4426_1_1287 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1038459371706965525818691184606042048) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (ec91635_4426_1_1264 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525818691184606042048) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1038459371706965525818691184606042048) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (ec91635_4426_1_1264 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_541 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (ec91635_4426_1_1264 P)

theorem ec91635_4426_1_1288 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1038459371706965525818691184606042048) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (ec91635_4426_1_1264 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1038459371706965525818691184606042048) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1038459371706965525818691184606042048) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (ec91635_4426_1_1264 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_541 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (ec91635_4426_1_1264 P)

theorem ec91635_4426_1_1289 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec91635_4426_1_1285 P)

theorem ec91635_4426_1_1290 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1285 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1285 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec91635_4426_1_1285 P)

theorem ec91635_4426_1_1292 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1285 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1285 P) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec91635_4426_1_1285 P)

theorem ec91635_4426_1_1293 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1285 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1285 P) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1285 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec91635_4426_1_1285 P)

theorem ec91635_4426_1_1294 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1285 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1285 P) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec91635_4426_1_1285 P)

theorem ec91635_4426_1_1295 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1285 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1285 P) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec91635_4426_1_1285 P)

theorem ec91635_4426_1_1296 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1285 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1285 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec91635_4426_1_1285 P)

theorem ec91635_4426_1_1297 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec91635_4426_1_1285 P)

theorem ec91635_4426_1_1298 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1285 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1285 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec91635_4426_1_1285 P)

theorem ec91635_4426_1_1303 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8167000173667900) ec91635_4426_1_311 (ec91635_4426_1_1030 P) ec91635_4426_1_183 (ec91635_4426_1_919 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1063 P ec91635_4426_1_183 (ec91635_4426_1_37 P) (ec91635_4426_1_919 P) (ec91635_4426_1_1254 P)

theorem ec91635_4426_1_1304 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8167000173667900) ec91635_4426_1_311 (ec91635_4426_1_1030 P)) (ec91635_4426_1_37 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_311 ec91635_4426_1_183) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1059 P ec91635_4426_1_183 (ec91635_4426_1_37 P) (ec91635_4426_1_919 P) (ec91635_4426_1_1254 P)

theorem ec91635_4426_1_1307 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1285 P) ec91635_4426_1_371 ec91635_4426_1_632 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1285 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec91635_4426_1_371) (Nat.mul n ec91635_4426_1_632) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1290 P ec91635_4426_1_371 ec91635_4426_1_632

theorem ec91635_4426_1_1329 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8167000173667900) ec91635_4426_1_311 (ec91635_4426_1_1030 P) ec91635_4426_1_134 ec91635_4426_1_814 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1063 P ec91635_4426_1_134 (ec91635_4426_1_382 P) ec91635_4426_1_814 (ec91635_4426_1_1303 P)

@[reducible] noncomputable def ec91635_4426_1_1331 :
    Nat :=
  Nat.add ec91635_4426_1_1232 ec91635_4426_1_1257

theorem ec91635_4426_1_1332 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91635_4426_1_487 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40000000004) ec91635_4426_1_88 ec91635_4426_1_571 (Nat.add ec91635_4426_1_259 ec91635_4426_1_343) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91635_4426_1_487 (nat_lit 0) (ec91635_4426_1_93 ec91635_4426_1_28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec91635_4426_1_648) (ec91635_4426_1_647 ec91635_4426_1_28 ec91635_4426_1_487 ec91635_4426_1_215 ec91635_4426_1_662) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec91635_4426_1_648 ec91635_4426_1_259 ec91635_4426_1_343 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec91635_4426_1_648 ec91635_4426_1_202 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec91635_4426_1_648 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91635_4426_1_97 (nat_lit 0) ec91635_4426_1_127 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec91635_4426_1_648) (ec91635_4426_1_653 (nat_lit 1) ec91635_4426_1_97 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec91635_4426_1_1042) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec91635_4426_1_648 ec91635_4426_1_166 ec91635_4426_1_487 ec91635_4426_1_198 ec91635_4426_1_199 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec91635_4426_1_648 ec91635_4426_1_97 ec91635_4426_1_128 (nat_lit 10000000000) (ec91635_4426_1_647 (nat_lit 1) ec91635_4426_1_97 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec91635_4426_1_1042)) (ec91635_4426_1_653 ec91635_4426_1_28 ec91635_4426_1_487 ec91635_4426_1_215 ec91635_4426_1_662) ec91635_4426_1_772))

theorem ec91635_4426_1_1333 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91635_4426_1_37 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91635_4426_1_487 (ec91635_4426_1_37 P) ec91635_4426_1_1332 (ec91635_4426_1_25 P)

theorem ec91635_4426_1_1334 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec91635_4426_1_487) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_4426_1_37 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec91635_4426_1_487 (ec91635_4426_1_37 P) (ec91635_4426_1_25 P) ec91635_4426_1_1332

theorem ec91635_4426_1_1335 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_4426_1_37 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4426_1_37 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec91635_4426_1_37 P)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91635_4426_1_37 P) (ec91635_4426_1_1333 P))

theorem ec91635_4426_1_1336 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec91635_4426_1_37 P) ec91635_4426_1_76) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec91635_4426_1_294 P).1 (ec91635_4426_1_1333 P)

theorem ec91635_4426_1_1338 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8167000173667900) ec91635_4426_1_311 (ec91635_4426_1_1030 P) ec91635_4426_1_72 ec91635_4426_1_497 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1063 P ec91635_4426_1_72 ec91635_4426_1_487 ec91635_4426_1_497 (ec91635_4426_1_1329 P)

theorem ec91635_4426_1_1343 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8167000173667900) ec91635_4426_1_311 (ec91635_4426_1_1030 P) ec91635_4426_1_31 ec91635_4426_1_243 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1063 P ec91635_4426_1_31 ec91635_4426_1_371 ec91635_4426_1_243 (ec91635_4426_1_1338 P)

@[reducible] noncomputable def ec91635_4426_1_1344 :
    Nat :=
  Nat.add ec91635_4426_1_1261 ec91635_4426_1_1279

theorem ec91635_4426_1_1345 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8167000173667900) ec91635_4426_1_311 (ec91635_4426_1_1030 P)) ec91635_4426_1_97 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_311 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1059 P (nat_lit 1) ec91635_4426_1_97 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8167000173667900)) (ec91635_4426_1_1343 P)

theorem ec91635_4426_1_1356 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (ec91635_4426_1_1264 P) ec91635_4426_1_532 (ec91635_4426_1_1259 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1284 P ec91635_4426_1_532 (ec91635_4426_1_707 P) (ec91635_4426_1_1259 P) (ec91635_4426_1_1286 P)

theorem ec91635_4426_1_1359 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (ec91635_4426_1_1264 P) ec91635_4426_1_522 (ec91635_4426_1_1253 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1284 P ec91635_4426_1_522 (ec91635_4426_1_686 P) (ec91635_4426_1_1253 P) (ec91635_4426_1_1356 P)

theorem ec91635_4426_1_1362 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (ec91635_4426_1_1264 P) ec91635_4426_1_520 (ec91635_4426_1_1249 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1284 P ec91635_4426_1_520 (ec91635_4426_1_56 P) (ec91635_4426_1_1249 P) (ec91635_4426_1_1359 P)

theorem ec91635_4426_1_1364 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (ec91635_4426_1_1264 P) ec91635_4426_1_504 (ec91635_4426_1_1246 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1284 P ec91635_4426_1_504 (ec91635_4426_1_116 P) (ec91635_4426_1_1246 P) (ec91635_4426_1_1362 P)

theorem ec91635_4426_1_1368 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec91635_4426_1_593 (Nat.add ec91635_4426_1_501 ec91635_4426_1_821) (Bool.or Bool.true Bool.true) :=
  ec91635_4426_1_613 ec91635_4426_1_501 ec91635_4426_1_821 Bool.true Bool.true (ec91635_4426_1_609 ec91635_4426_1_485 Bool.true (nat_lit 12799) (ec91635_4426_1_610 ec91635_4426_1_162 ec91635_4426_1_106 ec91635_4426_1_309 ec91635_4426_1_349 (ec91635_4426_1_767 (nat_lit 69) ec91635_4426_1_1169) (ec91635_4426_1_615 ec91635_4426_1_62 ec91635_4426_1_332 (nat_lit 100) (ec91635_4426_1_594 ec91635_4426_1_135 ec91635_4426_1_62 ec91635_4426_1_453 ec91635_4426_1_602)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1076) ec91635_4426_1_122 ec91635_4426_1_546 (Nat.add ec91635_4426_1_403 ec91635_4426_1_432) ec91635_4426_1_162 ec91635_4426_1_106 (Nat.mul (nat_lit 69) ec91635_4426_1_200) (Nat.mul (nat_lit 100) ec91635_4426_1_285) (ec91635_4426_1_643 ec91635_4426_1_97 ec91635_4426_1_200 (nat_lit 69) (ec91635_4426_1_622 (nat_lit 1) ec91635_4426_1_97 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec91635_4426_1_1140)) (ec91635_4426_1_644 ec91635_4426_1_62 ec91635_4426_1_285 (nat_lit 100) (ec91635_4426_1_624 ec91635_4426_1_74 ec91635_4426_1_62 ec91635_4426_1_491 ec91635_4426_1_625)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec91635_4426_1_634 ec91635_4426_1_403 ec91635_4426_1_432 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec91635_4426_1_634 ec91635_4426_1_162 ec91635_4426_1_392 ec91635_4426_1_221 ec91635_4426_1_287 (ec91635_4426_1_644 ec91635_4426_1_97 ec91635_4426_1_181 (nat_lit 69) (ec91635_4426_1_624 (nat_lit 1) ec91635_4426_1_97 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec91635_4426_1_1140)) (ec91635_4426_1_643 ec91635_4426_1_371 ec91635_4426_1_222 (nat_lit 100) (ec91635_4426_1_622 ec91635_4426_1_36 ec91635_4426_1_371 ec91635_4426_1_225 ec91635_4426_1_1017)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec91635_4426_1_634 ec91635_4426_1_402 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec91635_4426_1_634 ec91635_4426_1_371 ec91635_4426_1_62 ec91635_4426_1_226 ec91635_4426_1_273 (ec91635_4426_1_624 ec91635_4426_1_36 ec91635_4426_1_371 ec91635_4426_1_225 ec91635_4426_1_1017) (ec91635_4426_1_622 ec91635_4426_1_74 ec91635_4426_1_62 ec91635_4426_1_491 ec91635_4426_1_625) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))))))) (ec91635_4426_1_613 ec91635_4426_1_464 ec91635_4426_1_556 Bool.true Bool.false (ec91635_4426_1_609 ec91635_4426_1_433 Bool.true (nat_lit 99) (ec91635_4426_1_610 ec91635_4426_1_150 ec91635_4426_1_99 ec91635_4426_1_303 ec91635_4426_1_291 (ec91635_4426_1_767 (nat_lit 20493) ec91635_4426_1_1169) (ec91635_4426_1_615 ec91635_4426_1_53 ec91635_4426_1_224 (nat_lit 1280) (ec91635_4426_1_594 (nat_lit 1) ec91635_4426_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec91635_4426_1_1168)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1382920) ec91635_4426_1_133 ec91635_4426_1_455 (Nat.add ec91635_4426_1_463 ec91635_4426_1_430) ec91635_4426_1_150 ec91635_4426_1_99 (Nat.mul (nat_lit 20493) ec91635_4426_1_238) (Nat.mul (nat_lit 1280) ec91635_4426_1_176) (ec91635_4426_1_513 ec91635_4426_1_97 ec91635_4426_1_238 (nat_lit 20493) (ec91635_4426_1_509 ec91635_4426_1_42 ec91635_4426_1_97 ec91635_4426_1_177 ec91635_4426_1_915)) (ec91635_4426_1_519 ec91635_4426_1_53 ec91635_4426_1_176 (nat_lit 1280) (ec91635_4426_1_507 (nat_lit 1) ec91635_4426_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec91635_4426_1_1040)) (nat_lit 9) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec91635_4426_1_511 ec91635_4426_1_463 ec91635_4426_1_430 Bool.true Bool.false (ec91635_4426_1_515 ec91635_4426_1_439 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec91635_4426_1_511 ec91635_4426_1_150 ec91635_4426_1_112 ec91635_4426_1_263 ec91635_4426_1_312 (ec91635_4426_1_519 ec91635_4426_1_97 ec91635_4426_1_252 (nat_lit 20493) (ec91635_4426_1_507 ec91635_4426_1_42 ec91635_4426_1_97 ec91635_4426_1_177 ec91635_4426_1_915)) (ec91635_4426_1_513 ec91635_4426_1_59 ec91635_4426_1_262 (nat_lit 12800) (ec91635_4426_1_509 ec91635_4426_1_82 ec91635_4426_1_59 ec91635_4426_1_365 ec91635_4426_1_512)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 503944) ec91635_4426_1_115 ec91635_4426_1_545 (Nat.add ec91635_4426_1_447 ec91635_4426_1_466) ec91635_4426_1_150 ec91635_4426_1_112 (Nat.mul (nat_lit 20493) ec91635_4426_1_190) (Nat.mul (nat_lit 12800) ec91635_4426_1_232) (ec91635_4426_1_645 ec91635_4426_1_97 ec91635_4426_1_190 (nat_lit 20493) (ec91635_4426_1_617 (nat_lit 1) ec91635_4426_1_97 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec91635_4426_1_1135)) (ec91635_4426_1_639 ec91635_4426_1_59 ec91635_4426_1_232 (nat_lit 12800) (ec91635_4426_1_618 ec91635_4426_1_22 ec91635_4426_1_59 ec91635_4426_1_230 ec91635_4426_1_1016)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec91635_4426_1_630 ec91635_4426_1_447 ec91635_4426_1_466 Bool.true Bool.false (ec91635_4426_1_642 ec91635_4426_1_420 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec91635_4426_1_630 ec91635_4426_1_162 ec91635_4426_1_392 ec91635_4426_1_236 ec91635_4426_1_320 (ec91635_4426_1_639 ec91635_4426_1_97 ec91635_4426_1_178 (nat_lit 69) (ec91635_4426_1_618 (nat_lit 1) ec91635_4426_1_97 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec91635_4426_1_1135)) (ec91635_4426_1_645 ec91635_4426_1_371 ec91635_4426_1_292 (nat_lit 100) (ec91635_4426_1_617 ec91635_4426_1_85 ec91635_4426_1_371 ec91635_4426_1_359 ec91635_4426_1_638)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec91635_4426_1_642 ec91635_4426_1_436 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec91635_4426_1_630 ec91635_4426_1_388 ec91635_4426_1_96 ec91635_4426_1_310 ec91635_4426_1_271 (ec91635_4426_1_639 ec91635_4426_1_371 ec91635_4426_1_264 (nat_lit 594) (ec91635_4426_1_618 ec91635_4426_1_85 ec91635_4426_1_371 ec91635_4426_1_359 ec91635_4426_1_638)) (ec91635_4426_1_645 ec91635_4426_1_59 ec91635_4426_1_241 (nat_lit 256) (ec91635_4426_1_617 ec91635_4426_1_22 ec91635_4426_1_59 ec91635_4426_1_230 ec91635_4426_1_1016)) ec91635_4426_1_261)))))) (ec91635_4426_1_515 ec91635_4426_1_406 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec91635_4426_1_511 ec91635_4426_1_108 ec91635_4426_1_53 ec91635_4426_1_298 ec91635_4426_1_203 (ec91635_4426_1_519 ec91635_4426_1_59 ec91635_4426_1_279 (nat_lit 10) (ec91635_4426_1_507 ec91635_4426_1_82 ec91635_4426_1_59 ec91635_4426_1_365 ec91635_4426_1_512)) (ec91635_4426_1_509 (nat_lit 1) ec91635_4426_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec91635_4426_1_1040) ec91635_4426_1_159)))))) (ec91635_4426_1_609 ec91635_4426_1_538 Bool.false (nat_lit 127999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec91635_4426_1_593 ec91635_4426_1_248 ec91635_4426_1_58 ec91635_4426_1_454 ec91635_4426_1_307 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec91635_4426_1_593 ec91635_4426_1_102 ec91635_4426_1_53 ec91635_4426_1_346 ec91635_4426_1_242 (ec91635_4426_1_614 ec91635_4426_1_62 ec91635_4426_1_336 (nat_lit 10) (ec91635_4426_1_599 ec91635_4426_1_135 ec91635_4426_1_62 ec91635_4426_1_453 ec91635_4426_1_602)) (ec91635_4426_1_599 (nat_lit 1) ec91635_4426_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec91635_4426_1_1168)) (ec91635_4426_1_594 ec91635_4426_1_70 ec91635_4426_1_58 ec91635_4426_1_360 ec91635_4426_1_1001) ec91635_4426_1_255)))

theorem ec91635_4426_1_1369 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1058 P) (Nat.add ec91635_4426_1_612 ec91635_4426_1_800) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1064 P ec91635_4426_1_612 ec91635_4426_1_800 Bool.false Bool.true (ec91635_4426_1_1068 P ec91635_4426_1_580 Bool.false (nat_lit 204799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec91635_4426_1_1058 P) (ec91635_4426_1_382 P) (ec91635_4426_1_124 P) ec91635_4426_1_394 ec91635_4426_1_442 (ec91635_4426_1_1061 P ec91635_4426_1_134 (ec91635_4426_1_382 P) ec91635_4426_1_814 (ec91635_4426_1_1303 P)) (ec91635_4426_1_1067 P (ec91635_4426_1_73 P) ec91635_4426_1_414 (nat_lit 200) (ec91635_4426_1_1059 P ec91635_4426_1_218 (ec91635_4426_1_73 P) (ec91635_4426_1_945 P) (ec91635_4426_1_1218 P))) (ec91635_4426_1_296 P))) (ec91635_4426_1_1068 P ec91635_4426_1_769 Bool.true (nat_lit 624) (ec91635_4426_1_1070 P (ec91635_4426_1_125 P) (ec91635_4426_1_254 P) ec91635_4426_1_435 ec91635_4426_1_535 (ec91635_4426_1_1071 P (ec91635_4426_1_73 P) ec91635_4426_1_424 (nat_lit 65536) (ec91635_4426_1_1061 P ec91635_4426_1_218 (ec91635_4426_1_73 P) (ec91635_4426_1_945 P) (ec91635_4426_1_1218 P))) (ec91635_4426_1_1066 P (ec91635_4426_1_37 P) ec91635_4426_1_148 ec91635_4426_1_401 ec91635_4426_1_351 (ec91635_4426_1_1304 P) (ec91635_4426_1_1098 P (nat_lit 1048576) (ec91635_4426_1_1345 P))) (ec91635_4426_1_1335 P)))

theorem ec91635_4426_1_1378 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (ec91635_4426_1_1264 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_4426_1_705 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_541 ec91635_4426_1_496) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1287 P ec91635_4426_1_496 (ec91635_4426_1_705 P) (ec91635_4426_1_1235 P) (ec91635_4426_1_1364 P)

theorem ec91635_4426_1_1379 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (ec91635_4426_1_1264 P) ec91635_4426_1_496 (ec91635_4426_1_1235 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1284 P ec91635_4426_1_496 (ec91635_4426_1_705 P) (ec91635_4426_1_1235 P) (ec91635_4426_1_1364 P)

theorem ec91635_4426_1_1380 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (ec91635_4426_1_1264 P)) (ec91635_4426_1_705 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_541 ec91635_4426_1_496) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1288 P ec91635_4426_1_496 (ec91635_4426_1_705 P) (ec91635_4426_1_1235 P) (ec91635_4426_1_1364 P)

theorem ec91635_4426_1_1381 :
    @LT.lt.{0} Real Real.instLT ec91635_4426_1_164 ec91635_4426_1_101 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 17874000) ec91635_4426_1_182 ec91635_4426_1_527 (Nat.add ec91635_4426_1_501 ec91635_4426_1_821) ec91635_4426_1_164 ec91635_4426_1_101 (Nat.mul (nat_lit 5865) ec91635_4426_1_275) (Nat.mul (nat_lit 256) ec91635_4426_1_304) (ec91635_4426_1_615 ec91635_4426_1_97 ec91635_4426_1_275 (nat_lit 5865) (ec91635_4426_1_594 ec91635_4426_1_32 ec91635_4426_1_97 ec91635_4426_1_204 ec91635_4426_1_1136)) (ec91635_4426_1_614 ec91635_4426_1_58 ec91635_4426_1_304 (nat_lit 256) (ec91635_4426_1_599 ec91635_4426_1_70 ec91635_4426_1_58 ec91635_4426_1_360 ec91635_4426_1_1001)) (nat_lit 499) (@Eq.refl.{1} Bool Bool.true) ec91635_4426_1_1368

theorem ec91635_4426_1_1384 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1058 P) (Nat.add ec91635_4426_1_555 ec91635_4426_1_729) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1064 P ec91635_4426_1_555 ec91635_4426_1_729 Bool.false Bool.true (ec91635_4426_1_1068 P ec91635_4426_1_540 Bool.false (nat_lit 204174) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec91635_4426_1_1058 P) ec91635_4426_1_487 (ec91635_4426_1_37 P) ec91635_4426_1_367 ec91635_4426_1_401 (ec91635_4426_1_1061 P ec91635_4426_1_72 ec91635_4426_1_487 ec91635_4426_1_497 (ec91635_4426_1_1329 P)) (ec91635_4426_1_1304 P) (ec91635_4426_1_25 P))) (ec91635_4426_1_1064 P ec91635_4426_1_379 ec91635_4426_1_530 Bool.true Bool.true (ec91635_4426_1_1068 P ec91635_4426_1_342 Bool.true (nat_lit 2041749343493119) (ec91635_4426_1_1070 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91635_4426_1_97 (nat_lit 0) ec91635_4426_1_338 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec91635_4426_1_1058 P)) (ec91635_4426_1_1345 P) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec91635_4426_1_1068 P ec91635_4426_1_517 Bool.true (nat_lit 16383) (ec91635_4426_1_1070 P ec91635_4426_1_392 ec91635_4426_1_146 ec91635_4426_1_377 ec91635_4426_1_355 (ec91635_4426_1_1071 P ec91635_4426_1_371 ec91635_4426_1_350 (nat_lit 100) (ec91635_4426_1_1061 P ec91635_4426_1_31 ec91635_4426_1_371 ec91635_4426_1_243 (ec91635_4426_1_1338 P))) (ec91635_4426_1_1098 P (nat_lit 70) (ec91635_4426_1_1345 P)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)))

theorem ec91635_4426_1_1387 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_551 (ec91635_4426_1_1311 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_4426_1_116 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_551 ec91635_4426_1_518) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1316 P ec91635_4426_1_518 (ec91635_4426_1_116 P) (ec91635_4426_1_1280 P) (ec91635_4426_1_1365 P)

theorem ec91635_4426_1_1389 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec91635_4426_1_762 (Nat.add ec91635_4426_1_217 ec91635_4426_1_302) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec91635_4426_1_762 ec91635_4426_1_164 ec91635_4426_1_101 ec91635_4426_1_217 ec91635_4426_1_302 (ec91635_4426_1_781 ec91635_4426_1_97 ec91635_4426_1_192 (nat_lit 5865) (ec91635_4426_1_760 (nat_lit 1) ec91635_4426_1_97 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec91635_4426_1_1177)) (ec91635_4426_1_779 ec91635_4426_1_58 ec91635_4426_1_272 (nat_lit 256) (ec91635_4426_1_758 ec91635_4426_1_87 ec91635_4426_1_58 ec91635_4426_1_592 ec91635_4426_1_757)) ec91635_4426_1_1381

theorem ec91635_4426_1_1391 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec91635_4426_1_762 ec91635_4426_1_429 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec91635_4426_1_762 (Nat.add ec91635_4426_1_422 ec91635_4426_1_429) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec91635_4426_1_762 ec91635_4426_1_422 ec91635_4426_1_429 Bool.true Bool.false ec91635_4426_1_1389

theorem ec91635_4426_1_1392 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1058 P) ec91635_4426_1_1138 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1058 P) (Nat.add ec91635_4426_1_930 ec91635_4426_1_1138) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1064 P ec91635_4426_1_930 ec91635_4426_1_1138 Bool.true Bool.true (ec91635_4426_1_1384 P)

theorem ec91635_4426_1_1399 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (ec91635_4426_1_1264 P) ec91635_4426_1_483 (ec91635_4426_1_1230 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1284 P ec91635_4426_1_483 ec91635_4426_1_59 (ec91635_4426_1_1230 P) (ec91635_4426_1_1379 P)

theorem ec91635_4426_1_1400 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (ec91635_4426_1_1264 P)) ec91635_4426_1_59 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_541 ec91635_4426_1_483) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1288 P ec91635_4426_1_483 ec91635_4426_1_59 (ec91635_4426_1_1230 P) (ec91635_4426_1_1379 P)

theorem ec91635_4426_1_1401 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec91635_4426_1_762 (Nat.add ec91635_4426_1_422 ec91635_4426_1_429) (Bool.or Bool.true Bool.false) :=
  ec91635_4426_1_1391 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec91635_4426_1_762 ec91635_4426_1_413 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec91635_4426_1_762 ec91635_4426_1_58 ec91635_4426_1_499 ec91635_4426_1_288 ec91635_4426_1_240 (ec91635_4426_1_760 ec91635_4426_1_87 ec91635_4426_1_58 ec91635_4426_1_592 ec91635_4426_1_757) (ec91635_4426_1_758 ec91635_4426_1_12 ec91635_4426_1_499 ec91635_4426_1_253 ec91635_4426_1_1105) ec91635_4426_1_740))

theorem ec91635_4426_1_1402 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1313 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91635_4426_1_116 P))) (Nat.mul (nat_lit 65536) ec91635_4426_1_861) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1324 P (ec91635_4426_1_116 P) ec91635_4426_1_861 (nat_lit 65536) (ec91635_4426_1_1387 P)

theorem ec91635_4426_1_1405 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1285 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec91635_4426_1_59) (Nat.mul (nat_lit 256) ec91635_4426_1_824) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1290 P ec91635_4426_1_59 ec91635_4426_1_824 (nat_lit 256) (ec91635_4426_1_1400 P)

theorem ec91635_4426_1_1407 :
    @LT.lt.{0} Real Real.instLT ec91635_4426_1_164 ec91635_4426_1_508 :=
  ec91635_4426_1_195 ec91635_4426_1_716 ec91635_4426_1_611 ec91635_4426_1_164 ec91635_4426_1_508 ec91635_4426_1_237 ec91635_4426_1_293 (ec91635_4426_1_779 ec91635_4426_1_97 ec91635_4426_1_185 (nat_lit 5865) (ec91635_4426_1_758 (nat_lit 1) ec91635_4426_1_97 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec91635_4426_1_1177)) (ec91635_4426_1_781 ec91635_4426_1_499 ec91635_4426_1_229 (nat_lit 256) (ec91635_4426_1_760 ec91635_4426_1_12 ec91635_4426_1_499 ec91635_4426_1_253 ec91635_4426_1_1105)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) ec91635_4426_1_1401

theorem ec91635_4426_1_1413 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_551 (ec91635_4426_1_1311 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_4426_1_750 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_551 ec91635_4426_1_503) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1316 P ec91635_4426_1_503 (ec91635_4426_1_750 P) (ec91635_4426_1_1262 P) (ec91635_4426_1_1388 P)

theorem ec91635_4426_1_1415 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (ec91635_4426_1_1264 P) ec91635_4426_1_470 (ec91635_4426_1_1223 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1284 P ec91635_4426_1_470 (ec91635_4426_1_89 P) (ec91635_4426_1_1223 P) (ec91635_4426_1_1399 P)

theorem ec91635_4426_1_1416 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (ec91635_4426_1_1264 P)) (ec91635_4426_1_89 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_541 ec91635_4426_1_470) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1288 P ec91635_4426_1_470 (ec91635_4426_1_89 P) (ec91635_4426_1_1223 P) (ec91635_4426_1_1399 P)

theorem ec91635_4426_1_1420 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1313 P) (ec91635_4426_1_295 P) ec91635_4426_1_953 → @LT.lt.{0} Real Real.instLT (ec91635_4426_1_189 P) (ec91635_4426_1_295 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_872 ec91635_4426_1_953) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1326 P (ec91635_4426_1_189 P) (ec91635_4426_1_295 P) ec91635_4426_1_872 ec91635_4426_1_953 (ec91635_4426_1_1402 P)

theorem ec91635_4426_1_1421 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_764 P) (Nat.add ec91635_4426_1_217 ec91635_4426_1_302) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec91635_4426_1_764 P) ec91635_4426_1_164 ec91635_4426_1_508 ec91635_4426_1_217 ec91635_4426_1_302 (ec91635_4426_1_787 P ec91635_4426_1_97 ec91635_4426_1_192 (nat_lit 5865) (ec91635_4426_1_765 P (nat_lit 1) ec91635_4426_1_97 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec91635_4426_1_1166 P))) (ec91635_4426_1_786 P ec91635_4426_1_499 ec91635_4426_1_272 (nat_lit 256) (ec91635_4426_1_771 P ec91635_4426_1_87 ec91635_4426_1_499 (ec91635_4426_1_370 P) (ec91635_4426_1_774 P))) ec91635_4426_1_1407

theorem ec91635_4426_1_1423 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_764 P) ec91635_4426_1_429 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_764 P) (Nat.add ec91635_4426_1_422 ec91635_4426_1_429) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec91635_4426_1_764 P) ec91635_4426_1_422 ec91635_4426_1_429 Bool.true Bool.false (ec91635_4426_1_1421 P)

theorem ec91635_4426_1_1426 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1313 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec91635_4426_1_750 P))) (Nat.mul (nat_lit 256) ec91635_4426_1_853) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1324 P (ec91635_4426_1_750 P) ec91635_4426_1_853 (nat_lit 256) (ec91635_4426_1_1413 P)

theorem ec91635_4426_1_1431 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (ec91635_4426_1_1264 P) ec91635_4426_1_462 (ec91635_4426_1_1217 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1284 P ec91635_4426_1_462 ec91635_4426_1_53 (ec91635_4426_1_1217 P) (ec91635_4426_1_1415 P)

theorem ec91635_4426_1_1439 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1313 P) (ec91635_4426_1_748 P) ec91635_4426_1_731 → @LT.lt.{0} Real Real.instLT (ec91635_4426_1_763 P) (ec91635_4426_1_748 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_860 ec91635_4426_1_731) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1326 P (ec91635_4426_1_763 P) (ec91635_4426_1_748 P) ec91635_4426_1_860 ec91635_4426_1_731 (ec91635_4426_1_1426 P)

theorem ec91635_4426_1_1443 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_764 P) (Nat.add ec91635_4426_1_422 ec91635_4426_1_429) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1423 P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec91635_4426_1_764 P) ec91635_4426_1_413 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec91635_4426_1_764 P) ec91635_4426_1_499 (ec91635_4426_1_73 P) ec91635_4426_1_288 ec91635_4426_1_240 (ec91635_4426_1_765 P ec91635_4426_1_87 ec91635_4426_1_499 (ec91635_4426_1_370 P) (ec91635_4426_1_774 P)) (ec91635_4426_1_771 P ec91635_4426_1_12 (ec91635_4426_1_73 P) ec91635_4426_1_253 (ec91635_4426_1_1109 P)) (ec91635_4426_1_1334 P)))

theorem ec91635_4426_1_1444 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec91635_4426_1_116 P) (ec91635_4426_1_56 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_854 ec91635_4426_1_845) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1294 P (ec91635_4426_1_56 P) (ec91635_4426_1_116 P) ec91635_4426_1_854 ec91635_4426_1_845 (ec91635_4426_1_1287 P ec91635_4426_1_520 (ec91635_4426_1_56 P) (ec91635_4426_1_1249 P) (ec91635_4426_1_1359 P)) (ec91635_4426_1_1288 P ec91635_4426_1_504 (ec91635_4426_1_116 P) (ec91635_4426_1_1246 P) (ec91635_4426_1_1362 P))

theorem ec91635_4426_1_1445 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_854 ec91635_4426_1_845) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1444 P (ec91635_4426_1_91 P)

theorem ec91635_4426_1_1448 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (ec91635_4426_1_1264 P) ec91635_4426_1_441 (ec91635_4426_1_1210 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1284 P ec91635_4426_1_441 (ec91635_4426_1_90 P) (ec91635_4426_1_1210 P) (ec91635_4426_1_1431 P)

theorem ec91635_4426_1_1449 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec91635_4426_1_705 P) (ec91635_4426_1_686 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_868 ec91635_4426_1_837) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1294 P (ec91635_4426_1_686 P) (ec91635_4426_1_705 P) ec91635_4426_1_868 ec91635_4426_1_837 (ec91635_4426_1_1287 P ec91635_4426_1_522 (ec91635_4426_1_686 P) (ec91635_4426_1_1253 P) (ec91635_4426_1_1356 P)) (ec91635_4426_1_1380 P)

theorem ec91635_4426_1_1450 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_868 ec91635_4426_1_837) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1449 P (ec91635_4426_1_700 P)

theorem ec91635_4426_1_1451 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1058 P) (Nat.add ec91635_4426_1_907 ec91635_4426_1_960) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1064 P ec91635_4426_1_907 ec91635_4426_1_960 Bool.false Bool.true (ec91635_4426_1_1064 P ec91635_4426_1_526 ec91635_4426_1_640 Bool.false Bool.false (ec91635_4426_1_1068 P ec91635_4426_1_514 Bool.false (nat_lit 204174) (ec91635_4426_1_1069 P ec91635_4426_1_166 ec91635_4426_1_487 ec91635_4426_1_357 ec91635_4426_1_372 (ec91635_4426_1_1071 P ec91635_4426_1_97 ec91635_4426_1_328 (nat_lit 10000000000) (ec91635_4426_1_1061 P (nat_lit 1) ec91635_4426_1_97 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8167000173667900)) (ec91635_4426_1_1343 P))) (ec91635_4426_1_1059 P ec91635_4426_1_72 ec91635_4426_1_487 ec91635_4426_1_497 (ec91635_4426_1_1329 P)) ec91635_4426_1_772)) (ec91635_4426_1_1068 P ec91635_4426_1_596 Bool.false (nat_lit 204799) (ec91635_4426_1_1069 P (ec91635_4426_1_37 P) (ec91635_4426_1_103 P) ec91635_4426_1_408 ec91635_4426_1_437 (ec91635_4426_1_1061 P ec91635_4426_1_183 (ec91635_4426_1_37 P) (ec91635_4426_1_919 P) (ec91635_4426_1_1254 P)) (ec91635_4426_1_1059 P ec91635_4426_1_267 (ec91635_4426_1_103 P) (ec91635_4426_1_980 P) (ec91635_4426_1_1060 P)) (ec91635_4426_1_63 P)))) (ec91635_4426_1_1369 P)

theorem ec91635_4426_1_1452 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec91635_4426_1_164 (ec91635_4426_1_118 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_195 (ec91635_4426_1_718 P) ec91635_4426_1_611 ec91635_4426_1_164 (ec91635_4426_1_118 P) ec91635_4426_1_237 ec91635_4426_1_293 (ec91635_4426_1_786 P ec91635_4426_1_97 ec91635_4426_1_185 (nat_lit 5865) (ec91635_4426_1_771 P (nat_lit 1) ec91635_4426_1_97 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec91635_4426_1_1166 P))) (ec91635_4426_1_787 P (ec91635_4426_1_73 P) ec91635_4426_1_229 (nat_lit 256) (ec91635_4426_1_765 P ec91635_4426_1_12 (ec91635_4426_1_73 P) ec91635_4426_1_253 (ec91635_4426_1_1109 P))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec91635_4426_1_1443 P)

theorem ec91635_4426_1_1457 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.mul (Nat.succ (nat_lit 14073748835532799)) ec91635_4426_1_1049) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1289 P ec91635_4426_1_1049 Bool.false (nat_lit 14073748835532799) (ec91635_4426_1_1445 P)

theorem ec91635_4426_1_1461 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.mul (Nat.succ (nat_lit 24)) ec91635_4426_1_1050) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1289 P ec91635_4426_1_1050 Bool.false (nat_lit 24) (ec91635_4426_1_1450 P)

theorem ec91635_4426_1_1466 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (ec91635_4426_1_1264 P) ec91635_4426_1_416 (ec91635_4426_1_1202 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1284 P ec91635_4426_1_416 ec91635_4426_1_62 (ec91635_4426_1_1202 P) (ec91635_4426_1_1448 P)

theorem ec91635_4426_1_1468 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_652 P) (Nat.add ec91635_4426_1_239 ec91635_4426_1_299) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec91635_4426_1_652 P) ec91635_4426_1_164 (ec91635_4426_1_118 P) ec91635_4426_1_239 ec91635_4426_1_299 (ec91635_4426_1_673 P ec91635_4426_1_97 ec91635_4426_1_173 (nat_lit 5865) (ec91635_4426_1_659 P (nat_lit 1) ec91635_4426_1_97 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4897824)) (ec91635_4426_1_1146 P))) (ec91635_4426_1_672 P (ec91635_4426_1_73 P) ec91635_4426_1_277 (nat_lit 256) (ec91635_4426_1_655 P ec91635_4426_1_78 (ec91635_4426_1_73 P) (ec91635_4426_1_500 P) (ec91635_4426_1_651 P))) (ec91635_4426_1_1452 P)

theorem ec91635_4426_1_1469 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_652 P) (Nat.mul (Nat.succ (nat_lit 199)) ec91635_4426_1_417) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_670 P ec91635_4426_1_417 Bool.true (nat_lit 199) (ec91635_4426_1_1468 P)

theorem ec91635_4426_1_1470 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_652 P) ec91635_4426_1_449 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_652 P) (Nat.add ec91635_4426_1_448 ec91635_4426_1_449) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec91635_4426_1_652 P) ec91635_4426_1_448 ec91635_4426_1_449 Bool.true Bool.false (ec91635_4426_1_1469 P)

theorem ec91635_4426_1_1473 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_652 P) (Nat.add ec91635_4426_1_448 ec91635_4426_1_449) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1470 P (ec91635_4426_1_670 P ec91635_4426_1_418 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec91635_4426_1_652 P) (ec91635_4426_1_124 P) (ec91635_4426_1_382 P) ec91635_4426_1_308 ec91635_4426_1_250 (ec91635_4426_1_673 P (ec91635_4426_1_73 P) ec91635_4426_1_269 (nat_lit 200) (ec91635_4426_1_659 P ec91635_4426_1_78 (ec91635_4426_1_73 P) (ec91635_4426_1_500 P) (ec91635_4426_1_651 P))) (ec91635_4426_1_655 P ec91635_4426_1_16 (ec91635_4426_1_382 P) ec91635_4426_1_251 (ec91635_4426_1_1037 P)) (ec91635_4426_1_296 P)))

theorem ec91635_4426_1_1474 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) ec91635_4426_1_1056 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_1057 ec91635_4426_1_1056) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1297 P ec91635_4426_1_1057 ec91635_4426_1_1056 Bool.false Bool.false (ec91635_4426_1_1457 P)

theorem ec91635_4426_1_1481 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (ec91635_4426_1_1264 P) ec91635_4426_1_412 (ec91635_4426_1_1193 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1284 P ec91635_4426_1_412 (ec91635_4426_1_153 P) (ec91635_4426_1_1193 P) (ec91635_4426_1_1466 P)

theorem ec91635_4426_1_1488 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec91635_4426_1_143 (ec91635_4426_1_400 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4897824) ec91635_4426_1_117 (ec91635_4426_1_559 P) (Nat.add ec91635_4426_1_448 ec91635_4426_1_449) ec91635_4426_1_143 (ec91635_4426_1_400 P) (Nat.mul (nat_lit 146625) ec91635_4426_1_174) (Nat.mul (nat_lit 32) ec91635_4426_1_245) (ec91635_4426_1_672 P ec91635_4426_1_97 ec91635_4426_1_174 (nat_lit 146625) (ec91635_4426_1_655 P (nat_lit 1) ec91635_4426_1_97 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4897824)) (ec91635_4426_1_1146 P))) (ec91635_4426_1_673 P (ec91635_4426_1_382 P) ec91635_4426_1_245 (nat_lit 32) (ec91635_4426_1_659 P ec91635_4426_1_16 (ec91635_4426_1_382 P) ec91635_4426_1_251 (ec91635_4426_1_1037 P))) (nat_lit 7) (@Eq.refl.{1} Bool Bool.true) (ec91635_4426_1_1473 P)

theorem ec91635_4426_1_1496 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (ec91635_4426_1_1264 P) ec91635_4426_1_387 (ec91635_4426_1_1186 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1284 P ec91635_4426_1_387 ec91635_4426_1_58 (ec91635_4426_1_1186 P) (ec91635_4426_1_1481 P)

theorem ec91635_4426_1_1500 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_878 P) (Nat.add ec91635_4426_1_280 ec91635_4426_1_354) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_882 P ec91635_4426_1_143 (ec91635_4426_1_400 P) ec91635_4426_1_280 ec91635_4426_1_354 (ec91635_4426_1_884 P ec91635_4426_1_97 ec91635_4426_1_231 (nat_lit 146625) (ec91635_4426_1_877 P (nat_lit 1) ec91635_4426_1_97 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5949480)) (ec91635_4426_1_1220 P))) (ec91635_4426_1_890 P (ec91635_4426_1_382 P) ec91635_4426_1_333 (nat_lit 32) (ec91635_4426_1_880 P ec91635_4426_1_114 (ec91635_4426_1_382 P) ec91635_4426_1_572 (ec91635_4426_1_879 P))) (ec91635_4426_1_1488 P)

theorem ec91635_4426_1_1503 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_878 P) (Nat.mul (Nat.succ (nat_lit 9)) ec91635_4426_1_473) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_885 P ec91635_4426_1_473 Bool.true (nat_lit 9) (ec91635_4426_1_1500 P)

theorem ec91635_4426_1_1506 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_878 P) ec91635_4426_1_325 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_878 P) (Nat.add ec91635_4426_1_488 ec91635_4426_1_325) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_888 P ec91635_4426_1_488 ec91635_4426_1_325 Bool.true Bool.true (ec91635_4426_1_1503 P)

theorem ec91635_4426_1_1509 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_551 (ec91635_4426_1_1311 P)) (ec91635_4426_1_119 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_551 ec91635_4426_1_452) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1314 P ec91635_4426_1_452 (ec91635_4426_1_119 P) (ec91635_4426_1_1238 P) (ec91635_4426_1_1486 P)

theorem ec91635_4426_1_1519 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (ec91635_4426_1_1264 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_541 ec91635_4426_1_376) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1287 P ec91635_4426_1_376 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) (ec91635_4426_1_1181 P) (ec91635_4426_1_1496 P)

theorem ec91635_4426_1_1521 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (ec91635_4426_1_1264 P) ec91635_4426_1_376 (ec91635_4426_1_1181 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1284 P ec91635_4426_1_376 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) (ec91635_4426_1_1181 P) (ec91635_4426_1_1496 P)

theorem ec91635_4426_1_1522 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_878 P) (Nat.add ec91635_4426_1_488 ec91635_4426_1_325) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1506 P (ec91635_4426_1_885 P ec91635_4426_1_265 Bool.true (nat_lit 1451913) (ec91635_4426_1_882 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91635_4426_1_97 (nat_lit 0) ec91635_4426_1_220 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec91635_4426_1_878 P)) (ec91635_4426_1_1234 P) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

theorem ec91635_4426_1_1529 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1313 P) ec91635_4426_1_148 ec91635_4426_1_603 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1313 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4426_1_119 P) ec91635_4426_1_148) (Nat.add ec91635_4426_1_820 ec91635_4426_1_603) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1327 P (ec91635_4426_1_119 P) ec91635_4426_1_148 ec91635_4426_1_820 ec91635_4426_1_603 (ec91635_4426_1_1509 P)

theorem ec91635_4426_1_1532 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1285 P) (ec91635_4426_1_89 P) ec91635_4426_1_817 → @Eq.{1} Real (ec91635_4426_1_89 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_735 ec91635_4426_1_817) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1294 P (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) (ec91635_4426_1_89 P) ec91635_4426_1_735 ec91635_4426_1_817 (ec91635_4426_1_1519 P)

theorem ec91635_4426_1_1534 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (ec91635_4426_1_1264 P) ec91635_4426_1_358 (ec91635_4426_1_1160 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1284 P ec91635_4426_1_358 ec91635_4426_1_499 (ec91635_4426_1_1160 P) (ec91635_4426_1_1521 P)

theorem ec91635_4426_1_1536 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_551 (ec91635_4426_1_1311 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_4426_1_211 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_551 ec91635_4426_1_434) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1316 P ec91635_4426_1_434 (ec91635_4426_1_211 P) (ec91635_4426_1_1233 P) (ec91635_4426_1_1510 P)

theorem ec91635_4426_1_1547 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (ec91635_4426_1_1264 P) ec91635_4426_1_331 (ec91635_4426_1_1152 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1284 P ec91635_4426_1_331 (ec91635_4426_1_98 P) (ec91635_4426_1_1152 P) (ec91635_4426_1_1534 P)

theorem ec91635_4426_1_1551 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1313 P) (ec91635_4426_1_54 P) ec91635_4426_1_844 → @LE.le.{0} Real Real.instLE (ec91635_4426_1_211 P) (ec91635_4426_1_54 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_803 ec91635_4426_1_844) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1321 P (ec91635_4426_1_211 P) (ec91635_4426_1_54 P) ec91635_4426_1_803 ec91635_4426_1_844 (ec91635_4426_1_1536 P)

theorem ec91635_4426_1_1557 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_551 (ec91635_4426_1_1311 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_4426_1_89 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_551 ec91635_4426_1_415) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1316 P ec91635_4426_1_415 (ec91635_4426_1_89 P) (ec91635_4426_1_1229 P) (ec91635_4426_1_1538 P)

theorem ec91635_4426_1_1560 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_878 P) (Nat.add ec91635_4426_1_575 ec91635_4426_1_579) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_888 P ec91635_4426_1_575 ec91635_4426_1_579 Bool.true Bool.true (ec91635_4426_1_888 P ec91635_4426_1_340 ec91635_4426_1_476 Bool.false Bool.true (ec91635_4426_1_885 P ec91635_4426_1_315 Bool.false (nat_lit 319) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec91635_4426_1_878 P) ec91635_4426_1_152 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91635_4426_1_284 (nat_lit 0) (ec91635_4426_1_877 P ec91635_4426_1_39 ec91635_4426_1_152 ec91635_4426_1_249 (ec91635_4426_1_1194 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec91635_4426_1_878 P)) ec91635_4426_1_260)) (ec91635_4426_1_885 P ec91635_4426_1_457 Bool.true (nat_lit 2047) (ec91635_4426_1_882 P ec91635_4426_1_391 ec91635_4426_1_157 ec91635_4426_1_327 ec91635_4426_1_283 (ec91635_4426_1_884 P ec91635_4426_1_371 ec91635_4426_1_317 (nat_lit 10) (ec91635_4426_1_877 P ec91635_4426_1_86 ec91635_4426_1_371 ec91635_4426_1_399 (ec91635_4426_1_1148 P))) (ec91635_4426_1_890 P ec91635_4426_1_97 ec91635_4426_1_220 (nat_lit 7) (ec91635_4426_1_1234 P)) ec91635_4426_1_1282))) (ec91635_4426_1_1522 P)

theorem ec91635_4426_1_1564 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (ec91635_4426_1_1264 P) ec91635_4426_1_306 (ec91635_4426_1_1141 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1284 P ec91635_4426_1_306 (ec91635_4426_1_73 P) (ec91635_4426_1_1141 P) (ec91635_4426_1_1547 P)

theorem ec91635_4426_1_1572 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1313 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91635_4426_1_89 P))) (Nat.mul (nat_lit 65536) ec91635_4426_1_790) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1324 P (ec91635_4426_1_89 P) ec91635_4426_1_790 (nat_lit 65536) (ec91635_4426_1_1557 P)

theorem ec91635_4426_1_1575 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_551 (ec91635_4426_1_1311 P)) (ec91635_4426_1_90 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_551 ec91635_4426_1_407) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1314 P ec91635_4426_1_407 (ec91635_4426_1_90 P) (ec91635_4426_1_1224 P) (ec91635_4426_1_1559 P)

theorem ec91635_4426_1_1578 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (ec91635_4426_1_1264 P) ec91635_4426_1_289 (ec91635_4426_1_1110 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1284 P ec91635_4426_1_289 (ec91635_4426_1_382 P) (ec91635_4426_1_1110 P) (ec91635_4426_1_1564 P)

theorem ec91635_4426_1_1580 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec91635_4426_1_465 (ec91635_4426_1_382 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 5949480) ec91635_4426_1_196 (ec91635_4426_1_826 P) (Nat.add ec91635_4426_1_575 ec91635_4426_1_579) ec91635_4426_1_465 (ec91635_4426_1_382 P) (Nat.add ec91635_4426_1_278 ec91635_4426_1_337) (ec91635_4426_1_212 ec91635_4426_1_114) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec91635_4426_1_878 P) ec91635_4426_1_152 ec91635_4426_1_389 ec91635_4426_1_278 ec91635_4426_1_337 (ec91635_4426_1_880 P ec91635_4426_1_39 ec91635_4426_1_152 ec91635_4426_1_249 (ec91635_4426_1_1194 P)) (ec91635_4426_1_890 P ec91635_4426_1_371 ec91635_4426_1_313 (nat_lit 64) (ec91635_4426_1_880 P ec91635_4426_1_86 ec91635_4426_1_371 ec91635_4426_1_399 (ec91635_4426_1_1148 P)))) (ec91635_4426_1_877 P ec91635_4426_1_114 (ec91635_4426_1_382 P) ec91635_4426_1_572 (ec91635_4426_1_879 P)) (nat_lit 319) (@Eq.refl.{1} Bool Bool.true) (ec91635_4426_1_1560 P)

theorem ec91635_4426_1_1586 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1058 P) (Nat.add ec91635_4426_1_930 ec91635_4426_1_1138) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1392 P (ec91635_4426_1_1451 P)

theorem ec91635_4426_1_1587 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1313 P) (ec91635_4426_1_257 P) ec91635_4426_1_933 → @LT.lt.{0} Real Real.instLT (ec91635_4426_1_139 P) (ec91635_4426_1_257 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_808 ec91635_4426_1_933) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1326 P (ec91635_4426_1_139 P) (ec91635_4426_1_257 P) ec91635_4426_1_808 ec91635_4426_1_933 (ec91635_4426_1_1572 P)

theorem ec91635_4426_1_1589 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (ec91635_4426_1_1264 P) ec91635_4426_1_247 (ec91635_4426_1_1086 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1284 P ec91635_4426_1_247 (ec91635_4426_1_151 P) (ec91635_4426_1_1086 P) (ec91635_4426_1_1578 P)

theorem ec91635_4426_1_1592 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1313 P) ec91635_4426_1_148 ec91635_4426_1_603 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1313 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4426_1_90 P) ec91635_4426_1_148) (Nat.add ec91635_4426_1_766 ec91635_4426_1_603) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1327 P (ec91635_4426_1_90 P) ec91635_4426_1_148 ec91635_4426_1_766 ec91635_4426_1_603 (ec91635_4426_1_1575 P)

theorem ec91635_4426_1_1603 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_551 (ec91635_4426_1_1311 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_4426_1_153 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_551 ec91635_4426_1_395) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1316 P ec91635_4426_1_395 (ec91635_4426_1_153 P) (ec91635_4426_1_1219 P) (ec91635_4426_1_1574 P)

theorem ec91635_4426_1_1605 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec91635_4426_1_364 P) ec91635_4426_1_144 → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec91635_4426_1_364 P) ec91635_4426_1_144) (ec91635_4426_1_382 P) ec91635_4426_1_465 (ec91635_4426_1_110 (ec91635_4426_1_364 P) ec91635_4426_1_97 (ec91635_4426_1_1336 P)) (ec91635_4426_1_1580 P)

theorem ec91635_4426_1_1606 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec91635_4426_1_144 (ec91635_4426_1_364 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_375 P ec91635_4426_1_144 (ec91635_4426_1_1605 P)

theorem ec91635_4426_1_1608 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (ec91635_4426_1_1264 P)) ec91635_4426_1_371 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_541 ec91635_4426_1_197) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1288 P ec91635_4426_1_197 ec91635_4426_1_371 (ec91635_4426_1_1024 P) (ec91635_4426_1_1589 P)

theorem ec91635_4426_1_1609 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (ec91635_4426_1_1264 P) ec91635_4426_1_197 (ec91635_4426_1_1024 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1284 P ec91635_4426_1_197 ec91635_4426_1_371 (ec91635_4426_1_1024 P) (ec91635_4426_1_1589 P)

theorem ec91635_4426_1_1610 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (ec91635_4426_1_1264 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91635_4426_1_371) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_541 ec91635_4426_1_197) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1287 P ec91635_4426_1_197 ec91635_4426_1_371 (ec91635_4426_1_1024 P) (ec91635_4426_1_1589 P)

theorem ec91635_4426_1_1616 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1313 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91635_4426_1_153 P))) (Nat.mul (nat_lit 65536) ec91635_4426_1_752) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1324 P (ec91635_4426_1_153 P) ec91635_4426_1_752 (nat_lit 65536) (ec91635_4426_1_1603 P)

theorem ec91635_4426_1_1617 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1285 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec91635_4426_1_371)) (Nat.mul (nat_lit 594) ec91635_4426_1_629) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1296 P ec91635_4426_1_371 ec91635_4426_1_629 (nat_lit 594) (ec91635_4426_1_1610 P)

theorem ec91635_4426_1_1618 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1285 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) ec91635_4426_1_371) (Nat.mul (nat_lit 8) ec91635_4426_1_632) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1307 P (nat_lit 8) (ec91635_4426_1_1608 P)

theorem ec91635_4426_1_1626 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (ec91635_4426_1_1264 P) ec91635_4426_1_123 (ec91635_4426_1_932 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1284 P ec91635_4426_1_123 (ec91635_4426_1_478 P) (ec91635_4426_1_932 P) (ec91635_4426_1_1609 P)

theorem ec91635_4426_1_1634 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1313 P) (ec91635_4426_1_314 P) ec91635_4426_1_925 → @LT.lt.{0} Real Real.instLT (ec91635_4426_1_210 P) (ec91635_4426_1_314 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_773 ec91635_4426_1_925) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1326 P (ec91635_4426_1_210 P) (ec91635_4426_1_314 P) ec91635_4426_1_773 ec91635_4426_1_925 (ec91635_4426_1_1616 P)

theorem ec91635_4426_1_1639 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1285 P) ec91635_4426_1_96 ec91635_4426_1_835 → @LE.le.{0} Real Real.instLE ec91635_4426_1_388 ec91635_4426_1_96 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_646 ec91635_4426_1_835) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1292 P ec91635_4426_1_388 ec91635_4426_1_96 ec91635_4426_1_646 ec91635_4426_1_835 (ec91635_4426_1_1617 P)

theorem ec91635_4426_1_1641 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (ec91635_4426_1_1264 P)) (ec91635_4426_1_685 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_541 ec91635_4426_1_69) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1288 P ec91635_4426_1_69 (ec91635_4426_1_685 P) (ec91635_4426_1_553 P) (ec91635_4426_1_1626 P)

theorem ec91635_4426_1_1642 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (ec91635_4426_1_1264 P) ec91635_4426_1_69 (ec91635_4426_1_553 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1284 P ec91635_4426_1_69 (ec91635_4426_1_685 P) (ec91635_4426_1_553 P) (ec91635_4426_1_1626 P)

theorem ec91635_4426_1_1644 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (ec91635_4426_1_1264 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_4426_1_685 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_541 ec91635_4426_1_69) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1287 P ec91635_4426_1_69 (ec91635_4426_1_685 P) (ec91635_4426_1_553 P) (ec91635_4426_1_1626 P)

theorem ec91635_4426_1_1646 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec91635_4426_1_537 P) (ec91635_4426_1_103 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 8167000173667900) ec91635_4426_1_311 (ec91635_4426_1_1030 P) (Nat.add ec91635_4426_1_930 ec91635_4426_1_1138) (ec91635_4426_1_537 P) (ec91635_4426_1_103 P) (Nat.add ec91635_4426_1_386 ec91635_4426_1_378) (ec91635_4426_1_322 ec91635_4426_1_267) (ec91635_4426_1_1066 P (ec91635_4426_1_382 P) ec91635_4426_1_393 ec91635_4426_1_386 ec91635_4426_1_378 (ec91635_4426_1_1059 P ec91635_4426_1_134 (ec91635_4426_1_382 P) ec91635_4426_1_814 (ec91635_4426_1_1303 P)) (ec91635_4426_1_1067 P ec91635_4426_1_371 ec91635_4426_1_352 (nat_lit 8) (ec91635_4426_1_1059 P ec91635_4426_1_31 ec91635_4426_1_371 ec91635_4426_1_243 (ec91635_4426_1_1338 P)))) (ec91635_4426_1_1061 P ec91635_4426_1_267 (ec91635_4426_1_103 P) (ec91635_4426_1_980 P) (ec91635_4426_1_1060 P)) (nat_lit 204799) (@Eq.refl.{1} Bool Bool.true) (ec91635_4426_1_1586 P)

theorem ec91635_4426_1_1647 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec91635_4426_1_56 P) (ec91635_4426_1_381 P) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec91635_4426_1_56 P) (ec91635_4426_1_381 P)) (ec91635_4426_1_103 P) (ec91635_4426_1_537 P) (ec91635_4426_1_109 (ec91635_4426_1_56 P) (ec91635_4426_1_364 P) (ec91635_4426_1_65 P)) (ec91635_4426_1_1646 P)

theorem ec91635_4426_1_1649 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_551 (ec91635_4426_1_1311 P)) (ec91635_4426_1_748 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_551 ec91635_4426_1_356) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1314 P ec91635_4426_1_356 (ec91635_4426_1_748 P) (ec91635_4426_1_1175 P) (ec91635_4426_1_1620 P)

theorem ec91635_4426_1_1652 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec91635_4426_1_381 P) (ec91635_4426_1_56 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_75 P (ec91635_4426_1_381 P) (ec91635_4426_1_1647 P)

theorem ec91635_4426_1_1657 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (ec91635_4426_1_1264 P)) (ec91635_4426_1_471 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_541 ec91635_4426_1_23) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1288 P ec91635_4426_1_23 (ec91635_4426_1_471 P) ec91635_4426_1_227 (ec91635_4426_1_1642 P)

theorem ec91635_4426_1_1658 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (ec91635_4426_1_1264 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_4426_1_471 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_541 ec91635_4426_1_23) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1287 P ec91635_4426_1_23 (ec91635_4426_1_471 P) ec91635_4426_1_227 (ec91635_4426_1_1642 P)

theorem ec91635_4426_1_1659 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (ec91635_4426_1_1264 P) ec91635_4426_1_23 ec91635_4426_1_227 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1284 P ec91635_4426_1_23 (ec91635_4426_1_471 P) ec91635_4426_1_227 (ec91635_4426_1_1642 P)

theorem ec91635_4426_1_1660 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1285 P) (ec91635_4426_1_489 P) ec91635_4426_1_584 → @Eq.{1} Real (ec91635_4426_1_685 P) (ec91635_4426_1_489 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_574 ec91635_4426_1_584) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1295 P (ec91635_4426_1_685 P) (ec91635_4426_1_489 P) ec91635_4426_1_574 ec91635_4426_1_584 (ec91635_4426_1_1644 P)

theorem ec91635_4426_1_1672 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (ec91635_4426_1_1264 P)) ec91635_4426_1_97 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_541 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1288 P (nat_lit 1) ec91635_4426_1_97 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1038459371706965525818691184606042048)) (ec91635_4426_1_1659 P)

theorem ec91635_4426_1_1673 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1285 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 390) (ec91635_4426_1_471 P))) (Nat.mul (nat_lit 390) ec91635_4426_1_567) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1296 P (ec91635_4426_1_471 P) ec91635_4426_1_567 (nat_lit 390) (ec91635_4426_1_1658 P)

theorem ec91635_4426_1_1674 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1285 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 388) (ec91635_4426_1_471 P)) (Nat.mul (nat_lit 388) ec91635_4426_1_569) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1290 P (ec91635_4426_1_471 P) ec91635_4426_1_569 (nat_lit 388) (ec91635_4426_1_1657 P)

theorem ec91635_4426_1_1683 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1285 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4426_1_707 P) ec91635_4426_1_393) (Nat.add ec91635_4426_1_870 ec91635_4426_1_660) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1293 P (ec91635_4426_1_707 P) ec91635_4426_1_393 ec91635_4426_1_870 ec91635_4426_1_660 (ec91635_4426_1_1288 P ec91635_4426_1_532 (ec91635_4426_1_707 P) (ec91635_4426_1_1259 P) (ec91635_4426_1_1286 P)) (ec91635_4426_1_1618 P)

theorem ec91635_4426_1_1688 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1285 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_4426_1_481 P))) ec91635_4426_1_585 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec91635_4426_1_1285 P) (ec91635_4426_1_481 P) ec91635_4426_1_585 (ec91635_4426_1_1674 P)

theorem ec91635_4426_1_1702 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91635_4426_1_97 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add (nat_lit 0) ec91635_4426_1_550) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1298 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91635_4426_1_97 (nat_lit 0) ec91635_4426_1_550 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec91635_4426_1_1285 P)) (ec91635_4426_1_1672 P)

theorem ec91635_4426_1_1703 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add (nat_lit 0) ec91635_4426_1_550) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1702 P OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

theorem ec91635_4426_1_1708 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec91635_4426_1_707 P) (ec91635_4426_1_685 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_871 ec91635_4426_1_576) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1295 P (ec91635_4426_1_707 P) (ec91635_4426_1_685 P) ec91635_4426_1_871 ec91635_4426_1_576 (ec91635_4426_1_1287 P ec91635_4426_1_532 (ec91635_4426_1_707 P) (ec91635_4426_1_1259 P) (ec91635_4426_1_1286 P)) (ec91635_4426_1_1641 P)

theorem ec91635_4426_1_1711 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_871 ec91635_4426_1_576) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1708 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec91635_4426_1_685 P)).2

theorem ec91635_4426_1_1712 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1285 P) (ec91635_4426_1_686 P) ec91635_4426_1_866 → @Eq.{1} Real (ec91635_4426_1_686 P) (ec91635_4426_1_486 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_585 ec91635_4426_1_866) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1294 P (ec91635_4426_1_486 P) (ec91635_4426_1_686 P) ec91635_4426_1_585 ec91635_4426_1_866 (ec91635_4426_1_1688 P)

theorem ec91635_4426_1_1713 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_1057 ec91635_4426_1_1056) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1474 P (ec91635_4426_1_1461 P)

theorem ec91635_4426_1_1714 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec91635_4426_1_89 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_735 ec91635_4426_1_817) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1532 P (ec91635_4426_1_1416 P)

theorem ec91635_4426_1_1715 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_735 ec91635_4426_1_817) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1714 P (ec91635_4426_1_49 P)

theorem ec91635_4426_1_1723 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_551 (ec91635_4426_1_1311 P)) (ec91635_4426_1_29 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_551 ec91635_4426_1_274) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1314 P ec91635_4426_1_274 (ec91635_4426_1_29 P) (ec91635_4426_1_1054 P) (ec91635_4426_1_1691 P)

theorem ec91635_4426_1_1726 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.mul (Nat.succ (nat_lit 259614842926741381201341414080614261)) ec91635_4426_1_565) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1289 P ec91635_4426_1_565 Bool.true (nat_lit 259614842926741381201341414080614261) (ec91635_4426_1_1703 P)

theorem ec91635_4426_1_1728 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.mul (Nat.succ (nat_lit 24)) ec91635_4426_1_991) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1289 P ec91635_4426_1_991 Bool.false (nat_lit 24) (ec91635_4426_1_1711 P)

theorem ec91635_4426_1_1729 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.mul (Nat.succ (nat_lit 3276799)) ec91635_4426_1_1000) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1289 P ec91635_4426_1_1000 Bool.false (nat_lit 3276799) (ec91635_4426_1_1715 P)

theorem ec91635_4426_1_1737 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1313 P) ec91635_4426_1_148 ec91635_4426_1_603 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1313 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4426_1_29 P) ec91635_4426_1_148) (Nat.add ec91635_4426_1_698 ec91635_4426_1_603) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1327 P (ec91635_4426_1_29 P) ec91635_4426_1_148 ec91635_4426_1_698 ec91635_4426_1_603 (ec91635_4426_1_1723 P)

theorem ec91635_4426_1_1743 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) ec91635_4426_1_917 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_996 ec91635_4426_1_917) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1297 P ec91635_4426_1_996 ec91635_4426_1_917 Bool.false Bool.false (ec91635_4426_1_1728 P)

theorem ec91635_4426_1_1746 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) ec91635_4426_1_1182 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_1010 ec91635_4426_1_1182) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1297 P ec91635_4426_1_1010 ec91635_4426_1_1182 Bool.false Bool.false (ec91635_4426_1_1729 P)

theorem ec91635_4426_1_1748 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (ec91635_4426_1_1264 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_4426_1_705 P)) (ec91635_4426_1_547 ec91635_4426_1_496) → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (Nat.add (Nat.add ec91635_4426_1_1331 ec91635_4426_1_1344) (Nat.mul (Nat.succ n) (Nat.add (ec91635_4426_1_547 ec91635_4426_1_496) (Nat.add ec91635_4426_1_870 ec91635_4426_1_660))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (ec91635_4426_1_1264 P)) (Nat.add ec91635_4426_1_1331 ec91635_4426_1_1344) Bool.true → @LT.lt.{0} Real Real.instLT (ec91635_4426_1_850 P) (ec91635_4426_1_705 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (ec91635_4426_1_1264 P) (Nat.add ec91635_4426_1_1331 ec91635_4426_1_1344) (ec91635_4426_1_850 P) (ec91635_4426_1_705 P) (Nat.add ec91635_4426_1_870 ec91635_4426_1_660) (ec91635_4426_1_547 ec91635_4426_1_496) (ec91635_4426_1_1683 P)

theorem ec91635_4426_1_1750 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_551 (ec91635_4426_1_1311 P)) (ec91635_4426_1_98 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_551 ec91635_4426_1_180) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1314 P ec91635_4426_1_180 (ec91635_4426_1_98 P) (ec91635_4426_1_990 P) (ec91635_4426_1_1739 P)

theorem ec91635_4426_1_1754 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec91635_4426_1_211 P) (ec91635_4426_1_54 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_803 ec91635_4426_1_844) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1551 P (ec91635_4426_1_1434 P)

theorem ec91635_4426_1_1755 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_803 ec91635_4426_1_844) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1754 P (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec91635_4426_1_163 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H_lo P) (ec91635_4426_1_168 P))

theorem ec91635_4426_1_1758 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec91635_4426_1_686 P) (ec91635_4426_1_486 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_585 ec91635_4426_1_866) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1712 P (ec91635_4426_1_1288 P ec91635_4426_1_522 (ec91635_4426_1_686 P) (ec91635_4426_1_1253 P) (ec91635_4426_1_1356 P))

theorem ec91635_4426_1_1760 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1313 P) ec91635_4426_1_148 ec91635_4426_1_603 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1313 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4426_1_98 P) ec91635_4426_1_148) (Nat.add ec91635_4426_1_664 ec91635_4426_1_603) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1327 P (ec91635_4426_1_98 P) ec91635_4426_1_148 ec91635_4426_1_664 ec91635_4426_1_603 (ec91635_4426_1_1750 P)

theorem ec91635_4426_1_1761 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_551 (ec91635_4426_1_1311 P)) (ec91635_4426_1_364 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_551 ec91635_4426_1_140) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1314 P ec91635_4426_1_140 (ec91635_4426_1_364 P) (ec91635_4426_1_931 P) (ec91635_4426_1_1752 P)

theorem ec91635_4426_1_1763 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_551 (ec91635_4426_1_1311 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_4426_1_364 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_551 ec91635_4426_1_140) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1316 P ec91635_4426_1_140 (ec91635_4426_1_364 P) (ec91635_4426_1_931 P) (ec91635_4426_1_1752 P)

theorem ec91635_4426_1_1764 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_585 ec91635_4426_1_866) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1758 P (ec91635_4426_1_1073 P)

theorem ec91635_4426_1_1767 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.mul (Nat.succ (nat_lit 217251839)) ec91635_4426_1_1041) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1323 P ec91635_4426_1_1041 Bool.false (nat_lit 217251839) (ec91635_4426_1_1755 P)

theorem ec91635_4426_1_1769 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.mul (Nat.succ (nat_lit 24)) ec91635_4426_1_987) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1289 P ec91635_4426_1_987 Bool.false (nat_lit 24) (ec91635_4426_1_1764 P)

theorem ec91635_4426_1_1770 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1313 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec91635_4426_1_364 P))) (Nat.mul (nat_lit 256) ec91635_4426_1_633) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1324 P (ec91635_4426_1_364 P) ec91635_4426_1_633 (nat_lit 256) (ec91635_4426_1_1763 P)

theorem ec91635_4426_1_1772 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_551 (ec91635_4426_1_1311 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_4426_1_685 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_551 ec91635_4426_1_68) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1316 P ec91635_4426_1_68 (ec91635_4426_1_685 P) (ec91635_4426_1_554 P) (ec91635_4426_1_1762 P)

theorem ec91635_4426_1_1778 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) ec91635_4426_1_1087 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_1044 ec91635_4426_1_1087) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1322 P ec91635_4426_1_1044 ec91635_4426_1_1087 Bool.false Bool.true (ec91635_4426_1_1767 P)

theorem ec91635_4426_1_1780 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) ec91635_4426_1_1147 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_992 ec91635_4426_1_1147) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1297 P ec91635_4426_1_992 ec91635_4426_1_1147 Bool.false Bool.false (ec91635_4426_1_1769 P)

theorem ec91635_4426_1_1783 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_551 (ec91635_4426_1_1311 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91635_4426_1_97) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_551 ec91635_4426_1_30) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1316 P ec91635_4426_1_30 ec91635_4426_1_97 (ec91635_4426_1_502 P) (ec91635_4426_1_1773 P)

theorem ec91635_4426_1_1786 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1313 P) (ec91635_4426_1_56 P) ec91635_4426_1_869 → @LT.lt.{0} Real Real.instLT (ec91635_4426_1_381 P) (ec91635_4426_1_56 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_665 ec91635_4426_1_869) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1326 P (ec91635_4426_1_381 P) (ec91635_4426_1_56 P) ec91635_4426_1_665 ec91635_4426_1_869 (ec91635_4426_1_1770 P)

theorem ec91635_4426_1_1787 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1313 P) (ec91635_4426_1_489 P) ec91635_4426_1_581 → @Eq.{1} Real (ec91635_4426_1_685 P) (ec91635_4426_1_489 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_601 ec91635_4426_1_581) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1318 P (ec91635_4426_1_685 P) (ec91635_4426_1_489 P) ec91635_4426_1_601 ec91635_4426_1_581 (ec91635_4426_1_1772 P)

theorem ec91635_4426_1_1790 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE ec91635_4426_1_388 ec91635_4426_1_96 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_646 ec91635_4426_1_835) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1639 P (ec91635_4426_1_1405 P)

theorem ec91635_4426_1_1791 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_646 ec91635_4426_1_835) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1790 P ec91635_4426_1_261

theorem ec91635_4426_1_1796 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_551 (ec91635_4426_1_1311 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_4426_1_471 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_551 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1316 P (nat_lit 1) (ec91635_4426_1_471 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 75407026172770413035079308209041454827065068762164)) (ec91635_4426_1_1784 P)

theorem ec91635_4426_1_1798 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1313 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec91635_4426_1_97)) (Nat.mul (nat_lit 18446744073709551616) ec91635_4426_1_577) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1324 P ec91635_4426_1_97 ec91635_4426_1_577 (nat_lit 18446744073709551616) (ec91635_4426_1_1783 P)

theorem ec91635_4426_1_1810 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1313 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 390) (ec91635_4426_1_471 P))) (Nat.mul (nat_lit 390) ec91635_4426_1_570) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1324 P (ec91635_4426_1_471 P) ec91635_4426_1_570 (nat_lit 390) (ec91635_4426_1_1796 P)

theorem ec91635_4426_1_1812 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1313 P) (ec91635_4426_1_364 P) ec91635_4426_1_620 → @LT.lt.{0} Real Real.instLT ec91635_4426_1_144 (ec91635_4426_1_364 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_597 ec91635_4426_1_620) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1326 P ec91635_4426_1_144 (ec91635_4426_1_364 P) ec91635_4426_1_597 ec91635_4426_1_620 (ec91635_4426_1_1798 P)

theorem ec91635_4426_1_1829 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec91635_4426_1_763 P) (ec91635_4426_1_748 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_860 ec91635_4426_1_731) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1439 P (ec91635_4426_1_1649 P)

theorem ec91635_4426_1_1839 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (Nat.add (Nat.add ec91635_4426_1_1331 ec91635_4426_1_1344) (Nat.mul (Nat.succ n) (Nat.add (ec91635_4426_1_547 ec91635_4426_1_496) (Nat.add ec91635_4426_1_870 ec91635_4426_1_660))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (ec91635_4426_1_1264 P)) (Nat.add ec91635_4426_1_1331 ec91635_4426_1_1344) Bool.true → @LT.lt.{0} Real Real.instLT (ec91635_4426_1_850 P) (ec91635_4426_1_705 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1748 P (ec91635_4426_1_1378 P)

theorem ec91635_4426_1_1840 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (Nat.add (Nat.add ec91635_4426_1_1331 ec91635_4426_1_1344) (Nat.mul (Nat.succ (nat_lit 24)) (Nat.add (ec91635_4426_1_547 ec91635_4426_1_496) (Nat.add ec91635_4426_1_870 ec91635_4426_1_660))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (ec91635_4426_1_1264 P)) (Nat.add ec91635_4426_1_1331 ec91635_4426_1_1344) Bool.true → @LT.lt.{0} Real Real.instLT (ec91635_4426_1_850 P) (ec91635_4426_1_705 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1839 P (nat_lit 24)

theorem ec91635_4426_1_1841 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1038459371706965525818691184606042048) ec91635_4426_1_541 (ec91635_4426_1_1264 P)) (Nat.add ec91635_4426_1_1331 ec91635_4426_1_1344) Bool.true → @LT.lt.{0} Real Real.instLT (ec91635_4426_1_850 P) (ec91635_4426_1_705 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1840 P (@Eq.refl.{1} Bool Bool.true)

theorem ec91635_4426_1_1855 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec91635_4426_1_381 P) (ec91635_4426_1_56 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_665 ec91635_4426_1_869) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1786 P (ec91635_4426_1_1314 P ec91635_4426_1_523 (ec91635_4426_1_56 P) (ec91635_4426_1_1300 P) (ec91635_4426_1_1360 P))

theorem ec91635_4426_1_1918 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec91635_4426_1_685 P) (ec91635_4426_1_489 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_574 ec91635_4426_1_584) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1660 P (ec91635_4426_1_1673 P)

theorem ec91635_4426_1_1919 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_574 ec91635_4426_1_584) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1918 P (ec91635_4426_1_1072 P)

theorem ec91635_4426_1_1924 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1313 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4426_1_119 P) ec91635_4426_1_148) (Nat.add ec91635_4426_1_820 ec91635_4426_1_603) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1529 P (ec91635_4426_1_1797 P)

theorem ec91635_4426_1_1925 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.mul (Nat.succ (nat_lit 24)) ec91635_4426_1_914) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1289 P ec91635_4426_1_914 Bool.false (nat_lit 24) (ec91635_4426_1_1919 P)

theorem ec91635_4426_1_1937 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1313 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4426_1_90 P) ec91635_4426_1_148) (Nat.add ec91635_4426_1_766 ec91635_4426_1_603) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1592 P (ec91635_4426_1_1797 P)

theorem ec91635_4426_1_1940 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_1010 ec91635_4426_1_1182) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1746 P (ec91635_4426_1_1713 P)

theorem ec91635_4426_1_1942 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) ec91635_4426_1_1192 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_1216 ec91635_4426_1_1192) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1297 P ec91635_4426_1_1216 ec91635_4426_1_1192 Bool.false Bool.false (ec91635_4426_1_1940 P)

theorem ec91635_4426_1_1943 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91635_4426_1_170 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4426_1_119 P) ec91635_4426_1_148) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_892 ec91635_4426_1_965) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1326 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91635_4426_1_170 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4426_1_119 P) ec91635_4426_1_148) ec91635_4426_1_892 ec91635_4426_1_965 (ec91635_4426_1_1324 P (ec91635_4426_1_170 P) ec91635_4426_1_883 (nat_lit 65536) (ec91635_4426_1_1316 P ec91635_4426_1_531 (ec91635_4426_1_170 P) (ec91635_4426_1_1306 P) (ec91635_4426_1_1357 P))) (ec91635_4426_1_1924 P)

theorem ec91635_4426_1_1944 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_892 ec91635_4426_1_965) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1943 P ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec91635_4426_1_119 P)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91635_4426_1_119 P) (ec91635_4426_1_141 P)))

theorem ec91635_4426_1_1947 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.mul (Nat.succ (nat_lit 216407551)) ec91635_4426_1_1134) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1323 P ec91635_4426_1_1134 Bool.true (nat_lit 216407551) (ec91635_4426_1_1944 P)

theorem ec91635_4426_1_1965 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1313 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4426_1_29 P) ec91635_4426_1_148) (Nat.add ec91635_4426_1_698 ec91635_4426_1_603) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1737 P (ec91635_4426_1_1797 P)

theorem ec91635_4426_1_1970 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_665 ec91635_4426_1_869) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1855 P (ec91635_4426_1_1652 P)

theorem ec91635_4426_1_1972 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.mul (Nat.succ (nat_lit 3992014726425242901743140863)) ec91635_4426_1_1004) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1323 P ec91635_4426_1_1004 Bool.true (nat_lit 3992014726425242901743140863) (ec91635_4426_1_1970 P)

theorem ec91635_4426_1_1973 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1313 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4426_1_98 P) ec91635_4426_1_148) (Nat.add ec91635_4426_1_664 ec91635_4426_1_603) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1760 P (ec91635_4426_1_1797 P)

theorem ec91635_4426_1_1974 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec91635_4426_1_189 P) (ec91635_4426_1_295 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_872 ec91635_4426_1_953) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1420 P (ec91635_4426_1_1937 P)

theorem ec91635_4426_1_1975 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_872 ec91635_4426_1_953) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1974 P (ec91635_4426_1_366 P)

theorem ec91635_4426_1_1976 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec91635_4426_1_144 (ec91635_4426_1_364 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_597 ec91635_4426_1_620) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1812 P (ec91635_4426_1_1761 P)

theorem ec91635_4426_1_1982 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.mul (Nat.succ (nat_lit 60913310644916426113023)) ec91635_4426_1_1116) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1323 P ec91635_4426_1_1116 Bool.true (nat_lit 60913310644916426113023) (ec91635_4426_1_1975 P)

theorem ec91635_4426_1_1987 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec91635_4426_1_685 P) (ec91635_4426_1_489 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_601 ec91635_4426_1_581) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1787 P (ec91635_4426_1_1810 P)

theorem ec91635_4426_1_1988 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) ec91635_4426_1_1137 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_1117 ec91635_4426_1_1137) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1322 P ec91635_4426_1_1117 ec91635_4426_1_1137 Bool.true Bool.true (ec91635_4426_1_1982 P)

theorem ec91635_4426_1_1989 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_601 ec91635_4426_1_581) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1987 P (ec91635_4426_1_1072 P)

theorem ec91635_4426_1_1993 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.mul (Nat.succ (nat_lit 216137727)) ec91635_4426_1_916) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1323 P ec91635_4426_1_916 Bool.false (nat_lit 216137727) (ec91635_4426_1_1989 P)

theorem ec91635_4426_1_1998 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) ec91635_4426_1_1184 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_921 ec91635_4426_1_1184) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1322 P ec91635_4426_1_921 ec91635_4426_1_1184 Bool.false Bool.true (ec91635_4426_1_1993 P)

theorem ec91635_4426_1_2015 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_996 ec91635_4426_1_917) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1743 P (ec91635_4426_1_1925 P)

theorem ec91635_4426_1_2017 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec91635_4426_1_139 P) (ec91635_4426_1_257 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_808 ec91635_4426_1_933) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1587 P (ec91635_4426_1_1965 P)

theorem ec91635_4426_1_2018 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_808 ec91635_4426_1_933) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_2017 P (ec91635_4426_1_297 P)

theorem ec91635_4426_1_2019 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.mul (Nat.succ (nat_lit 14182485324543)) ec91635_4426_1_1094) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1323 P ec91635_4426_1_1094 Bool.true (nat_lit 14182485324543) (ec91635_4426_1_2018 P)

theorem ec91635_4426_1_2023 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) ec91635_4426_1_1206 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_1096 ec91635_4426_1_1206) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1322 P ec91635_4426_1_1096 ec91635_4426_1_1206 Bool.true Bool.true (ec91635_4426_1_2019 P)

theorem ec91635_4426_1_2026 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_597 ec91635_4426_1_620) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1976 P (ec91635_4426_1_1606 P)

theorem ec91635_4426_1_2027 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec91635_4426_1_210 P) (ec91635_4426_1_314 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_773 ec91635_4426_1_925) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1634 P (ec91635_4426_1_1973 P)

theorem ec91635_4426_1_2028 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.mul (Nat.succ (nat_lit 1021955769964862182846244061183)) ec91635_4426_1_923) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1323 P ec91635_4426_1_923 Bool.true (nat_lit 1021955769964862182846244061183) (ec91635_4426_1_2026 P)

theorem ec91635_4426_1_2029 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_773 ec91635_4426_1_925) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_2027 P (ec91635_4426_1_397 P)

theorem ec91635_4426_1_2031 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.mul (Nat.succ (nat_lit 929463358229315583)) ec91635_4426_1_1082) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1323 P ec91635_4426_1_1082 Bool.true (nat_lit 929463358229315583) (ec91635_4426_1_2029 P)

theorem ec91635_4426_1_2032 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) ec91635_4426_1_1011 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_926 ec91635_4426_1_1011) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1322 P ec91635_4426_1_926 ec91635_4426_1_1011 Bool.true Bool.true (ec91635_4426_1_2028 P)

theorem ec91635_4426_1_2042 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_992 ec91635_4426_1_1147) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1780 P (ec91635_4426_1_2015 P)

theorem ec91635_4426_1_2048 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_1044 ec91635_4426_1_1087) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1778 P (ec91635_4426_1_2031 P)

theorem ec91635_4426_1_2052 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_1117 ec91635_4426_1_1137) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1988 P (ec91635_4426_1_1947 P)

theorem ec91635_4426_1_2061 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_926 ec91635_4426_1_1011) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_2032 P (ec91635_4426_1_1972 P)

theorem ec91635_4426_1_2064 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) ec91635_4426_1_1165 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_1151 ec91635_4426_1_1165) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1322 P ec91635_4426_1_1151 ec91635_4426_1_1165 Bool.true Bool.true (ec91635_4426_1_2061 P)

theorem ec91635_4426_1_2065 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1285 P) (Nat.add ec91635_4426_1_1216 ec91635_4426_1_1192) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1942 P (ec91635_4426_1_2042 P)

theorem ec91635_4426_1_2072 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_921 ec91635_4426_1_1184) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1998 P (ec91635_4426_1_2048 P)

theorem ec91635_4426_1_2073 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) ec91635_4426_1_1240 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_1209 ec91635_4426_1_1240) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1322 P ec91635_4426_1_1209 ec91635_4426_1_1240 Bool.true Bool.true (ec91635_4426_1_2072 P)

theorem ec91635_4426_1_2075 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_1096 ec91635_4426_1_1206) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_2023 P (ec91635_4426_1_2052 P)

theorem ec91635_4426_1_2087 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_1209 ec91635_4426_1_1240) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_2073 P (ec91635_4426_1_2075 P)

theorem ec91635_4426_1_2088 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) ec91635_4426_1_1308 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_1302 ec91635_4426_1_1308) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1322 P ec91635_4426_1_1302 ec91635_4426_1_1308 Bool.true Bool.true (ec91635_4426_1_2087 P)

end OAI.NumberTheory.EffectiveVojta.Obstruction
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeScales
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

@[reducible] noncomputable def ec26791_4046_1_15 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_4046_1_11

@[reducible] noncomputable def ec26791_4046_1_18 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_4046_1_11

@[reducible] noncomputable def ec26791_4046_1_20 :
    Nat :=
  ec26791_4046_1_18 (nat_lit 1)

@[reducible] noncomputable def ec26791_4046_1_21 :
    Nat :=
  ec26791_4046_1_15 (nat_lit 1)

@[reducible] noncomputable def ec26791_4046_1_22 :
    Nat :=
  ec26791_4046_1_15 ec26791_4046_1_1

@[reducible] noncomputable def ec26791_4046_1_23 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec26791_4046_1_20

@[reducible] noncomputable def ec26791_4046_1_24 :
    Nat :=
  Nat.add (nat_lit 0) ec26791_4046_1_21

@[reducible] noncomputable def ec26791_4046_1_30 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999999)) ec26791_4046_1_24

theorem ec26791_4046_1_31 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec26791_4046_1_13)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec26791_4046_1_13)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec26791_4046_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec26791_4046_1_13) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec26791_4046_1_13 (@Eq.refl.{1} Bool Bool.true)).2

@[reducible] noncomputable def ec26791_4046_1_37 :
    Nat :=
  Nat.add ec26791_4046_1_23 ec26791_4046_1_22

@[reducible] noncomputable def ec26791_4046_1_42 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_4046_1_41

@[reducible] noncomputable def ec26791_4046_1_43 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_4046_1_41

@[reducible] noncomputable def ec26791_4046_1_44 :
    Nat :=
  ec26791_4046_1_42 (nat_lit 1)

@[reducible] noncomputable def ec26791_4046_1_45 :
    Nat :=
  ec26791_4046_1_43 (nat_lit 1)

@[reducible] noncomputable def ec26791_4046_1_46 :
    Nat :=
  ec26791_4046_1_43 ec26791_4046_1_3

@[reducible] noncomputable def ec26791_4046_1_47 :
    Nat :=
  ec26791_4046_1_42 ec26791_4046_1_3

@[reducible] noncomputable def ec26791_4046_1_48 :
    Nat :=
  Nat.add (nat_lit 0) ec26791_4046_1_44

@[reducible] noncomputable def ec26791_4046_1_49 :
    Nat :=
  ec26791_4046_1_43 ec26791_4046_1_14

@[reducible] noncomputable def ec26791_4046_1_50 :
    Nat :=
  Nat.mul (nat_lit 594) ec26791_4046_1_46

@[reducible] noncomputable def ec26791_4046_1_51 :
    Nat :=
  ec26791_4046_1_42 ec26791_4046_1_14

@[reducible] noncomputable def ec26791_4046_1_52 :
    Nat :=
  ec26791_4046_1_0 ec26791_4046_1_48

@[reducible] noncomputable def ec26791_4046_1_53 :
    Nat :=
  ec26791_4046_1_42 ec26791_4046_1_19

@[reducible] noncomputable def ec26791_4046_1_54 :
    Nat :=
  ec26791_4046_1_43 ec26791_4046_1_19

@[reducible] noncomputable def ec26791_4046_1_56 :
    Nat :=
  ec26791_4046_1_43 ec26791_4046_1_25

@[reducible] noncomputable def ec26791_4046_1_57 :
    Nat :=
  ec26791_4046_1_42 ec26791_4046_1_25

@[reducible] noncomputable def ec26791_4046_1_58 :
    Nat :=
  Nat.mul (nat_lit 100) ec26791_4046_1_54

@[reducible] noncomputable def ec26791_4046_1_59 :
    Nat :=
  ec26791_4046_1_43 ec26791_4046_1_28

@[reducible] noncomputable def ec26791_4046_1_60 :
    Nat :=
  ec26791_4046_1_42 ec26791_4046_1_28

@[reducible] noncomputable def ec26791_4046_1_61 :
    Nat :=
  ec26791_4046_1_42 ec26791_4046_1_32

@[reducible] noncomputable def ec26791_4046_1_62 :
    Nat :=
  ec26791_4046_1_43 ec26791_4046_1_32

@[reducible] noncomputable def ec26791_4046_1_64 :
    Nat :=
  ec26791_4046_1_42 ec26791_4046_1_33

@[reducible] noncomputable def ec26791_4046_1_66 :
    Nat :=
  ec26791_4046_1_43 ec26791_4046_1_33

@[reducible] noncomputable def ec26791_4046_1_68 :
    Nat :=
  ec26791_4046_1_43 ec26791_4046_1_34

@[reducible] noncomputable def ec26791_4046_1_69 :
    Nat :=
  Nat.mul (nat_lit 10) ec26791_4046_1_66

@[reducible] noncomputable def ec26791_4046_1_70 :
    Nat :=
  ec26791_4046_1_42 ec26791_4046_1_34

@[reducible] noncomputable def ec26791_4046_1_71 :
    Nat :=
  ec26791_4046_1_43 ec26791_4046_1_35

@[reducible] noncomputable def ec26791_4046_1_72 :
    Nat :=
  ec26791_4046_1_42 ec26791_4046_1_35

@[reducible] noncomputable def ec26791_4046_1_73 :
    Nat :=
  Nat.mul (nat_lit 10) ec26791_4046_1_71

@[reducible] noncomputable def ec26791_4046_1_74 :
    Nat :=
  Nat.mul (nat_lit 256) ec26791_4046_1_72

@[reducible] noncomputable def ec26791_4046_1_75 :
    Nat :=
  Nat.add ec26791_4046_1_45 ec26791_4046_1_47

@[reducible] noncomputable def ec26791_4046_1_76 :
    Nat :=
  ec26791_4046_1_0 ec26791_4046_1_75

theorem ec26791_4046_1_78 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec26791_4046_1_11 ec26791_4046_1_77 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec26791_4046_1_11 ec26791_4046_1_77) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_4046_1_11 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40000000004) ec26791_4046_1_11 ec26791_4046_1_77

theorem ec26791_4046_1_80 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec26791_4046_1_11 ec26791_4046_1_77 ec26791_4046_1_11 ec26791_4046_1_77 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40000000004) ec26791_4046_1_11 ec26791_4046_1_77

@[reducible] noncomputable def ec26791_4046_1_81 :
    Nat :=
  Nat.add ec26791_4046_1_58 ec26791_4046_1_51

theorem ec26791_4046_1_82 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec26791_4046_1_11 ec26791_4046_1_77 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec26791_4046_1_11 ec26791_4046_1_77) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_4046_1_11 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40000000004) ec26791_4046_1_11 ec26791_4046_1_77

@[reducible] noncomputable def ec26791_4046_1_83 :
    Nat :=
  Nat.add ec26791_4046_1_56 ec26791_4046_1_53

@[reducible] noncomputable def ec26791_4046_1_84 :
    Nat :=
  Nat.add ec26791_4046_1_49 ec26791_4046_1_60

@[reducible] noncomputable def ec26791_4046_1_85 :
    Nat :=
  ec26791_4046_1_4 ec26791_4046_1_81

@[reducible] noncomputable def ec26791_4046_1_86 :
    Nat :=
  Nat.add ec26791_4046_1_46 ec26791_4046_1_64

@[reducible] noncomputable def ec26791_4046_1_87 :
    Nat :=
  Nat.add ec26791_4046_1_59 ec26791_4046_1_53

@[reducible] noncomputable def ec26791_4046_1_88 :
    Nat :=
  ec26791_4046_1_2 ec26791_4046_1_83

@[reducible] noncomputable def ec26791_4046_1_89 :
    Nat :=
  ec26791_4046_1_4 ec26791_4046_1_84

@[reducible] noncomputable def ec26791_4046_1_91 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 126719)) ec26791_4046_1_86

@[reducible] noncomputable def ec26791_4046_1_92 :
    Nat :=
  ec26791_4046_1_4 ec26791_4046_1_87

@[reducible] noncomputable def ec26791_4046_1_93 :
    Nat :=
  Nat.add ec26791_4046_1_62 ec26791_4046_1_57

@[reducible] noncomputable def ec26791_4046_1_94 :
    Nat :=
  ec26791_4046_1_2 ec26791_4046_1_93

@[reducible] noncomputable def ec26791_4046_1_95 :
    Nat :=
  Nat.add ec26791_4046_1_50 ec26791_4046_1_74

@[reducible] noncomputable def ec26791_4046_1_96 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 494)) ec26791_4046_1_95

@[reducible] noncomputable def ec26791_4046_1_98 :
    Nat :=
  Nat.add ec26791_4046_1_69 ec26791_4046_1_68

@[reducible] noncomputable def ec26791_4046_1_99 :
    Nat :=
  Nat.add ec26791_4046_1_73 ec26791_4046_1_70

@[reducible] noncomputable def ec26791_4046_1_100 :
    Nat :=
  ec26791_4046_1_2 ec26791_4046_1_99

@[reducible] noncomputable def ec26791_4046_1_101 :
    Nat :=
  Nat.add ec26791_4046_1_92 ec26791_4046_1_52

@[reducible] noncomputable def ec26791_4046_1_102 :
    Nat :=
  Nat.add ec26791_4046_1_98 ec26791_4046_1_61

@[reducible] noncomputable def ec26791_4046_1_103 :
    Nat :=
  ec26791_4046_1_2 ec26791_4046_1_102

@[reducible] noncomputable def ec26791_4046_1_105 :
    Nat :=
  Nat.add ec26791_4046_1_88 ec26791_4046_1_89

@[reducible] noncomputable def ec26791_4046_1_106 :
    Nat :=
  Nat.add ec26791_4046_1_85 ec26791_4046_1_94

@[reducible] noncomputable def ec26791_4046_1_108 :
    Nat :=
  Nat.add ec26791_4046_1_91 ec26791_4046_1_100

theorem ec26791_4046_1_110 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec26791_4046_1_11 ec26791_4046_1_77 ec26791_4046_1_1 ec26791_4046_1_27 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40000000004) ec26791_4046_1_11 ec26791_4046_1_77 ec26791_4046_1_1 ec26791_4046_1_63 ec26791_4046_1_27 ec26791_4046_1_80

@[reducible] noncomputable def ec26791_4046_1_112 :
    Nat :=
  Nat.add ec26791_4046_1_76 ec26791_4046_1_106

@[reducible] noncomputable def ec26791_4046_1_113 :
    Nat :=
  Nat.add ec26791_4046_1_96 ec26791_4046_1_105

theorem ec26791_4046_1_117 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4584048) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4584048) ec26791_4046_1_41 (ec26791_4046_1_115 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584048) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4584048) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4584048) ec26791_4046_1_41 (ec26791_4046_1_115 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_4046_1_41 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4584048) ec26791_4046_1_41 (ec26791_4046_1_115 g)

theorem ec26791_4046_1_118 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4584048) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4584048) ec26791_4046_1_41 (ec26791_4046_1_115 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584048) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4584048) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4584048) ec26791_4046_1_41 (ec26791_4046_1_115 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4584048) ec26791_4046_1_41 (ec26791_4046_1_115 g)

theorem ec26791_4046_1_119 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4584048) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4584048) ec26791_4046_1_41 (ec26791_4046_1_115 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584048) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4584048) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4584048) ec26791_4046_1_41 (ec26791_4046_1_115 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_4046_1_41 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4584048) ec26791_4046_1_41 (ec26791_4046_1_115 g)

theorem ec26791_4046_1_120 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4584048) ec26791_4046_1_41 (ec26791_4046_1_115 g) ec26791_4046_1_41 (ec26791_4046_1_115 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4584048) ec26791_4046_1_41 (ec26791_4046_1_115 g)

theorem ec26791_4046_1_121 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_4046_1_116 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_4046_1_116 g) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_4046_1_116 g) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec26791_4046_1_116 g)

theorem ec26791_4046_1_122 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_4046_1_116 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_4046_1_116 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec26791_4046_1_116 g)

theorem ec26791_4046_1_123 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_4046_1_116 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_4046_1_116 g) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_4046_1_116 g) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec26791_4046_1_116 g)

theorem ec26791_4046_1_124 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_4046_1_116 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_4046_1_116 g) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_4046_1_116 g) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec26791_4046_1_116 g)

theorem ec26791_4046_1_125 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_4046_1_116 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_4046_1_116 g) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_4046_1_116 g) (Nat.add k l) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec26791_4046_1_116 g)

theorem ec26791_4046_1_126 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_4046_1_116 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_4046_1_116 g) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec26791_4046_1_116 g)

@[reducible] noncomputable def ec26791_4046_1_127 :
    Nat :=
  Nat.add ec26791_4046_1_103 ec26791_4046_1_108

@[reducible] noncomputable def ec26791_4046_1_128 :
    Nat :=
  Nat.add ec26791_4046_1_101 ec26791_4046_1_112

@[reducible] noncomputable def ec26791_4046_1_129 :
    Nat :=
  Nat.add ec26791_4046_1_127 ec26791_4046_1_113

theorem ec26791_4046_1_130 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4584048) ec26791_4046_1_41 (ec26791_4046_1_115 g) ec26791_4046_1_35 (ec26791_4046_1_114 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_4046_1_118 g ec26791_4046_1_35 ec26791_4046_1_5 (ec26791_4046_1_114 g) (ec26791_4046_1_120 g)

theorem ec26791_4046_1_131 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4584048) ec26791_4046_1_41 (ec26791_4046_1_115 g) ec26791_4046_1_34 (ec26791_4046_1_111 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_4046_1_118 g ec26791_4046_1_34 ec26791_4046_1_7 (ec26791_4046_1_111 g) (ec26791_4046_1_130 g)

theorem ec26791_4046_1_132 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec26791_4046_1_63 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40000000004) ec26791_4046_1_11 ec26791_4046_1_77 (Nat.add ec26791_4046_1_30 ec26791_4046_1_37) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec26791_4046_1_63 (nat_lit 0) (ec26791_4046_1_18 ec26791_4046_1_1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec26791_4046_1_79) (ec26791_4046_1_82 ec26791_4046_1_1 ec26791_4046_1_63 ec26791_4046_1_27 ec26791_4046_1_80) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec26791_4046_1_79 ec26791_4046_1_30 ec26791_4046_1_37 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec26791_4046_1_79 ec26791_4046_1_24 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec26791_4046_1_79 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec26791_4046_1_16 (nat_lit 0) ec26791_4046_1_21 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec26791_4046_1_79) (ec26791_4046_1_78 (nat_lit 1) ec26791_4046_1_16 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec26791_4046_1_110) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec26791_4046_1_79 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec26791_4046_1_16) ec26791_4046_1_63 ec26791_4046_1_23 ec26791_4046_1_22 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec26791_4046_1_79 ec26791_4046_1_16 ec26791_4046_1_20 (nat_lit 10000000000) (ec26791_4046_1_82 (nat_lit 1) ec26791_4046_1_16 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec26791_4046_1_110)) (ec26791_4046_1_78 ec26791_4046_1_1 ec26791_4046_1_63 ec26791_4046_1_27 ec26791_4046_1_80) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec26791_4046_1_63 ec26791_4046_1_16 Bool.false (nat_lit 10000000000) (nat_lit 0) ec26791_4046_1_55)))

theorem ec26791_4046_1_133 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec26791_4046_1_13) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (ec26791_4046_1_31 g).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec26791_4046_1_63 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec26791_4046_1_132 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.hC g))

theorem ec26791_4046_1_134 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4584048) ec26791_4046_1_41 (ec26791_4046_1_115 g) ec26791_4046_1_33 (ec26791_4046_1_109 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_4046_1_118 g ec26791_4046_1_33 ec26791_4046_1_10 (ec26791_4046_1_109 g) (ec26791_4046_1_131 g)

theorem ec26791_4046_1_135 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4584048) ec26791_4046_1_41 (ec26791_4046_1_115 g) ec26791_4046_1_32 (ec26791_4046_1_107 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_4046_1_118 g ec26791_4046_1_32 ec26791_4046_1_6 (ec26791_4046_1_107 g) (ec26791_4046_1_134 g)

theorem ec26791_4046_1_136 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4584048) ec26791_4046_1_41 (ec26791_4046_1_115 g) ec26791_4046_1_28 (ec26791_4046_1_104 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_4046_1_118 g ec26791_4046_1_28 (ec26791_4046_1_8 g) (ec26791_4046_1_104 g) (ec26791_4046_1_135 g)

theorem ec26791_4046_1_137 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4584048) ec26791_4046_1_41 (ec26791_4046_1_115 g) ec26791_4046_1_25 (ec26791_4046_1_97 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_4046_1_118 g ec26791_4046_1_25 ec26791_4046_1_67 (ec26791_4046_1_97 g) (ec26791_4046_1_136 g)

theorem ec26791_4046_1_138 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4584048) ec26791_4046_1_41 (ec26791_4046_1_115 g) ec26791_4046_1_19 (ec26791_4046_1_90 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_4046_1_118 g ec26791_4046_1_19 (ec26791_4046_1_9 g) (ec26791_4046_1_90 g) (ec26791_4046_1_137 g)

theorem ec26791_4046_1_139 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4584048) ec26791_4046_1_41 (ec26791_4046_1_115 g)) (ec26791_4046_1_9 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_4046_1_41 ec26791_4046_1_19) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_4046_1_119 g ec26791_4046_1_19 (ec26791_4046_1_9 g) (ec26791_4046_1_90 g) (ec26791_4046_1_137 g)

theorem ec26791_4046_1_140 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4584048) ec26791_4046_1_41 (ec26791_4046_1_115 g) ec26791_4046_1_14 ec26791_4046_1_65 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_4046_1_118 g ec26791_4046_1_14 (ec26791_4046_1_39 g) ec26791_4046_1_65 (ec26791_4046_1_138 g)

theorem ec26791_4046_1_141 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4584048) ec26791_4046_1_41 (ec26791_4046_1_115 g) ec26791_4046_1_3 ec26791_4046_1_26 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_4046_1_118 g ec26791_4046_1_3 ec26791_4046_1_40 ec26791_4046_1_26 (ec26791_4046_1_140 g)

theorem ec26791_4046_1_142 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4584048) ec26791_4046_1_41 (ec26791_4046_1_115 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec26791_4046_1_40) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_4046_1_41 ec26791_4046_1_3) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_4046_1_117 g ec26791_4046_1_3 ec26791_4046_1_40 ec26791_4046_1_26 (ec26791_4046_1_140 g)

theorem ec26791_4046_1_143 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_4046_1_116 g) (Nat.add ec26791_4046_1_85 ec26791_4046_1_94) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_4046_1_121 g ec26791_4046_1_85 ec26791_4046_1_94 Bool.false Bool.false (ec26791_4046_1_126 g ec26791_4046_1_81 Bool.false (nat_lit 127) (ec26791_4046_1_124 g (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec26791_4046_1_9 g)) (ec26791_4046_1_39 g) ec26791_4046_1_58 ec26791_4046_1_51 (ec26791_4046_1_122 g (ec26791_4046_1_9 g) ec26791_4046_1_54 (nat_lit 100) (ec26791_4046_1_117 g ec26791_4046_1_19 (ec26791_4046_1_9 g) (ec26791_4046_1_90 g) (ec26791_4046_1_137 g))) (ec26791_4046_1_119 g ec26791_4046_1_14 (ec26791_4046_1_39 g) ec26791_4046_1_65 (ec26791_4046_1_138 g)) (ec26791_4046_1_31 g).2.1)) (ec26791_4046_1_126 g ec26791_4046_1_93 Bool.false (nat_lit 12671) (ec26791_4046_1_124 g ec26791_4046_1_6 ec26791_4046_1_67 ec26791_4046_1_62 ec26791_4046_1_57 (ec26791_4046_1_117 g ec26791_4046_1_32 ec26791_4046_1_6 (ec26791_4046_1_107 g) (ec26791_4046_1_134 g)) (ec26791_4046_1_119 g ec26791_4046_1_25 ec26791_4046_1_67 (ec26791_4046_1_97 g) (ec26791_4046_1_136 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec26791_4046_1_63 Bool.false (nat_lit 10000000000) (nat_lit 1) ec26791_4046_1_55)))

theorem ec26791_4046_1_144 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_4046_1_116 g) (Nat.add ec26791_4046_1_103 ec26791_4046_1_108) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_4046_1_121 g ec26791_4046_1_103 ec26791_4046_1_108 Bool.false Bool.false (ec26791_4046_1_126 g ec26791_4046_1_102 Bool.false (nat_lit 12671) (ec26791_4046_1_124 g (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec26791_4046_1_17 ec26791_4046_1_7) ec26791_4046_1_6 ec26791_4046_1_98 ec26791_4046_1_61 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec26791_4046_1_116 g) ec26791_4046_1_17 ec26791_4046_1_7 ec26791_4046_1_69 ec26791_4046_1_68 (ec26791_4046_1_122 g ec26791_4046_1_10 ec26791_4046_1_66 (nat_lit 10) (ec26791_4046_1_117 g ec26791_4046_1_33 ec26791_4046_1_10 (ec26791_4046_1_109 g) (ec26791_4046_1_131 g))) (ec26791_4046_1_117 g ec26791_4046_1_34 ec26791_4046_1_7 (ec26791_4046_1_111 g) (ec26791_4046_1_130 g))) (ec26791_4046_1_119 g ec26791_4046_1_32 ec26791_4046_1_6 (ec26791_4046_1_107 g) (ec26791_4046_1_134 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)))) (ec26791_4046_1_121 g ec26791_4046_1_91 ec26791_4046_1_100 Bool.false Bool.false (ec26791_4046_1_126 g ec26791_4046_1_86 Bool.false (nat_lit 126719) (ec26791_4046_1_124 g ec26791_4046_1_40 ec26791_4046_1_10 ec26791_4046_1_46 ec26791_4046_1_64 (ec26791_4046_1_142 g) (ec26791_4046_1_119 g ec26791_4046_1_33 ec26791_4046_1_10 (ec26791_4046_1_109 g) (ec26791_4046_1_131 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true))) (ec26791_4046_1_126 g ec26791_4046_1_99 Bool.false (nat_lit 12671) (ec26791_4046_1_124 g (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec26791_4046_1_5) ec26791_4046_1_7 ec26791_4046_1_73 ec26791_4046_1_70 (ec26791_4046_1_122 g ec26791_4046_1_5 ec26791_4046_1_71 (nat_lit 10) (ec26791_4046_1_117 g ec26791_4046_1_35 ec26791_4046_1_5 (ec26791_4046_1_114 g) (ec26791_4046_1_120 g))) (ec26791_4046_1_119 g ec26791_4046_1_34 ec26791_4046_1_7 (ec26791_4046_1_111 g) (ec26791_4046_1_130 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 9765625) (nat_lit 10) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true)))))

theorem ec26791_4046_1_145 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_4046_1_116 g) (Nat.add ec26791_4046_1_88 ec26791_4046_1_89) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_4046_1_121 g ec26791_4046_1_88 ec26791_4046_1_89 Bool.false Bool.false (ec26791_4046_1_126 g ec26791_4046_1_83 Bool.false (nat_lit 12671) (ec26791_4046_1_123 g ec26791_4046_1_67 (ec26791_4046_1_9 g) ec26791_4046_1_56 ec26791_4046_1_53 (ec26791_4046_1_117 g ec26791_4046_1_25 ec26791_4046_1_67 (ec26791_4046_1_97 g) (ec26791_4046_1_136 g)) (ec26791_4046_1_139 g) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec26791_4046_1_63 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.hC g) ec26791_4046_1_132))) (ec26791_4046_1_126 g ec26791_4046_1_84 Bool.false (nat_lit 127) (ec26791_4046_1_123 g (ec26791_4046_1_39 g) (ec26791_4046_1_8 g) ec26791_4046_1_49 ec26791_4046_1_60 (ec26791_4046_1_117 g ec26791_4046_1_14 (ec26791_4046_1_39 g) ec26791_4046_1_65 (ec26791_4046_1_138 g)) (ec26791_4046_1_119 g ec26791_4046_1_28 (ec26791_4046_1_8 g) (ec26791_4046_1_104 g) (ec26791_4046_1_135 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec26791_4046_1_38 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K_big g) (ec26791_4046_1_133 g))))

theorem ec26791_4046_1_146 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_4046_1_116 g) ec26791_4046_1_113 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_4046_1_116 g) (Nat.add ec26791_4046_1_127 ec26791_4046_1_113) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_4046_1_121 g ec26791_4046_1_127 ec26791_4046_1_113 Bool.false Bool.false (ec26791_4046_1_144 g)

theorem ec26791_4046_1_147 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_4046_1_116 g) (Nat.add ec26791_4046_1_76 ec26791_4046_1_106) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_4046_1_121 g ec26791_4046_1_76 ec26791_4046_1_106 Bool.false Bool.false (ec26791_4046_1_126 g ec26791_4046_1_75 Bool.false (nat_lit 420749) (ec26791_4046_1_124 g ec26791_4046_1_16 ec26791_4046_1_40 ec26791_4046_1_45 ec26791_4046_1_47 (ec26791_4046_1_117 g (nat_lit 1) ec26791_4046_1_16 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4584048)) (ec26791_4046_1_141 g)) (ec26791_4046_1_119 g ec26791_4046_1_3 ec26791_4046_1_40 ec26791_4046_1_26 (ec26791_4046_1_140 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec26791_4046_1_40 ec26791_4046_1_16 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo))) (ec26791_4046_1_143 g)

theorem ec26791_4046_1_148 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_4046_1_116 g) (Nat.add ec26791_4046_1_96 ec26791_4046_1_105) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_4046_1_121 g ec26791_4046_1_96 ec26791_4046_1_105 Bool.false Bool.false (ec26791_4046_1_126 g ec26791_4046_1_95 Bool.false (nat_lit 494) (ec26791_4046_1_123 g (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec26791_4046_1_40) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec26791_4046_1_5) ec26791_4046_1_50 ec26791_4046_1_74 (ec26791_4046_1_122 g ec26791_4046_1_40 ec26791_4046_1_46 (nat_lit 594) (ec26791_4046_1_142 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec26791_4046_1_116 g) ec26791_4046_1_5 ec26791_4046_1_72 (nat_lit 256) (ec26791_4046_1_119 g ec26791_4046_1_35 ec26791_4046_1_5 (ec26791_4046_1_114 g) (ec26791_4046_1_120 g))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1)) (ec26791_4046_1_145 g)

theorem ec26791_4046_1_149 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_4046_1_116 g) (Nat.add ec26791_4046_1_127 ec26791_4046_1_113) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_4046_1_146 g (ec26791_4046_1_148 g)

theorem ec26791_4046_1_150 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), Not (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)) → False :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (h : Not (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 4584048) ec26791_4046_1_41 (ec26791_4046_1_115 g) (Nat.add ec26791_4046_1_128 ec26791_4046_1_129) (ec26791_4046_1_121 g ec26791_4046_1_128 ec26791_4046_1_129 Bool.true Bool.false (ec26791_4046_1_121 g ec26791_4046_1_101 ec26791_4046_1_112 Bool.true Bool.false (ec26791_4046_1_121 g ec26791_4046_1_92 ec26791_4046_1_52 Bool.true Bool.true (ec26791_4046_1_126 g ec26791_4046_1_87 Bool.true (nat_lit 127) (ec26791_4046_1_125 g (ec26791_4046_1_8 g) (ec26791_4046_1_9 g) ec26791_4046_1_59 ec26791_4046_1_53 (ec26791_4046_1_117 g ec26791_4046_1_28 (ec26791_4046_1_8 g) (ec26791_4046_1_104 g) (ec26791_4046_1_135 g)) (ec26791_4046_1_139 g) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) h) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec26791_4046_1_38 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec26791_4046_1_133 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K_big g))))) (ec26791_4046_1_126 g ec26791_4046_1_48 Bool.true (nat_lit 420749) (ec26791_4046_1_125 g OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec26791_4046_1_16 (nat_lit 0) ec26791_4046_1_44 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec26791_4046_1_116 g)) (ec26791_4046_1_119 g (nat_lit 1) ec26791_4046_1_16 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4584048)) (ec26791_4046_1_141 g)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec26791_4046_1_147 g)) (ec26791_4046_1_149 g)) (@Eq.refl.{1} Bool Bool.true)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma CK_order : g.C ≤ g.K := by exact (@Classical.byContradiction (@LE.le Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)) (ec26791_4046_1_150 g))

@[reducible] noncomputable def ec26791_4107_1_17 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_4107_1_11

@[reducible] noncomputable def ec26791_4107_1_18 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_4107_1_11

@[reducible] noncomputable def ec26791_4107_1_20 :
    Nat :=
  ec26791_4107_1_18 (nat_lit 1)

@[reducible] noncomputable def ec26791_4107_1_21 :
    Nat :=
  ec26791_4107_1_17 (nat_lit 1)

@[reducible] noncomputable def ec26791_4107_1_22 :
    Nat :=
  ec26791_4107_1_18 ec26791_4107_1_2

@[reducible] noncomputable def ec26791_4107_1_24 :
    Nat :=
  Nat.add (nat_lit 0) ec26791_4107_1_20

@[reducible] noncomputable def ec26791_4107_1_25 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec26791_4107_1_21

@[reducible] noncomputable def ec26791_4107_1_30 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999999)) ec26791_4107_1_24

theorem ec26791_4107_1_31 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec26791_4107_1_13)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec26791_4107_1_13)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec26791_4107_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec26791_4107_1_13) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec26791_4107_1_13 (@Eq.refl.{1} Bool Bool.true)).2

@[reducible] noncomputable def ec26791_4107_1_38 :
    Nat :=
  Nat.add ec26791_4107_1_25 ec26791_4107_1_22

@[reducible] noncomputable def ec26791_4107_1_42 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_4107_1_41

@[reducible] noncomputable def ec26791_4107_1_43 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_4107_1_41

@[reducible] noncomputable def ec26791_4107_1_44 :
    Nat :=
  ec26791_4107_1_42 (nat_lit 1)

@[reducible] noncomputable def ec26791_4107_1_45 :
    Nat :=
  ec26791_4107_1_43 (nat_lit 1)

@[reducible] noncomputable def ec26791_4107_1_46 :
    Nat :=
  ec26791_4107_1_43 ec26791_4107_1_3

@[reducible] noncomputable def ec26791_4107_1_47 :
    Nat :=
  Nat.add (nat_lit 0) ec26791_4107_1_45

@[reducible] noncomputable def ec26791_4107_1_48 :
    Nat :=
  ec26791_4107_1_42 ec26791_4107_1_3

@[reducible] noncomputable def ec26791_4107_1_49 :
    Nat :=
  Nat.mul (nat_lit 594) ec26791_4107_1_48

@[reducible] noncomputable def ec26791_4107_1_50 :
    Nat :=
  ec26791_4107_1_43 ec26791_4107_1_14

@[reducible] noncomputable def ec26791_4107_1_51 :
    Nat :=
  ec26791_4107_1_42 ec26791_4107_1_14

@[reducible] noncomputable def ec26791_4107_1_52 :
    Nat :=
  ec26791_4107_1_0 ec26791_4107_1_47

@[reducible] noncomputable def ec26791_4107_1_53 :
    Nat :=
  ec26791_4107_1_42 ec26791_4107_1_19

@[reducible] noncomputable def ec26791_4107_1_54 :
    Nat :=
  ec26791_4107_1_43 ec26791_4107_1_19

@[reducible] noncomputable def ec26791_4107_1_56 :
    Nat :=
  Nat.mul (nat_lit 100) ec26791_4107_1_53

@[reducible] noncomputable def ec26791_4107_1_57 :
    Nat :=
  ec26791_4107_1_42 ec26791_4107_1_23

@[reducible] noncomputable def ec26791_4107_1_58 :
    Nat :=
  ec26791_4107_1_43 ec26791_4107_1_23

@[reducible] noncomputable def ec26791_4107_1_59 :
    Nat :=
  ec26791_4107_1_42 ec26791_4107_1_27

@[reducible] noncomputable def ec26791_4107_1_60 :
    Nat :=
  ec26791_4107_1_43 ec26791_4107_1_27

@[reducible] noncomputable def ec26791_4107_1_61 :
    Nat :=
  ec26791_4107_1_42 ec26791_4107_1_32

@[reducible] noncomputable def ec26791_4107_1_62 :
    Nat :=
  ec26791_4107_1_43 ec26791_4107_1_32

@[reducible] noncomputable def ec26791_4107_1_64 :
    Nat :=
  ec26791_4107_1_42 ec26791_4107_1_33

@[reducible] noncomputable def ec26791_4107_1_65 :
    Nat :=
  ec26791_4107_1_43 ec26791_4107_1_33

@[reducible] noncomputable def ec26791_4107_1_68 :
    Nat :=
  ec26791_4107_1_43 ec26791_4107_1_34

@[reducible] noncomputable def ec26791_4107_1_69 :
    Nat :=
  ec26791_4107_1_42 ec26791_4107_1_34

@[reducible] noncomputable def ec26791_4107_1_70 :
    Nat :=
  Nat.mul (nat_lit 10) ec26791_4107_1_64

@[reducible] noncomputable def ec26791_4107_1_71 :
    Nat :=
  ec26791_4107_1_43 ec26791_4107_1_35

@[reducible] noncomputable def ec26791_4107_1_72 :
    Nat :=
  ec26791_4107_1_42 ec26791_4107_1_35

@[reducible] noncomputable def ec26791_4107_1_73 :
    Nat :=
  Nat.mul (nat_lit 10) ec26791_4107_1_72

@[reducible] noncomputable def ec26791_4107_1_74 :
    Nat :=
  Nat.mul (nat_lit 256) ec26791_4107_1_71

@[reducible] noncomputable def ec26791_4107_1_75 :
    Nat :=
  Nat.add ec26791_4107_1_44 ec26791_4107_1_46

@[reducible] noncomputable def ec26791_4107_1_76 :
    Nat :=
  ec26791_4107_1_0 ec26791_4107_1_75

@[reducible] noncomputable def ec26791_4107_1_78 :
    Nat :=
  Nat.add ec26791_4107_1_56 ec26791_4107_1_50

theorem ec26791_4107_1_80 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec26791_4107_1_11 ec26791_4107_1_77 ec26791_4107_1_11 ec26791_4107_1_77 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40000000004) ec26791_4107_1_11 ec26791_4107_1_77

theorem ec26791_4107_1_81 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec26791_4107_1_11 ec26791_4107_1_77 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec26791_4107_1_11 ec26791_4107_1_77) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_4107_1_11 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40000000004) ec26791_4107_1_11 ec26791_4107_1_77

theorem ec26791_4107_1_82 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec26791_4107_1_11 ec26791_4107_1_77 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec26791_4107_1_11 ec26791_4107_1_77) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_4107_1_11 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40000000004) ec26791_4107_1_11 ec26791_4107_1_77

@[reducible] noncomputable def ec26791_4107_1_83 :
    Nat :=
  Nat.add ec26791_4107_1_57 ec26791_4107_1_54

@[reducible] noncomputable def ec26791_4107_1_84 :
    Nat :=
  Nat.add ec26791_4107_1_51 ec26791_4107_1_60

@[reducible] noncomputable def ec26791_4107_1_85 :
    Nat :=
  ec26791_4107_1_4 ec26791_4107_1_78

@[reducible] noncomputable def ec26791_4107_1_86 :
    Nat :=
  Nat.add ec26791_4107_1_59 ec26791_4107_1_54

@[reducible] noncomputable def ec26791_4107_1_87 :
    Nat :=
  Nat.add ec26791_4107_1_48 ec26791_4107_1_65

@[reducible] noncomputable def ec26791_4107_1_88 :
    Nat :=
  ec26791_4107_1_1 ec26791_4107_1_83

@[reducible] noncomputable def ec26791_4107_1_89 :
    Nat :=
  ec26791_4107_1_4 ec26791_4107_1_84

@[reducible] noncomputable def ec26791_4107_1_91 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 126719)) ec26791_4107_1_87

@[reducible] noncomputable def ec26791_4107_1_92 :
    Nat :=
  ec26791_4107_1_4 ec26791_4107_1_86

@[reducible] noncomputable def ec26791_4107_1_93 :
    Nat :=
  Nat.add ec26791_4107_1_61 ec26791_4107_1_58

@[reducible] noncomputable def ec26791_4107_1_94 :
    Nat :=
  ec26791_4107_1_1 ec26791_4107_1_93

@[reducible] noncomputable def ec26791_4107_1_95 :
    Nat :=
  Nat.add ec26791_4107_1_49 ec26791_4107_1_74

@[reducible] noncomputable def ec26791_4107_1_96 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 494)) ec26791_4107_1_95

@[reducible] noncomputable def ec26791_4107_1_98 :
    Nat :=
  Nat.add ec26791_4107_1_70 ec26791_4107_1_69

@[reducible] noncomputable def ec26791_4107_1_99 :
    Nat :=
  Nat.add ec26791_4107_1_73 ec26791_4107_1_68

@[reducible] noncomputable def ec26791_4107_1_100 :
    Nat :=
  ec26791_4107_1_1 ec26791_4107_1_99

@[reducible] noncomputable def ec26791_4107_1_101 :
    Nat :=
  Nat.add ec26791_4107_1_92 ec26791_4107_1_52

@[reducible] noncomputable def ec26791_4107_1_102 :
    Nat :=
  Nat.add ec26791_4107_1_98 ec26791_4107_1_62

@[reducible] noncomputable def ec26791_4107_1_103 :
    Nat :=
  ec26791_4107_1_1 ec26791_4107_1_102

@[reducible] noncomputable def ec26791_4107_1_105 :
    Nat :=
  Nat.add ec26791_4107_1_88 ec26791_4107_1_89

@[reducible] noncomputable def ec26791_4107_1_106 :
    Nat :=
  Nat.add ec26791_4107_1_85 ec26791_4107_1_94

@[reducible] noncomputable def ec26791_4107_1_108 :
    Nat :=
  Nat.add ec26791_4107_1_91 ec26791_4107_1_100

theorem ec26791_4107_1_110 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec26791_4107_1_11 ec26791_4107_1_77 ec26791_4107_1_2 ec26791_4107_1_28 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40000000004) ec26791_4107_1_11 ec26791_4107_1_77 ec26791_4107_1_2 ec26791_4107_1_63 ec26791_4107_1_28 ec26791_4107_1_80

@[reducible] noncomputable def ec26791_4107_1_112 :
    Nat :=
  Nat.add ec26791_4107_1_76 ec26791_4107_1_106

@[reducible] noncomputable def ec26791_4107_1_113 :
    Nat :=
  Nat.add ec26791_4107_1_96 ec26791_4107_1_105

theorem ec26791_4107_1_116 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4584048) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4584048) ec26791_4107_1_41 (ec26791_4107_1_115 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584048) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4584048) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4584048) ec26791_4107_1_41 (ec26791_4107_1_115 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4584048) ec26791_4107_1_41 (ec26791_4107_1_115 g)

theorem ec26791_4107_1_118 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4584048) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4584048) ec26791_4107_1_41 (ec26791_4107_1_115 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584048) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4584048) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4584048) ec26791_4107_1_41 (ec26791_4107_1_115 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_4107_1_41 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4584048) ec26791_4107_1_41 (ec26791_4107_1_115 g)

theorem ec26791_4107_1_119 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4584048) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4584048) ec26791_4107_1_41 (ec26791_4107_1_115 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584048) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4584048) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4584048) ec26791_4107_1_41 (ec26791_4107_1_115 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_4107_1_41 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4584048) ec26791_4107_1_41 (ec26791_4107_1_115 g)

theorem ec26791_4107_1_120 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4584048) ec26791_4107_1_41 (ec26791_4107_1_115 g) ec26791_4107_1_41 (ec26791_4107_1_115 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4584048) ec26791_4107_1_41 (ec26791_4107_1_115 g)

theorem ec26791_4107_1_121 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_4107_1_117 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_4107_1_117 g) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_4107_1_117 g) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec26791_4107_1_117 g)

theorem ec26791_4107_1_122 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_4107_1_117 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_4107_1_117 g) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec26791_4107_1_117 g)

theorem ec26791_4107_1_123 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_4107_1_117 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_4107_1_117 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec26791_4107_1_117 g)

theorem ec26791_4107_1_124 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_4107_1_117 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_4107_1_117 g) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_4107_1_117 g) (Nat.add k l) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec26791_4107_1_117 g)

theorem ec26791_4107_1_125 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_4107_1_117 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_4107_1_117 g) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_4107_1_117 g) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec26791_4107_1_117 g)

theorem ec26791_4107_1_126 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_4107_1_117 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_4107_1_117 g) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_4107_1_117 g) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec26791_4107_1_117 g)

@[reducible] noncomputable def ec26791_4107_1_127 :
    Nat :=
  Nat.add ec26791_4107_1_103 ec26791_4107_1_108

@[reducible] noncomputable def ec26791_4107_1_128 :
    Nat :=
  Nat.add ec26791_4107_1_101 ec26791_4107_1_112

@[reducible] noncomputable def ec26791_4107_1_129 :
    Nat :=
  Nat.add ec26791_4107_1_127 ec26791_4107_1_113

theorem ec26791_4107_1_130 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4584048) ec26791_4107_1_41 (ec26791_4107_1_115 g) ec26791_4107_1_35 (ec26791_4107_1_114 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_4107_1_116 g ec26791_4107_1_35 ec26791_4107_1_9 (ec26791_4107_1_114 g) (ec26791_4107_1_120 g)

theorem ec26791_4107_1_131 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4584048) ec26791_4107_1_41 (ec26791_4107_1_115 g) ec26791_4107_1_34 (ec26791_4107_1_111 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_4107_1_116 g ec26791_4107_1_34 ec26791_4107_1_7 (ec26791_4107_1_111 g) (ec26791_4107_1_130 g)

theorem ec26791_4107_1_132 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec26791_4107_1_63 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40000000004) ec26791_4107_1_11 ec26791_4107_1_77 (Nat.add ec26791_4107_1_30 ec26791_4107_1_38) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec26791_4107_1_63 (nat_lit 0) (ec26791_4107_1_17 ec26791_4107_1_2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec26791_4107_1_79) (ec26791_4107_1_82 ec26791_4107_1_2 ec26791_4107_1_63 ec26791_4107_1_28 ec26791_4107_1_80) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec26791_4107_1_79 ec26791_4107_1_30 ec26791_4107_1_38 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec26791_4107_1_79 ec26791_4107_1_24 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec26791_4107_1_79 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec26791_4107_1_16 (nat_lit 0) ec26791_4107_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec26791_4107_1_79) (ec26791_4107_1_81 (nat_lit 1) ec26791_4107_1_16 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec26791_4107_1_110) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec26791_4107_1_79 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec26791_4107_1_16) ec26791_4107_1_63 ec26791_4107_1_25 ec26791_4107_1_22 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec26791_4107_1_79 ec26791_4107_1_16 ec26791_4107_1_21 (nat_lit 10000000000) (ec26791_4107_1_82 (nat_lit 1) ec26791_4107_1_16 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec26791_4107_1_110)) (ec26791_4107_1_81 ec26791_4107_1_2 ec26791_4107_1_63 ec26791_4107_1_28 ec26791_4107_1_80) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec26791_4107_1_63 ec26791_4107_1_16 Bool.false (nat_lit 10000000000) (nat_lit 0) ec26791_4107_1_55)))

theorem ec26791_4107_1_134 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4584048) ec26791_4107_1_41 (ec26791_4107_1_115 g) ec26791_4107_1_33 (ec26791_4107_1_109 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_4107_1_116 g ec26791_4107_1_33 ec26791_4107_1_6 (ec26791_4107_1_109 g) (ec26791_4107_1_131 g)

theorem ec26791_4107_1_135 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4584048) ec26791_4107_1_41 (ec26791_4107_1_115 g) ec26791_4107_1_32 (ec26791_4107_1_107 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_4107_1_116 g ec26791_4107_1_32 ec26791_4107_1_5 (ec26791_4107_1_107 g) (ec26791_4107_1_134 g)

theorem ec26791_4107_1_136 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4584048) ec26791_4107_1_41 (ec26791_4107_1_115 g) ec26791_4107_1_27 (ec26791_4107_1_104 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_4107_1_116 g ec26791_4107_1_27 (ec26791_4107_1_10 g) (ec26791_4107_1_104 g) (ec26791_4107_1_135 g)

theorem ec26791_4107_1_137 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4584048) ec26791_4107_1_41 (ec26791_4107_1_115 g) ec26791_4107_1_23 (ec26791_4107_1_97 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_4107_1_116 g ec26791_4107_1_23 ec26791_4107_1_67 (ec26791_4107_1_97 g) (ec26791_4107_1_136 g)

theorem ec26791_4107_1_138 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4584048) ec26791_4107_1_41 (ec26791_4107_1_115 g) ec26791_4107_1_19 (ec26791_4107_1_90 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_4107_1_116 g ec26791_4107_1_19 (ec26791_4107_1_8 g) (ec26791_4107_1_90 g) (ec26791_4107_1_137 g)

theorem ec26791_4107_1_139 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4584048) ec26791_4107_1_41 (ec26791_4107_1_115 g)) (ec26791_4107_1_8 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_4107_1_41 ec26791_4107_1_19) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_4107_1_119 g ec26791_4107_1_19 (ec26791_4107_1_8 g) (ec26791_4107_1_90 g) (ec26791_4107_1_137 g)

theorem ec26791_4107_1_140 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4584048) ec26791_4107_1_41 (ec26791_4107_1_115 g) ec26791_4107_1_14 ec26791_4107_1_66 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_4107_1_116 g ec26791_4107_1_14 (ec26791_4107_1_40 g) ec26791_4107_1_66 (ec26791_4107_1_138 g)

theorem ec26791_4107_1_141 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4584048) ec26791_4107_1_41 (ec26791_4107_1_115 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec26791_4107_1_39) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_4107_1_41 ec26791_4107_1_3) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_4107_1_118 g ec26791_4107_1_3 ec26791_4107_1_39 ec26791_4107_1_26 (ec26791_4107_1_140 g)

theorem ec26791_4107_1_142 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4584048) ec26791_4107_1_41 (ec26791_4107_1_115 g) ec26791_4107_1_3 ec26791_4107_1_26 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_4107_1_116 g ec26791_4107_1_3 ec26791_4107_1_39 ec26791_4107_1_26 (ec26791_4107_1_140 g)

theorem ec26791_4107_1_143 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_4107_1_117 g) (Nat.add ec26791_4107_1_85 ec26791_4107_1_94) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_4107_1_125 g ec26791_4107_1_85 ec26791_4107_1_94 Bool.false Bool.false (ec26791_4107_1_122 g ec26791_4107_1_78 Bool.false (nat_lit 127) (ec26791_4107_1_126 g (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec26791_4107_1_8 g)) (ec26791_4107_1_40 g) ec26791_4107_1_56 ec26791_4107_1_50 (ec26791_4107_1_123 g (ec26791_4107_1_8 g) ec26791_4107_1_53 (nat_lit 100) (ec26791_4107_1_118 g ec26791_4107_1_19 (ec26791_4107_1_8 g) (ec26791_4107_1_90 g) (ec26791_4107_1_137 g))) (ec26791_4107_1_119 g ec26791_4107_1_14 (ec26791_4107_1_40 g) ec26791_4107_1_66 (ec26791_4107_1_138 g)) (ec26791_4107_1_31 g).2.1)) (ec26791_4107_1_122 g ec26791_4107_1_93 Bool.false (nat_lit 12671) (ec26791_4107_1_126 g ec26791_4107_1_5 ec26791_4107_1_67 ec26791_4107_1_61 ec26791_4107_1_58 (ec26791_4107_1_118 g ec26791_4107_1_32 ec26791_4107_1_5 (ec26791_4107_1_107 g) (ec26791_4107_1_134 g)) (ec26791_4107_1_119 g ec26791_4107_1_23 ec26791_4107_1_67 (ec26791_4107_1_97 g) (ec26791_4107_1_136 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec26791_4107_1_63 Bool.false (nat_lit 10000000000) (nat_lit 1) ec26791_4107_1_55)))

theorem ec26791_4107_1_144 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_4107_1_117 g) (Nat.add ec26791_4107_1_103 ec26791_4107_1_108) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_4107_1_125 g ec26791_4107_1_103 ec26791_4107_1_108 Bool.false Bool.false (ec26791_4107_1_122 g ec26791_4107_1_102 Bool.false (nat_lit 12671) (ec26791_4107_1_126 g (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec26791_4107_1_15 ec26791_4107_1_7) ec26791_4107_1_5 ec26791_4107_1_98 ec26791_4107_1_62 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec26791_4107_1_117 g) ec26791_4107_1_15 ec26791_4107_1_7 ec26791_4107_1_70 ec26791_4107_1_69 (ec26791_4107_1_123 g ec26791_4107_1_6 ec26791_4107_1_64 (nat_lit 10) (ec26791_4107_1_118 g ec26791_4107_1_33 ec26791_4107_1_6 (ec26791_4107_1_109 g) (ec26791_4107_1_131 g))) (ec26791_4107_1_118 g ec26791_4107_1_34 ec26791_4107_1_7 (ec26791_4107_1_111 g) (ec26791_4107_1_130 g))) (ec26791_4107_1_119 g ec26791_4107_1_32 ec26791_4107_1_5 (ec26791_4107_1_107 g) (ec26791_4107_1_134 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)))) (ec26791_4107_1_125 g ec26791_4107_1_91 ec26791_4107_1_100 Bool.false Bool.false (ec26791_4107_1_122 g ec26791_4107_1_87 Bool.false (nat_lit 126719) (ec26791_4107_1_126 g ec26791_4107_1_39 ec26791_4107_1_6 ec26791_4107_1_48 ec26791_4107_1_65 (ec26791_4107_1_141 g) (ec26791_4107_1_119 g ec26791_4107_1_33 ec26791_4107_1_6 (ec26791_4107_1_109 g) (ec26791_4107_1_131 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true))) (ec26791_4107_1_122 g ec26791_4107_1_99 Bool.false (nat_lit 12671) (ec26791_4107_1_126 g (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec26791_4107_1_9) ec26791_4107_1_7 ec26791_4107_1_73 ec26791_4107_1_68 (ec26791_4107_1_123 g ec26791_4107_1_9 ec26791_4107_1_72 (nat_lit 10) (ec26791_4107_1_118 g ec26791_4107_1_35 ec26791_4107_1_9 (ec26791_4107_1_114 g) (ec26791_4107_1_120 g))) (ec26791_4107_1_119 g ec26791_4107_1_34 ec26791_4107_1_7 (ec26791_4107_1_111 g) (ec26791_4107_1_130 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 9765625) (nat_lit 10) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true)))))

theorem ec26791_4107_1_146 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_4107_1_117 g) ec26791_4107_1_113 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_4107_1_117 g) (Nat.add ec26791_4107_1_127 ec26791_4107_1_113) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_4107_1_125 g ec26791_4107_1_127 ec26791_4107_1_113 Bool.false Bool.false (ec26791_4107_1_144 g)

theorem ec26791_4107_1_147 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_4107_1_117 g) (Nat.add ec26791_4107_1_76 ec26791_4107_1_106) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_4107_1_125 g ec26791_4107_1_76 ec26791_4107_1_106 Bool.false Bool.false (ec26791_4107_1_122 g ec26791_4107_1_75 Bool.false (nat_lit 420749) (ec26791_4107_1_126 g ec26791_4107_1_16 ec26791_4107_1_39 ec26791_4107_1_44 ec26791_4107_1_46 (ec26791_4107_1_118 g (nat_lit 1) ec26791_4107_1_16 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4584048)) (ec26791_4107_1_142 g)) (ec26791_4107_1_119 g ec26791_4107_1_3 ec26791_4107_1_39 ec26791_4107_1_26 (ec26791_4107_1_140 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec26791_4107_1_39 ec26791_4107_1_16 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo))) (ec26791_4107_1_143 g)

@[reducible] noncomputable def ec26791_4174_1_15 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_4174_1_13

@[reducible] noncomputable def ec26791_4174_1_17 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_4174_1_13

@[reducible] noncomputable def ec26791_4174_1_19 :
    Nat :=
  ec26791_4174_1_17 (nat_lit 1)

@[reducible] noncomputable def ec26791_4174_1_21 :
    Nat :=
  ec26791_4174_1_15 (nat_lit 1)

@[reducible] noncomputable def ec26791_4174_1_22 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec26791_4174_1_21

@[reducible] noncomputable def ec26791_4174_1_23 :
    Nat :=
  Nat.add (nat_lit 0) ec26791_4174_1_19

@[reducible] noncomputable def ec26791_4174_1_24 :
    Nat :=
  ec26791_4174_1_17 ec26791_4174_1_1

@[reducible] noncomputable def ec26791_4174_1_30 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999999)) ec26791_4174_1_23

theorem ec26791_4174_1_31 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec26791_4174_1_12)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec26791_4174_1_12)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec26791_4174_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec26791_4174_1_12) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec26791_4174_1_12 (@Eq.refl.{1} Bool Bool.true)).2

@[reducible] noncomputable def ec26791_4174_1_38 :
    Nat :=
  Nat.add ec26791_4174_1_22 ec26791_4174_1_24

@[reducible] noncomputable def ec26791_4174_1_42 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_4174_1_41

@[reducible] noncomputable def ec26791_4174_1_43 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_4174_1_41

@[reducible] noncomputable def ec26791_4174_1_44 :
    Nat :=
  ec26791_4174_1_43 (nat_lit 1)

@[reducible] noncomputable def ec26791_4174_1_45 :
    Nat :=
  ec26791_4174_1_42 (nat_lit 1)

@[reducible] noncomputable def ec26791_4174_1_46 :
    Nat :=
  ec26791_4174_1_42 ec26791_4174_1_3

@[reducible] noncomputable def ec26791_4174_1_47 :
    Nat :=
  Nat.add (nat_lit 0) ec26791_4174_1_44

@[reducible] noncomputable def ec26791_4174_1_48 :
    Nat :=
  ec26791_4174_1_43 ec26791_4174_1_3

@[reducible] noncomputable def ec26791_4174_1_49 :
    Nat :=
  ec26791_4174_1_42 ec26791_4174_1_14

@[reducible] noncomputable def ec26791_4174_1_50 :
    Nat :=
  ec26791_4174_1_43 ec26791_4174_1_14

@[reducible] noncomputable def ec26791_4174_1_51 :
    Nat :=
  Nat.mul (nat_lit 594) ec26791_4174_1_46

@[reducible] noncomputable def ec26791_4174_1_52 :
    Nat :=
  ec26791_4174_1_0 ec26791_4174_1_47

@[reducible] noncomputable def ec26791_4174_1_53 :
    Nat :=
  ec26791_4174_1_43 ec26791_4174_1_20

@[reducible] noncomputable def ec26791_4174_1_55 :
    Nat :=
  ec26791_4174_1_42 ec26791_4174_1_20

@[reducible] noncomputable def ec26791_4174_1_56 :
    Nat :=
  Nat.mul (nat_lit 100) ec26791_4174_1_55

@[reducible] noncomputable def ec26791_4174_1_57 :
    Nat :=
  ec26791_4174_1_43 ec26791_4174_1_25

@[reducible] noncomputable def ec26791_4174_1_58 :
    Nat :=
  ec26791_4174_1_42 ec26791_4174_1_25

@[reducible] noncomputable def ec26791_4174_1_59 :
    Nat :=
  ec26791_4174_1_42 ec26791_4174_1_27

@[reducible] noncomputable def ec26791_4174_1_60 :
    Nat :=
  ec26791_4174_1_43 ec26791_4174_1_27

@[reducible] noncomputable def ec26791_4174_1_61 :
    Nat :=
  ec26791_4174_1_42 ec26791_4174_1_32

@[reducible] noncomputable def ec26791_4174_1_62 :
    Nat :=
  ec26791_4174_1_43 ec26791_4174_1_32

@[reducible] noncomputable def ec26791_4174_1_64 :
    Nat :=
  ec26791_4174_1_43 ec26791_4174_1_33

@[reducible] noncomputable def ec26791_4174_1_66 :
    Nat :=
  ec26791_4174_1_42 ec26791_4174_1_33

@[reducible] noncomputable def ec26791_4174_1_68 :
    Nat :=
  ec26791_4174_1_42 ec26791_4174_1_34

@[reducible] noncomputable def ec26791_4174_1_69 :
    Nat :=
  Nat.mul (nat_lit 10) ec26791_4174_1_66

@[reducible] noncomputable def ec26791_4174_1_70 :
    Nat :=
  ec26791_4174_1_43 ec26791_4174_1_34

@[reducible] noncomputable def ec26791_4174_1_71 :
    Nat :=
  ec26791_4174_1_42 ec26791_4174_1_36

@[reducible] noncomputable def ec26791_4174_1_72 :
    Nat :=
  ec26791_4174_1_43 ec26791_4174_1_36

@[reducible] noncomputable def ec26791_4174_1_73 :
    Nat :=
  Nat.mul (nat_lit 10) ec26791_4174_1_71

@[reducible] noncomputable def ec26791_4174_1_74 :
    Nat :=
  Nat.mul (nat_lit 256) ec26791_4174_1_72

@[reducible] noncomputable def ec26791_4174_1_75 :
    Nat :=
  Nat.add ec26791_4174_1_45 ec26791_4174_1_48

@[reducible] noncomputable def ec26791_4174_1_77 :
    Nat :=
  ec26791_4174_1_0 ec26791_4174_1_75

theorem ec26791_4174_1_78 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec26791_4174_1_13 ec26791_4174_1_76 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec26791_4174_1_13 ec26791_4174_1_76) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_4174_1_13 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40000000004) ec26791_4174_1_13 ec26791_4174_1_76

theorem ec26791_4174_1_80 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec26791_4174_1_13 ec26791_4174_1_76 ec26791_4174_1_13 ec26791_4174_1_76 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40000000004) ec26791_4174_1_13 ec26791_4174_1_76

@[reducible] noncomputable def ec26791_4174_1_81 :
    Nat :=
  Nat.add ec26791_4174_1_56 ec26791_4174_1_50

theorem ec26791_4174_1_82 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec26791_4174_1_13 ec26791_4174_1_76 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec26791_4174_1_13 ec26791_4174_1_76) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_4174_1_13 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40000000004) ec26791_4174_1_13 ec26791_4174_1_76

@[reducible] noncomputable def ec26791_4174_1_83 :
    Nat :=
  Nat.add ec26791_4174_1_49 ec26791_4174_1_60

@[reducible] noncomputable def ec26791_4174_1_84 :
    Nat :=
  Nat.add ec26791_4174_1_58 ec26791_4174_1_53

@[reducible] noncomputable def ec26791_4174_1_85 :
    Nat :=
  ec26791_4174_1_4 ec26791_4174_1_81

@[reducible] noncomputable def ec26791_4174_1_86 :
    Nat :=
  Nat.add ec26791_4174_1_59 ec26791_4174_1_53

@[reducible] noncomputable def ec26791_4174_1_87 :
    Nat :=
  Nat.add ec26791_4174_1_46 ec26791_4174_1_64

@[reducible] noncomputable def ec26791_4174_1_88 :
    Nat :=
  ec26791_4174_1_2 ec26791_4174_1_84

@[reducible] noncomputable def ec26791_4174_1_89 :
    Nat :=
  ec26791_4174_1_4 ec26791_4174_1_83

@[reducible] noncomputable def ec26791_4174_1_91 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 126719)) ec26791_4174_1_87

@[reducible] noncomputable def ec26791_4174_1_92 :
    Nat :=
  ec26791_4174_1_4 ec26791_4174_1_86

@[reducible] noncomputable def ec26791_4174_1_93 :
    Nat :=
  Nat.add ec26791_4174_1_61 ec26791_4174_1_57

@[reducible] noncomputable def ec26791_4174_1_94 :
    Nat :=
  ec26791_4174_1_2 ec26791_4174_1_93

@[reducible] noncomputable def ec26791_4174_1_95 :
    Nat :=
  Nat.add ec26791_4174_1_51 ec26791_4174_1_74

@[reducible] noncomputable def ec26791_4174_1_96 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 494)) ec26791_4174_1_95

@[reducible] noncomputable def ec26791_4174_1_98 :
    Nat :=
  Nat.add ec26791_4174_1_69 ec26791_4174_1_68

@[reducible] noncomputable def ec26791_4174_1_99 :
    Nat :=
  Nat.add ec26791_4174_1_73 ec26791_4174_1_70

@[reducible] noncomputable def ec26791_4174_1_100 :
    Nat :=
  ec26791_4174_1_2 ec26791_4174_1_99

@[reducible] noncomputable def ec26791_4174_1_101 :
    Nat :=
  Nat.add ec26791_4174_1_92 ec26791_4174_1_52

@[reducible] noncomputable def ec26791_4174_1_102 :
    Nat :=
  Nat.add ec26791_4174_1_98 ec26791_4174_1_62

@[reducible] noncomputable def ec26791_4174_1_103 :
    Nat :=
  ec26791_4174_1_2 ec26791_4174_1_102

@[reducible] noncomputable def ec26791_4174_1_105 :
    Nat :=
  Nat.add ec26791_4174_1_88 ec26791_4174_1_89

@[reducible] noncomputable def ec26791_4174_1_106 :
    Nat :=
  Nat.add ec26791_4174_1_85 ec26791_4174_1_94

@[reducible] noncomputable def ec26791_4174_1_108 :
    Nat :=
  Nat.add ec26791_4174_1_91 ec26791_4174_1_100

theorem ec26791_4174_1_110 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec26791_4174_1_13 ec26791_4174_1_76 ec26791_4174_1_1 ec26791_4174_1_28 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40000000004) ec26791_4174_1_13 ec26791_4174_1_76 ec26791_4174_1_1 ec26791_4174_1_63 ec26791_4174_1_28 ec26791_4174_1_80

@[reducible] noncomputable def ec26791_4174_1_112 :
    Nat :=
  Nat.add ec26791_4174_1_77 ec26791_4174_1_106

@[reducible] noncomputable def ec26791_4174_1_113 :
    Nat :=
  Nat.add ec26791_4174_1_96 ec26791_4174_1_105

theorem ec26791_4174_1_116 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4584048) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4584048) ec26791_4174_1_41 (ec26791_4174_1_115 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584048) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4584048) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4584048) ec26791_4174_1_41 (ec26791_4174_1_115 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4584048) ec26791_4174_1_41 (ec26791_4174_1_115 g)

theorem ec26791_4174_1_117 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4584048) ec26791_4174_1_41 (ec26791_4174_1_115 g) ec26791_4174_1_41 (ec26791_4174_1_115 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4584048) ec26791_4174_1_41 (ec26791_4174_1_115 g)

theorem ec26791_4174_1_119 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4584048) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4584048) ec26791_4174_1_41 (ec26791_4174_1_115 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584048) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4584048) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4584048) ec26791_4174_1_41 (ec26791_4174_1_115 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_4174_1_41 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4584048) ec26791_4174_1_41 (ec26791_4174_1_115 g)

theorem ec26791_4174_1_120 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4584048) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4584048) ec26791_4174_1_41 (ec26791_4174_1_115 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584048) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4584048) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4584048) ec26791_4174_1_41 (ec26791_4174_1_115 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_4174_1_41 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4584048) ec26791_4174_1_41 (ec26791_4174_1_115 g)

theorem ec26791_4174_1_121 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_4174_1_118 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_4174_1_118 g) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_4174_1_118 g) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec26791_4174_1_118 g)

theorem ec26791_4174_1_122 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_4174_1_118 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_4174_1_118 g) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_4174_1_118 g) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec26791_4174_1_118 g)

theorem ec26791_4174_1_123 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_4174_1_118 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_4174_1_118 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec26791_4174_1_118 g)

theorem ec26791_4174_1_124 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_4174_1_118 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_4174_1_118 g) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec26791_4174_1_118 g)

theorem ec26791_4174_1_125 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_4174_1_118 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_4174_1_118 g) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_4174_1_118 g) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec26791_4174_1_118 g)

theorem ec26791_4174_1_126 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_4174_1_118 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_4174_1_118 g) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_4174_1_118 g) (Nat.add k l) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec26791_4174_1_118 g)

@[reducible] noncomputable def ec26791_4174_1_127 :
    Nat :=
  Nat.add ec26791_4174_1_103 ec26791_4174_1_108

@[reducible] noncomputable def ec26791_4174_1_128 :
    Nat :=
  Nat.add ec26791_4174_1_101 ec26791_4174_1_112

@[reducible] noncomputable def ec26791_4174_1_129 :
    Nat :=
  Nat.add ec26791_4174_1_127 ec26791_4174_1_113

theorem ec26791_4174_1_130 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4584048) ec26791_4174_1_41 (ec26791_4174_1_115 g) ec26791_4174_1_36 (ec26791_4174_1_114 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_4174_1_116 g ec26791_4174_1_36 ec26791_4174_1_8 (ec26791_4174_1_114 g) (ec26791_4174_1_117 g)

theorem ec26791_4174_1_131 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4584048) ec26791_4174_1_41 (ec26791_4174_1_115 g) ec26791_4174_1_34 (ec26791_4174_1_111 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_4174_1_116 g ec26791_4174_1_34 ec26791_4174_1_7 (ec26791_4174_1_111 g) (ec26791_4174_1_130 g)

theorem ec26791_4174_1_132 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec26791_4174_1_63 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40000000004) ec26791_4174_1_13 ec26791_4174_1_76 (Nat.add ec26791_4174_1_30 ec26791_4174_1_38) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec26791_4174_1_63 (nat_lit 0) (ec26791_4174_1_15 ec26791_4174_1_1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec26791_4174_1_79) (ec26791_4174_1_82 ec26791_4174_1_1 ec26791_4174_1_63 ec26791_4174_1_28 ec26791_4174_1_80) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec26791_4174_1_79 ec26791_4174_1_30 ec26791_4174_1_38 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec26791_4174_1_79 ec26791_4174_1_23 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec26791_4174_1_79 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec26791_4174_1_18 (nat_lit 0) ec26791_4174_1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec26791_4174_1_79) (ec26791_4174_1_78 (nat_lit 1) ec26791_4174_1_18 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec26791_4174_1_110) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec26791_4174_1_79 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec26791_4174_1_18) ec26791_4174_1_63 ec26791_4174_1_22 ec26791_4174_1_24 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec26791_4174_1_79 ec26791_4174_1_18 ec26791_4174_1_21 (nat_lit 10000000000) (ec26791_4174_1_82 (nat_lit 1) ec26791_4174_1_18 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec26791_4174_1_110)) (ec26791_4174_1_78 ec26791_4174_1_1 ec26791_4174_1_63 ec26791_4174_1_28 ec26791_4174_1_80) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec26791_4174_1_63 ec26791_4174_1_18 Bool.false (nat_lit 10000000000) (nat_lit 0) ec26791_4174_1_54)))

theorem ec26791_4174_1_134 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4584048) ec26791_4174_1_41 (ec26791_4174_1_115 g) ec26791_4174_1_33 (ec26791_4174_1_109 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_4174_1_116 g ec26791_4174_1_33 ec26791_4174_1_5 (ec26791_4174_1_109 g) (ec26791_4174_1_131 g)

theorem ec26791_4174_1_135 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4584048) ec26791_4174_1_41 (ec26791_4174_1_115 g) ec26791_4174_1_32 (ec26791_4174_1_107 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_4174_1_116 g ec26791_4174_1_32 ec26791_4174_1_6 (ec26791_4174_1_107 g) (ec26791_4174_1_134 g)

theorem ec26791_4174_1_136 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4584048) ec26791_4174_1_41 (ec26791_4174_1_115 g) ec26791_4174_1_27 (ec26791_4174_1_104 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_4174_1_116 g ec26791_4174_1_27 (ec26791_4174_1_10 g) (ec26791_4174_1_104 g) (ec26791_4174_1_135 g)

theorem ec26791_4174_1_137 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4584048) ec26791_4174_1_41 (ec26791_4174_1_115 g) ec26791_4174_1_25 (ec26791_4174_1_97 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_4174_1_116 g ec26791_4174_1_25 ec26791_4174_1_67 (ec26791_4174_1_97 g) (ec26791_4174_1_136 g)

theorem ec26791_4174_1_138 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4584048) ec26791_4174_1_41 (ec26791_4174_1_115 g) ec26791_4174_1_20 (ec26791_4174_1_90 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_4174_1_116 g ec26791_4174_1_20 (ec26791_4174_1_9 g) (ec26791_4174_1_90 g) (ec26791_4174_1_137 g)

theorem ec26791_4174_1_139 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4584048) ec26791_4174_1_41 (ec26791_4174_1_115 g)) (ec26791_4174_1_9 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_4174_1_41 ec26791_4174_1_20) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_4174_1_119 g ec26791_4174_1_20 (ec26791_4174_1_9 g) (ec26791_4174_1_90 g) (ec26791_4174_1_137 g)

theorem ec26791_4174_1_140 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4584048) ec26791_4174_1_41 (ec26791_4174_1_115 g) ec26791_4174_1_14 ec26791_4174_1_65 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_4174_1_116 g ec26791_4174_1_14 (ec26791_4174_1_39 g) ec26791_4174_1_65 (ec26791_4174_1_138 g)

theorem ec26791_4174_1_141 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4584048) ec26791_4174_1_41 (ec26791_4174_1_115 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec26791_4174_1_40) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_4174_1_41 ec26791_4174_1_3) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_4174_1_120 g ec26791_4174_1_3 ec26791_4174_1_40 ec26791_4174_1_26 (ec26791_4174_1_140 g)

theorem ec26791_4174_1_142 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4584048) ec26791_4174_1_41 (ec26791_4174_1_115 g) ec26791_4174_1_3 ec26791_4174_1_26 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_4174_1_116 g ec26791_4174_1_3 ec26791_4174_1_40 ec26791_4174_1_26 (ec26791_4174_1_140 g)

theorem ec26791_4174_1_143 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_4174_1_118 g) (Nat.add ec26791_4174_1_85 ec26791_4174_1_94) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_4174_1_122 g ec26791_4174_1_85 ec26791_4174_1_94 Bool.false Bool.false (ec26791_4174_1_124 g ec26791_4174_1_81 Bool.false (nat_lit 127) (ec26791_4174_1_121 g (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec26791_4174_1_9 g)) (ec26791_4174_1_39 g) ec26791_4174_1_56 ec26791_4174_1_50 (ec26791_4174_1_123 g (ec26791_4174_1_9 g) ec26791_4174_1_55 (nat_lit 100) (ec26791_4174_1_120 g ec26791_4174_1_20 (ec26791_4174_1_9 g) (ec26791_4174_1_90 g) (ec26791_4174_1_137 g))) (ec26791_4174_1_119 g ec26791_4174_1_14 (ec26791_4174_1_39 g) ec26791_4174_1_65 (ec26791_4174_1_138 g)) (ec26791_4174_1_31 g).2.1)) (ec26791_4174_1_124 g ec26791_4174_1_93 Bool.false (nat_lit 12671) (ec26791_4174_1_121 g ec26791_4174_1_6 ec26791_4174_1_67 ec26791_4174_1_61 ec26791_4174_1_57 (ec26791_4174_1_120 g ec26791_4174_1_32 ec26791_4174_1_6 (ec26791_4174_1_107 g) (ec26791_4174_1_134 g)) (ec26791_4174_1_119 g ec26791_4174_1_25 ec26791_4174_1_67 (ec26791_4174_1_97 g) (ec26791_4174_1_136 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec26791_4174_1_63 Bool.false (nat_lit 10000000000) (nat_lit 1) ec26791_4174_1_54)))

theorem ec26791_4174_1_144 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_4174_1_118 g) (Nat.add ec26791_4174_1_103 ec26791_4174_1_108) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_4174_1_122 g ec26791_4174_1_103 ec26791_4174_1_108 Bool.false Bool.false (ec26791_4174_1_124 g ec26791_4174_1_102 Bool.false (nat_lit 12671) (ec26791_4174_1_121 g (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec26791_4174_1_16 ec26791_4174_1_7) ec26791_4174_1_6 ec26791_4174_1_98 ec26791_4174_1_62 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec26791_4174_1_118 g) ec26791_4174_1_16 ec26791_4174_1_7 ec26791_4174_1_69 ec26791_4174_1_68 (ec26791_4174_1_123 g ec26791_4174_1_5 ec26791_4174_1_66 (nat_lit 10) (ec26791_4174_1_120 g ec26791_4174_1_33 ec26791_4174_1_5 (ec26791_4174_1_109 g) (ec26791_4174_1_131 g))) (ec26791_4174_1_120 g ec26791_4174_1_34 ec26791_4174_1_7 (ec26791_4174_1_111 g) (ec26791_4174_1_130 g))) (ec26791_4174_1_119 g ec26791_4174_1_32 ec26791_4174_1_6 (ec26791_4174_1_107 g) (ec26791_4174_1_134 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)))) (ec26791_4174_1_122 g ec26791_4174_1_91 ec26791_4174_1_100 Bool.false Bool.false (ec26791_4174_1_124 g ec26791_4174_1_87 Bool.false (nat_lit 126719) (ec26791_4174_1_121 g ec26791_4174_1_40 ec26791_4174_1_5 ec26791_4174_1_46 ec26791_4174_1_64 (ec26791_4174_1_141 g) (ec26791_4174_1_119 g ec26791_4174_1_33 ec26791_4174_1_5 (ec26791_4174_1_109 g) (ec26791_4174_1_131 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true))) (ec26791_4174_1_124 g ec26791_4174_1_99 Bool.false (nat_lit 12671) (ec26791_4174_1_121 g (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec26791_4174_1_8) ec26791_4174_1_7 ec26791_4174_1_73 ec26791_4174_1_70 (ec26791_4174_1_123 g ec26791_4174_1_8 ec26791_4174_1_71 (nat_lit 10) (ec26791_4174_1_120 g ec26791_4174_1_36 ec26791_4174_1_8 (ec26791_4174_1_114 g) (ec26791_4174_1_117 g))) (ec26791_4174_1_119 g ec26791_4174_1_34 ec26791_4174_1_7 (ec26791_4174_1_111 g) (ec26791_4174_1_130 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 9765625) (nat_lit 10) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true)))))

theorem ec26791_4174_1_146 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_4174_1_118 g) ec26791_4174_1_113 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_4174_1_118 g) (Nat.add ec26791_4174_1_127 ec26791_4174_1_113) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_4174_1_122 g ec26791_4174_1_127 ec26791_4174_1_113 Bool.false Bool.false (ec26791_4174_1_144 g)

theorem ec26791_4174_1_147 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_4174_1_118 g) (Nat.add ec26791_4174_1_77 ec26791_4174_1_106) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_4174_1_122 g ec26791_4174_1_77 ec26791_4174_1_106 Bool.false Bool.false (ec26791_4174_1_124 g ec26791_4174_1_75 Bool.false (nat_lit 420749) (ec26791_4174_1_121 g ec26791_4174_1_18 ec26791_4174_1_40 ec26791_4174_1_45 ec26791_4174_1_48 (ec26791_4174_1_120 g (nat_lit 1) ec26791_4174_1_18 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4584048)) (ec26791_4174_1_142 g)) (ec26791_4174_1_119 g ec26791_4174_1_3 ec26791_4174_1_40 ec26791_4174_1_26 (ec26791_4174_1_140 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec26791_4174_1_40 ec26791_4174_1_18 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo))) (ec26791_4174_1_143 g)

@[reducible] noncomputable def ec26791_4298_1_15 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_4298_1_14

@[reducible] noncomputable def ec26791_4298_1_17 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_4298_1_14

@[reducible] noncomputable def ec26791_4298_1_18 :
    Nat :=
  ec26791_4298_1_15 (nat_lit 1)

@[reducible] noncomputable def ec26791_4298_1_19 :
    Nat :=
  ec26791_4298_1_17 (nat_lit 1)

@[reducible] noncomputable def ec26791_4298_1_22 :
    Nat :=
  ec26791_4298_1_17 ec26791_4298_1_2

@[reducible] noncomputable def ec26791_4298_1_23 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec26791_4298_1_18

@[reducible] noncomputable def ec26791_4298_1_24 :
    Nat :=
  ec26791_4298_1_15 ec26791_4298_1_2

@[reducible] noncomputable def ec26791_4298_1_25 :
    Nat :=
  Nat.add (nat_lit 0) ec26791_4298_1_18

@[reducible] noncomputable def ec26791_4298_1_26 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec26791_4298_1_19

@[reducible] noncomputable def ec26791_4298_1_27 :
    Nat :=
  ec26791_4298_1_15 ec26791_4298_1_4

@[reducible] noncomputable def ec26791_4298_1_28 :
    Nat :=
  ec26791_4298_1_17 ec26791_4298_1_4

@[reducible] noncomputable def ec26791_4298_1_29 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 65535999989998951423)) ec26791_4298_1_25

@[reducible] noncomputable def ec26791_4298_1_30 :
    Nat :=
  Nat.mul (nat_lit 100000) ec26791_4298_1_28

@[reducible] noncomputable def ec26791_4298_1_31 :
    Nat :=
  ec26791_4298_1_17 ec26791_4298_1_7

@[reducible] noncomputable def ec26791_4298_1_32 :
    Nat :=
  ec26791_4298_1_15 ec26791_4298_1_7

@[reducible] noncomputable def ec26791_4298_1_33 :
    Nat :=
  ec26791_4298_1_15 ec26791_4298_1_9

@[reducible] noncomputable def ec26791_4298_1_34 :
    Nat :=
  ec26791_4298_1_17 ec26791_4298_1_9

@[reducible] noncomputable def ec26791_4298_1_36 :
    Nat :=
  ec26791_4298_1_15 ec26791_4298_1_11

@[reducible] noncomputable def ec26791_4298_1_37 :
    Nat :=
  ec26791_4298_1_17 ec26791_4298_1_11

@[reducible] noncomputable def ec26791_4298_1_38 :
    Nat :=
  ec26791_4298_1_15 ec26791_4298_1_12

@[reducible] noncomputable def ec26791_4298_1_39 :
    Nat :=
  ec26791_4298_1_17 ec26791_4298_1_12

@[reducible] noncomputable def ec26791_4298_1_41 :
    Nat :=
  ec26791_4298_1_15 ec26791_4298_1_13

@[reducible] noncomputable def ec26791_4298_1_42 :
    Nat :=
  Nat.mul (nat_lit 65536) ec26791_4298_1_39

@[reducible] noncomputable def ec26791_4298_1_43 :
    Nat :=
  ec26791_4298_1_17 ec26791_4298_1_13

@[reducible] noncomputable def ec26791_4298_1_46 :
    Nat :=
  Nat.add ec26791_4298_1_22 ec26791_4298_1_27

theorem ec26791_4298_1_49 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec26791_4298_1_47 g))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec26791_4298_1_47 g))) (ec26791_4298_1_47 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec26791_4298_1_47 g)

@[reducible] noncomputable def ec26791_4298_1_50 :
    Nat :=
  Nat.add ec26791_4298_1_26 ec26791_4298_1_32

@[reducible] noncomputable def ec26791_4298_1_52 :
    Nat :=
  Nat.add ec26791_4298_1_31 ec26791_4298_1_27

@[reducible] noncomputable def ec26791_4298_1_53 :
    Nat :=
  Nat.add ec26791_4298_1_33 ec26791_4298_1_23

@[reducible] noncomputable def ec26791_4298_1_54 :
    Nat :=
  ec26791_4298_1_0 ec26791_4298_1_50

@[reducible] noncomputable def ec26791_4298_1_55 :
    Nat :=
  Nat.add ec26791_4298_1_37 ec26791_4298_1_24

@[reducible] noncomputable def ec26791_4298_1_56 :
    Nat :=
  ec26791_4298_1_0 ec26791_4298_1_52

@[reducible] noncomputable def ec26791_4298_1_57 :
    Nat :=
  Nat.add ec26791_4298_1_34 ec26791_4298_1_36

@[reducible] noncomputable def ec26791_4298_1_58 :
    Nat :=
  Nat.add ec26791_4298_1_30 ec26791_4298_1_41

@[reducible] noncomputable def ec26791_4298_1_59 :
    Nat :=
  ec26791_4298_1_1 ec26791_4298_1_58

@[reducible] noncomputable def ec26791_4298_1_60 :
    Nat :=
  Nat.add ec26791_4298_1_43 ec26791_4298_1_38

@[reducible] noncomputable def ec26791_4298_1_61 :
    Nat :=
  ec26791_4298_1_1 ec26791_4298_1_60

@[reducible] noncomputable def ec26791_4298_1_63 :
    Nat :=
  Nat.add ec26791_4298_1_57 ec26791_4298_1_29

@[reducible] noncomputable def ec26791_4298_1_64 :
    Nat :=
  Nat.add ec26791_4298_1_42 ec26791_4298_1_53

@[reducible] noncomputable def ec26791_4298_1_65 :
    Nat :=
  Nat.add ec26791_4298_1_46 ec26791_4298_1_56

@[reducible] noncomputable def ec26791_4298_1_66 :
    Nat :=
  Nat.add ec26791_4298_1_55 ec26791_4298_1_54

@[reducible] noncomputable def ec26791_4298_1_69 :
    Nat :=
  Nat.add ec26791_4298_1_59 ec26791_4298_1_64

@[reducible] noncomputable def ec26791_4298_1_70 :
    Nat :=
  Nat.add ec26791_4298_1_63 ec26791_4298_1_65

@[reducible] noncomputable def ec26791_4298_1_72 :
    Nat :=
  Nat.add ec26791_4298_1_61 ec26791_4298_1_69

theorem ec26791_4298_1_75 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 262144000012429324296) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 262144000012429324296) ec26791_4298_1_14 (ec26791_4298_1_73 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 262144000012429324296) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 262144000012429324296) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 262144000012429324296) ec26791_4298_1_14 (ec26791_4298_1_73 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 262144000012429324296) ec26791_4298_1_14 (ec26791_4298_1_73 g)

theorem ec26791_4298_1_76 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 262144000012429324296) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 262144000012429324296) ec26791_4298_1_14 (ec26791_4298_1_73 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 262144000012429324296) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 262144000012429324296) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 262144000012429324296) ec26791_4298_1_14 (ec26791_4298_1_73 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_4298_1_14 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 262144000012429324296) ec26791_4298_1_14 (ec26791_4298_1_73 g)

theorem ec26791_4298_1_77 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 262144000012429324296) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 262144000012429324296) ec26791_4298_1_14 (ec26791_4298_1_73 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 262144000012429324296) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 262144000012429324296) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 262144000012429324296) ec26791_4298_1_14 (ec26791_4298_1_73 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_4298_1_14 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 262144000012429324296) ec26791_4298_1_14 (ec26791_4298_1_73 g)

theorem ec26791_4298_1_78 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 262144000012429324296) ec26791_4298_1_14 (ec26791_4298_1_73 g) ec26791_4298_1_14 (ec26791_4298_1_73 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 262144000012429324296) ec26791_4298_1_14 (ec26791_4298_1_73 g)

theorem ec26791_4298_1_79 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_4298_1_74 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_4298_1_74 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec26791_4298_1_74 g)

theorem ec26791_4298_1_80 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_4298_1_74 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_4298_1_74 g) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_4298_1_74 g) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec26791_4298_1_74 g)

theorem ec26791_4298_1_81 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_4298_1_74 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_4298_1_74 g) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_4298_1_74 g) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec26791_4298_1_74 g)

theorem ec26791_4298_1_82 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_4298_1_74 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_4298_1_74 g) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_4298_1_74 g) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec26791_4298_1_74 g)

theorem ec26791_4298_1_83 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_4298_1_74 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_4298_1_74 g) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec26791_4298_1_74 g)

theorem ec26791_4298_1_84 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_4298_1_74 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_4298_1_74 g) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_4298_1_74 g) (Nat.add k l) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec26791_4298_1_74 g)

@[reducible] noncomputable def ec26791_4298_1_85 :
    Nat :=
  Nat.add ec26791_4298_1_66 ec26791_4298_1_72

theorem ec26791_4298_1_86 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 262144000012429324296) ec26791_4298_1_14 (ec26791_4298_1_73 g) ec26791_4298_1_13 (ec26791_4298_1_71 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_4298_1_75 g ec26791_4298_1_13 (ec26791_4298_1_47 g) (ec26791_4298_1_71 g) (ec26791_4298_1_78 g)

theorem ec26791_4298_1_87 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 262144000012429324296) ec26791_4298_1_14 (ec26791_4298_1_73 g) ec26791_4298_1_12 (ec26791_4298_1_68 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_4298_1_75 g ec26791_4298_1_12 (ec26791_4298_1_51 g) (ec26791_4298_1_68 g) (ec26791_4298_1_86 g)

theorem ec26791_4298_1_88 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 262144000012429324296) ec26791_4298_1_14 (ec26791_4298_1_73 g) ec26791_4298_1_11 (ec26791_4298_1_67 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_4298_1_75 g ec26791_4298_1_11 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) (ec26791_4298_1_67 g) (ec26791_4298_1_87 g)

theorem ec26791_4298_1_89 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 262144000012429324296) ec26791_4298_1_14 (ec26791_4298_1_73 g) ec26791_4298_1_9 (ec26791_4298_1_62 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_4298_1_75 g ec26791_4298_1_9 (ec26791_4298_1_48 g) (ec26791_4298_1_62 g) (ec26791_4298_1_88 g)

theorem ec26791_4298_1_90 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 262144000012429324296) ec26791_4298_1_14 (ec26791_4298_1_73 g) ec26791_4298_1_7 (ec26791_4298_1_35 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_4298_1_75 g ec26791_4298_1_7 ec26791_4298_1_45 (ec26791_4298_1_35 g) (ec26791_4298_1_89 g)

theorem ec26791_4298_1_91 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 262144000012429324296) ec26791_4298_1_14 (ec26791_4298_1_73 g) ec26791_4298_1_4 (ec26791_4298_1_16 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_4298_1_75 g ec26791_4298_1_4 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (ec26791_4298_1_16 g) (ec26791_4298_1_90 g)

theorem ec26791_4298_1_92 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 262144000012429324296) ec26791_4298_1_14 (ec26791_4298_1_73 g)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_4298_1_14 ec26791_4298_1_4) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_4298_1_77 g ec26791_4298_1_4 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (ec26791_4298_1_16 g) (ec26791_4298_1_90 g)

theorem ec26791_4298_1_93 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 262144000012429324296) ec26791_4298_1_14 (ec26791_4298_1_73 g) ec26791_4298_1_2 ec26791_4298_1_10 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_4298_1_75 g ec26791_4298_1_2 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec26791_4298_1_10 (ec26791_4298_1_91 g)

theorem ec26791_4298_1_94 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 262144000012429324296) ec26791_4298_1_14 (ec26791_4298_1_73 g)) ec26791_4298_1_6 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_4298_1_14 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_4298_1_77 g (nat_lit 1) ec26791_4298_1_6 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 262144000012429324296)) (ec26791_4298_1_93 g)

theorem ec26791_4298_1_96 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_4298_1_74 g) (Nat.add ec26791_4298_1_59 ec26791_4298_1_64) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_4298_1_82 g ec26791_4298_1_59 ec26791_4298_1_64 Bool.false Bool.true (ec26791_4298_1_83 g ec26791_4298_1_58 Bool.false (nat_lit 65535) (ec26791_4298_1_80 g (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100000) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g)) (ec26791_4298_1_47 g) ec26791_4298_1_30 ec26791_4298_1_41 (ec26791_4298_1_79 g (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) ec26791_4298_1_28 (nat_lit 100000) (ec26791_4298_1_76 g ec26791_4298_1_4 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (ec26791_4298_1_16 g) (ec26791_4298_1_90 g))) (ec26791_4298_1_77 g ec26791_4298_1_13 (ec26791_4298_1_47 g) (ec26791_4298_1_71 g) (ec26791_4298_1_78 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec26791_4298_1_47 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) Bool.false (nat_lit 100000) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec26791_4298_1_44 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) Bool.false (nat_lit 100000) (nat_lit 1) (ec26791_4298_1_21 ec26791_4298_1_3 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))) (ec26791_4298_1_84 g (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec26791_4298_1_51 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec26791_4298_1_48 g) ec26791_4298_1_8) ec26791_4298_1_42 ec26791_4298_1_53 (ec26791_4298_1_79 g (ec26791_4298_1_51 g) ec26791_4298_1_39 (nat_lit 65536) (ec26791_4298_1_76 g ec26791_4298_1_12 (ec26791_4298_1_51 g) (ec26791_4298_1_68 g) (ec26791_4298_1_86 g))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec26791_4298_1_74 g) (ec26791_4298_1_48 g) ec26791_4298_1_8 ec26791_4298_1_33 ec26791_4298_1_23 (ec26791_4298_1_77 g ec26791_4298_1_9 (ec26791_4298_1_48 g) (ec26791_4298_1_62 g) (ec26791_4298_1_88 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec26791_4298_1_74 g) ec26791_4298_1_6 ec26791_4298_1_18 (nat_lit 1048576) (ec26791_4298_1_94 g))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec26791_4298_1_48 g)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec26791_4298_1_48 g) (ec26791_4298_1_49 g).1)))

theorem ec26791_4298_1_97 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_4298_1_74 g) (Nat.add ec26791_4298_1_61 ec26791_4298_1_69) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_4298_1_82 g ec26791_4298_1_61 ec26791_4298_1_69 Bool.false Bool.true (ec26791_4298_1_83 g ec26791_4298_1_60 Bool.false (nat_lit 65535) (ec26791_4298_1_80 g (ec26791_4298_1_47 g) (ec26791_4298_1_51 g) ec26791_4298_1_43 ec26791_4298_1_38 (ec26791_4298_1_76 g ec26791_4298_1_13 (ec26791_4298_1_47 g) (ec26791_4298_1_71 g) (ec26791_4298_1_78 g)) (ec26791_4298_1_77 g ec26791_4298_1_12 (ec26791_4298_1_51 g) (ec26791_4298_1_68 g) (ec26791_4298_1_86 g)) (ec26791_4298_1_49 g).2)) (ec26791_4298_1_96 g)

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TaylorProbes
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Taylor probes

We specialize the integer probes used in the bounded-degree Vojta inequality.
The two blocks have different multipliers and degree bounds. The final
obstruction uses only a subset of the Taylor columns.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open Real (exp)
open OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction (Plan J)
open OAI.NumberTheory.Transcendence.PolyAction

variable (g : JetAgreement)

lemma rho_pos : 0 < g.scale.rho := by
  unfold OAI.NumberTheory.ABC.Scale.rho; rw [g.scale_S]; have := g.C_pos; positivity

@[reducible] noncomputable def ec96553_2064_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5784) (nat_lit 1)

@[reducible] noncomputable def ec96553_2064_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)

@[reducible] noncomputable def ec96553_2064_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) (nat_lit 1)

@[reducible] noncomputable def ec96553_2064_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7832) (nat_lit 1)

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end
end


